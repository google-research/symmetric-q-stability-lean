#!/usr/bin/env python3
# Copyright 2026 Google LLC
# Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
"""
Fast 48-bit + GL3 + Aff2/Aff4 + Diagonal-mu generator for `YuQ9/Ell/EllTwoPtFastEval.lean`.

Generates pure-Init Lean 4 2D & 4D Two-Point Positivity certificates
(`YuQ9.Ell.Ell2DFastTree`, `YuQ9.Ell.Ell4DFastTree`) verified by `decide +kernel`
against `checkEll2DFastShard`, `checkEll4DFastShard`, and `checkEll4DFastBatch`.

Usage:
  # Live benchmark on r0637 Slab 17 shard[0] (single shard + 10-shard batch):
  python3 generators/gen_ell_twopt_fast.py --bench-r0637-slab17

  # Emit a batched Lean shard file for any anchor/slab/slice:
  python3 generators/gen_ell_twopt_fast.py \
      --anchor refs/q9_audit_bundle/anchors/phi_ell_cert_r0637.json \
      --slab 17 --sign -1 --shard-start 0 --shard-count 10 --out /tmp/r0637_s17_b0.lean
"""

from __future__ import annotations

import argparse
import math
import os
import sys
import time
from fractions import Fraction as Q
from typing import Dict, List, Optional, Tuple

import numpy as np
from flint import arb, ctx

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import gen_ell_twopt_lean as G  # reuse exact rational helpers, slab schedule, spec loader

HALF = arb("0.5")
ONE = arb(1)
TWO = arb(2)
CO48 = 1 << 96
SCALE48 = 1 << 48
INV18 = ONE / arb(18)
INV2800 = ONE / arb(2800)
SQRT3DIV5 = (arb(3) / arb(5)).sqrt()


# ---------------------------------------------------------------------------
# 48-bit ball encoding helpers (matching YuQ9.Ell.B48)
# ---------------------------------------------------------------------------

def _arf_floor_scaled48(a: arb) -> int:
    m, e = a.lower().man_exp()
    m, e = int(m), int(e)
    shift = e + 48
    if shift >= 0:
        return m << shift
    return m >> (-shift)


def _arf_ceil_scaled48(a: arb) -> int:
    return -_arf_floor_scaled48(-a.upper())


def arb_to_B48(x: arb, extra_rad: int = 8) -> Tuple[int, int]:
    """Return `(M, R)` encoding `B48 := ⟨M, R, true⟩` guaranteed to enclose `x`."""
    lo = _arf_floor_scaled48(x.lower())
    hi = _arf_ceil_scaled48(x.upper())
    mid = (lo + hi) // 2
    rad = max(hi - mid, mid - lo) + extra_rad
    return CO48 + mid, rad


def nonneg_pt_B48(val: float, mul_margin: float = 1.001, add_ulps: int = 4) -> Tuple[int, int]:
    """Return a radius-0 non-negative `B48` ball `⟨CO48 + k, 0, true⟩` ≥ `val`."""
    if val <= 0.0:
        return CO48, 0
    k = int(math.ceil(val * mul_margin * SCALE48)) + add_ulps
    return CO48 + max(0, k), 0


def B48_to_lean(mr: Tuple[int, int]) -> str:
    return f"⟨{mr[0]}, {mr[1]}, true⟩"


def B48_zero_lean() -> str:
    return "B48.zero"


def arb_from_B48(mr: Tuple[int, int]) -> arb:
    mid = arb(mr[0] - CO48) / arb(SCALE48)
    rad = arb(mr[1]) / arb(SCALE48)
    return mid + arb(0, rad)


# ---------------------------------------------------------------------------
# Verified 48-bit quantile table builder
# ---------------------------------------------------------------------------

class PpfTable48Builder:
    """Collects unique interior rationals `0 < q < 1` and builds verified 48-bit `ppfTbl` entries."""

    def __init__(self):
        self.q_to_idx: Dict[Q, int] = {}
        self.entries: List[Tuple[Q, Tuple[int, int]]] = []
        self._arb_cache: Dict[Q, arb] = {}

    def _ppf_pad(self, x: arb) -> int:
        phi_v = max(1e-10, float(G._arb_phi(x).lower()))
        # B48.Phi error is <= ~1.5e-12; dividing by phi(x) guarantees checkPpfBracket48 passes everywhere!
        return max(4096, int(math.ceil(2e-11 / phi_v * SCALE48)))

    def get_arb(self, q: Q) -> arb:
        if q not in self._arb_cache:
            x = G._arb_ppf_q(q)
            mr = arb_to_B48(x, extra_rad=self._ppf_pad(x))
            self._arb_cache[q] = arb_from_B48(mr)
        return self._arb_cache[q]

    def intern(self, q: Q) -> int:
        if q in self.q_to_idx:
            return self.q_to_idx[q]
        if not (0 < q < 1):
            return 0
        x = G._arb_ppf_q(q)
        mr = arb_to_B48(x, extra_rad=self._ppf_pad(x))
        idx = len(self.entries)
        self.q_to_idx[q] = idx
        self.entries.append((q, mr))
        self._arb_cache[q] = arb_from_B48(mr)
        return idx

    def intern_mr(self, q: Q, mr: Tuple[int, int]) -> int:
        idx = self.q_to_idx.get(q)
        if idx is not None:
            return idx
        idx = len(self.entries)
        self.q_to_idx[q] = idx
        self.entries.append((q, mr))
        return idx

    def to_lean(self) -> str:
        lines = ["#["]
        for i, (q, mr) in enumerate(self.entries):
            sep = "," if i + 1 < len(self.entries) else ""
            lines.append(f"  ({G.q_to_lean(q)}, {B48_to_lean(mr)}){sep}")
        lines.append("]")
        return "\n".join(lines)


# ---------------------------------------------------------------------------
# 2D Affine Arithmetic (`Aff2`) in flint.arb (exact mirror of B48.Aff2)
# ---------------------------------------------------------------------------

def _abs_max_arb(a: arb) -> arb:
    return arb(abs(a).upper())


def _ub_arb(a: arb) -> arb:
    return arb(a.upper())


def _sq_arb(a: arb) -> arb:
    """Exact non-negative squaring matching `B48.sq` (`[loAbs², hiAbs²]`), never going negative on 0-straddling balls!"""
    al = arb(abs(a).lower())
    lo = al * al if bool(al > 0) else arb(0)
    ah = arb(abs(a).upper())
    return lo.union(ah * ah)


class Aff2:
    """2D first-order affine form `c + gx * dx + gy * dy ± e` on `|dx| ≤ rx, |dy| ≤ ry`."""
    __slots__ = ("c", "gx", "gy", "e")

    def __init__(self, c: arb, gx: arb, gy: arb, e: arb):
        self.c = c
        self.gx = gx
        self.gy = gy
        self.e = _ub_arb(e)

    @staticmethod
    def const(v: arb) -> "Aff2":
        return Aff2(v, arb(0), arb(0), arb(0))

    @staticmethod
    def varX(x0: arb) -> "Aff2":
        return Aff2(x0, ONE, arb(0), arb(0))

    @staticmethod
    def varY(y0: arb) -> "Aff2":
        return Aff2(y0, arb(0), ONE, arb(0))

    def lin_rad(self, rx: arb, ry: arb) -> arb:
        return _ub_arb(_abs_max_arb(self.gx) * rx + _abs_max_arb(self.gy) * ry)

    def tot_rad(self, rx: arb, ry: arb) -> arb:
        return _ub_arb(self.lin_rad(rx, ry) + self.e)

    def to_ball(self, rx: arb, ry: arb) -> arb:
        return self.c + arb(0, self.tot_rad(rx, ry))

    def add(self, b: "Aff2") -> "Aff2":
        return Aff2(self.c + b.c, self.gx + b.gx, self.gy + b.gy, _ub_arb(self.e + b.e))

    def neg(self) -> "Aff2":
        return Aff2(-self.c, -self.gx, -self.gy, self.e)

    def sub(self, b: "Aff2") -> "Aff2":
        return Aff2(self.c - b.c, self.gx - b.gx, self.gy - b.gy, _ub_arb(self.e + b.e))

    def add_const(self, k: arb) -> "Aff2":
        return Aff2(self.c + k, self.gx, self.gy, self.e)

    def scale(self, k: arb) -> "Aff2":
        return Aff2(k * self.c, k * self.gx, k * self.gy, _ub_arb(_abs_max_arb(k) * self.e))

    def mul(self, b: "Aff2", rx: arb, ry: arb) -> "Aff2":
        L1 = self.lin_rad(rx, ry)
        L2 = b.lin_rad(rx, ry)
        e_new = _ub_arb(
            self.e * (_abs_max_arb(b.c) + L2 + b.e)
            + b.e * (_abs_max_arb(self.c) + L1)
            + L1 * L2
        )
        return Aff2(
            self.c * b.c,
            self.c * b.gx + b.c * self.gx,
            self.c * b.gy + b.c * self.gy,
            e_new,
        )

    def sq(self, rx: arb, ry: arb) -> "Aff2":
        R = self.tot_rad(rx, ry)
        c2 = TWO * self.c
        e_new = _ub_arb(_abs_max_arb(c2) * self.e + R * R)
        return Aff2(self.c * self.c, c2 * self.gx, c2 * self.gy, e_new)

    def inv(self, rx: arb, ry: arb) -> Optional["Aff2"]:
        R = self.tot_rad(rx, ry)
        abs_c_lo = arb(abs(self.c).lower())
        lo = abs_c_lo - R
        if not bool(arb(lo.lower()) > 0):
            return None
        ic = ONE / self.c
        d1 = -(ic * ic)
        e_new = _ub_arb(_abs_max_arb(d1) * self.e + (R * R) / (lo * lo * lo))
        return Aff2(ic, d1 * self.gx, d1 * self.gy, e_new)

    def sqrt(self, rx: arb, ry: arb) -> Optional["Aff2"]:
        R = self.tot_rad(rx, ry)
        lo = arb(self.c.lower()) - R
        if not bool(arb(lo.lower()) > 0):
            return None
        sc = self.c.sqrt()
        d1 = ONE / (TWO * sc)
        e_new = _ub_arb(_abs_max_arb(d1) * self.e + (R * R) / (arb(8) * lo * lo.sqrt()))
        return Aff2(sc, d1 * self.gx, d1 * self.gy, e_new)

    def exp(self, rx: arb, ry: arb) -> "Aff2":
        R = self.tot_rad(rx, ry)
        ec = self.c.exp()
        e_hi = (arb(self.c.upper()) + R).exp()
        e_new = _ub_arb(_abs_max_arb(ec) * self.e + HALF * e_hi * R * R)
        return Aff2(ec, ec * self.gx, ec * self.gy, e_new)


# ---------------------------------------------------------------------------
# 4D Linear Form (`Aff4`) exact mirror of `Aff4_48`
# ---------------------------------------------------------------------------

class Aff4:
    __slots__ = ("c", "g0", "g1", "g2", "g3", "e")

    def __init__(self, c: arb, g0: arb, g1: arb, g2: arb, g3: arb, e: arb):
        self.c = c
        self.g0 = g0
        self.g1 = g1
        self.g2 = g2
        self.g3 = g3
        self.e = _ub_arb(e)

    def add(self, b: "Aff4") -> "Aff4":
        return Aff4(self.c + b.c, self.g0 + b.g0, self.g1 + b.g1, self.g2 + b.g2, self.g3 + b.g3, _ub_arb(self.e + b.e))

    def sub(self, b: "Aff4") -> "Aff4":
        return Aff4(self.c - b.c, self.g0 - b.g0, self.g1 - b.g1, self.g2 - b.g2, self.g3 - b.g3, _ub_arb(self.e + b.e))

    def neg(self) -> "Aff4":
        return Aff4(-self.c, -self.g0, -self.g1, -self.g2, -self.g3, self.e)

    def scale(self, k: arb) -> "Aff4":
        return Aff4(k * self.c, k * self.g0, k * self.g1, k * self.g2, k * self.g3, _ub_arb(_abs_max_arb(k) * self.e))


def lift_aff2_to_aff4(a: Aff2, kx0: arb, kx1: arb, ky2: arb, ky3: arb, ex: arb, ey: arb) -> Aff4:
    e_tot = _ub_arb(a.e + _abs_max_arb(a.gx) * ex + _abs_max_arb(a.gy) * ey)
    return Aff4(a.c, a.gx * kx0, a.gx * kx1, a.gy * ky2, a.gy * ky3, e_tot)


# ---------------------------------------------------------------------------
# Fast diagonal-mu optimizer (exact 1D Newton scalar + 8-step diagonal polish)
# ---------------------------------------------------------------------------

def opt_diag_mu(S_f: np.ndarray, g_f: np.ndarray) -> Tuple[np.ndarray, float]:
    """Optimize `max_{mu >= 0} (-1/2 g^T (S + diag(mu))^{-1} g - 1/2 sum(mu))`."""
    if not (np.all(np.isfinite(S_f)) and np.all(np.isfinite(g_f))):
        return np.ones(4, dtype=float), -1e100
    try:
        evals, evecs = np.linalg.eigh(S_f)
    except np.linalg.LinAlgError:
        return np.ones(4, dtype=float), -1e100
    lam_min = float(evals[0])
    c_proj = evecs.T @ g_f
    # Exact 1D scalar mu optimum via Newton on f'(mu) = 0.5 * sum(c_i^2 / (lam_i + mu)^2) - 2 = 0:
    lo = max(0.0, -lam_min) + 1e-11
    c2 = c_proj * c_proj
    mu_s = lo + 0.1 * max(1.0, float(np.linalg.norm(g_f)))
    # Bracket + bisection/Newton for exact scalar mu:
    def fprime(m: float) -> float:
        d = evals + m
        if np.any(d <= 1e-18):
            return 1e100
        return 0.5 * float(np.sum(c2 / (d * d))) - 2.0

    if fprime(lo) <= 0.0:
        mu_s = lo
    else:
        hi = max(lo * 2.0 + 1e-4, float(np.linalg.norm(g_f)) + abs(lam_min) + 1.0)
        while fprime(hi) > 0.0 and hi < 1e9:
            hi *= 2.0
        a_b, b_b = lo, hi
        for _ in range(32):
            mid = 0.5 * (a_b + b_b)
            if fprime(mid) > 0.0:
                a_b = mid
            else:
                b_b = mid
        mu_s = b_b

    mu = np.full(4, mu_s, dtype=float)
    best_mu = mu.copy()
    try:
        L0 = np.linalg.cholesky(S_f + np.diag(mu))
        z0 = np.linalg.solve(L0, g_f)
        best_val = -0.5 * float(np.dot(z0, z0)) - 0.5 * float(np.sum(mu))
    except np.linalg.LinAlgError:
        best_val = -1e100

    # 8-step diagonal Newton polish (fast & strictly monotone!)
    eye4 = np.eye(4)
    for _ in range(8):
        M = S_f + np.diag(mu)
        try:
            L = np.linalg.cholesky(M)
        except np.linalg.LinAlgError:
            break
        z = np.linalg.solve(L, g_f)
        u = np.linalg.solve(L.T, -z)
        val = -0.5 * float(np.dot(z, z)) - 0.5 * float(np.sum(mu))
        if val > best_val:
            best_val = val
            best_mu = mu.copy()
        Minv = np.linalg.solve(L.T, np.linalg.solve(L, eye4))
        grad = 0.5 * (u * u - 1.0)
        Hdiag = np.maximum(u * u * np.diag(Minv), 1e-14)
        step = np.clip(grad / Hdiag, -0.75 * mu - 1e-6, 4.0 * np.maximum(mu, 1e-5))
        improved = False
        for alpha in (1.0, 0.5, 0.25, 0.1):
            cand = np.maximum(0.0, mu + alpha * step)
            try:
                Lc = np.linalg.cholesky(S_f + np.diag(cand))
                zc = np.linalg.solve(Lc, g_f)
                vc = -0.5 * float(np.dot(zc, zc)) - 0.5 * float(np.sum(cand))
                if vc > val + 1e-13:
                    mu = cand
                    if vc > best_val:
                        best_val = vc
                        best_mu = cand.copy()
                    improved = True
                    break
            except np.linalg.LinAlgError:
                pass
        if not improved:
            break

    # Safety buffer so 48-bit Cholesky pivots stay strictly positive (scaled to S & g, NOT clamped to 1.0!):
    scale_sg = max(float(np.max(np.abs(S_f))), float(np.max(np.abs(g_f))))
    pad = max(1e-9, 1e-5 * scale_sg)
    return best_mu + pad, best_val


# ---------------------------------------------------------------------------
# Fast 48-bit + GL3 + Aff2/Aff4 Evaluator (exact mirror of EllTwoPtFastEval.lean)
# ---------------------------------------------------------------------------

class FastEllEvaluator:
    """Exact mirror of `YuQ9.Ell.EllTwoPtFastEval` using `flint.arb` with 48-bit budgets."""

    def __init__(self, spec: dict, sign_k: int, n_r0: int = 6, n_sb: int = 6):
        self.spec = spec
        self.sign_k = sign_k
        self.sign_k_neg = (sign_k < 0)
        self.n_r0 = n_r0
        self.n_sb = n_sb
        self.ppf_tbl = PpfTable48Builder()

        self.r_q = spec["r"]
        self.r0_q = spec["r0"]
        self.r1_q = spec["r1"]
        self.rsb_q = spec["rsb"]
        self.c_q = spec["c"]
        self.au_q = spec["au"]
        self.av_q = spec["av"]
        self.d_q = spec["d"]
        self.eps_q = spec["eps"]

        self.r_a = G.q_to_arb(self.r_q)
        self.r0_a = G.q_to_arb(self.r0_q)
        self.r1_a = G.q_to_arb(self.r1_q)
        self.rsb_a = G.q_to_arb(self.rsb_q)
        self.delta_a = self.r1_a - self.r0_a
        self.c_a = G.q_to_arb(self.c_q)
        self.c0_a = ONE - self.c_a
        self.au_a = G.q_to_arb(self.au_q)
        self.av_a = G.q_to_arb(self.av_q)
        self.d_a = G.q_to_arb(self.d_q)
        self.d2_a = self.d_a * self.d_a
        self.auav_a = self.au_a * self.av_a
        self.apd2_a = (self.au_a + self.av_a) * self.d2_a
        self.amd2_a = (self.au_a - self.av_a) * self.d2_a
        self.eps_a = G.q_to_arb(self.eps_q)
        self.ssb_a = (ONE - self.rsb_a * self.rsb_a).sqrt()
        self.w_opp = (ONE + self.r_a) / arb(4) if self.sign_k_neg else (ONE - self.r_a) / arb(4)
        self.w_sam = (ONE - self.r_a) / arb(4) if self.sign_k_neg else (ONE + self.r_a) / arb(4)

        self.th0_mr = arb_to_B48(self.r0_a.asin(), extra_rad=2048)
        self.th_sb_mr = arb_to_B48(self.rsb_a.asin(), extra_rad=2048)
        self.th0_a = arb_from_B48(self.th0_mr)
        self.th_sb_a = arb_from_B48(self.th_sb_mr)

        self.panels_r0 = self._mk_gl3_table(self.th0_a, n_r0)
        self.panels_sb = self._mk_gl3_table(self.th_sb_a, n_sb)

    def ppf(self, q: Q) -> arb:
        return self.ppf_tbl.get_arb(q)

    # --- GL3 Plackett (exact mirror of mkPlackettGL3Panel48 / evalPlackettGL3Panel48) ---

    @staticmethod
    def _mk_gl3_panel(t0: arb, t1: arb):
        tm = (t0 + t1) * HALF
        half_h = (t1 - t0) * HALF
        off = SQRT3DIV5 * half_h
        tL, tR = tm - off, tm + off
        nodes = []
        for tn in (tL, tm, tR):
            sn, cn = tn.sin(), tn.cos()
            pn = ONE / (TWO * cn * cn)
            qn = sn * pn
            nodes.append((pn, qn))
        s0, c0 = t0.sin(), t0.cos()
        s1, c1 = t1.sin(), t1.cos()
        T0 = (s0 / c0).union(s1 / c1)
        E0 = (ONE / (TWO * c0)).union(ONE / (TWO * c1))
        T1 = ONE + T0 * T0
        T2 = T0 * T1
        T3 = (TWO * T0 * T2 + T1 * T1) / arb(3)
        T4 = (T0 * T3 + T1 * T2) * HALF
        T5 = (TWO * (T0 * T4 + T1 * T3) + T2 * T2) / arb(5)
        T6 = (T0 * T5 + T1 * T4 + T2 * T3) / arb(3)
        T7 = (TWO * (T0 * T6 + T1 * T5 + T2 * T4) + T3 * T3) / arb(7)
        p = [T1 * HALF, T2, arb(3) * T3 * HALF, TWO * T4, arb(5) * T5 * HALF, arb(3) * T6, arb(7) * T7 * HALF]
        E = [E0]
        q = []
        T = [T0, T1, T2, T3, T4, T5, T6]
        for k in range(7):
            qk = arb(0)
            for j in range(k + 1):
                qk += E[j] * T[k - j]
            q.append(qk)
            if k < 6:
                E.append(qk / arb(k + 1))
        return (nodes, p, q)

    def _mk_gl3_table(self, th_max: arb, n: int):
        h = th_max / arb(n)
        h_div_18 = h * INV18
        # Match Lean's B48 quantization of h^7 / 2800 (which floors at ~3 ULPs when n_sb >= 40 at high r_sb!):
        h7_div_2800 = arb_from_B48(arb_to_B48((h ** 7) * INV2800, extra_rad=4))
        panels = [self._mk_gl3_panel(arb(k) * h, arb(k + 1) * h) for k in range(n)]
        return (h_div_18, h7_div_2800, panels)

    @staticmethod
    def _eval_gl3_panel(h_div_18: arb, h7_div_2800: arb, A: arb, B2: arb, panel) -> arb:
        nodes, p, q = panel
        fL = (-(A * nodes[0][0] + B2 * nodes[0][1])).exp()
        fM = (-(A * nodes[1][0] + B2 * nodes[1][1])).exp()
        fR = (-(A * nodes[2][0] + B2 * nodes[2][1])).exp()
        quad = h_div_18 * (arb(5) * (fL + fR) + arb(8) * fM)
        q0_raw = A * p[0] + B2 * q[0]
        q0_lo = max(arb(0), arb(q0_raw.lower()))
        w0 = arb(0).union((-q0_lo).exp())
        u = [None] + [-(A * p[k] + B2 * q[k]) for k in range(1, 7)]
        w = [w0]
        for k in range(1, 7):
            s = arb(0)
            for j in range(1, k + 1):
                s += arb(j) * u[j] * w[k - j]
            w.append(s / arb(k))
        err_rad = _abs_max_arb(h7_div_2800 * _abs_max_arb(w[6]))
        return quad + arb(0, err_rad)

    def _eval_gl3_table(self, tbl, A: arb, B2: arb) -> arb:
        h_div_18, h7_div_2800, panels = tbl
        acc = arb(0)
        for p in panels:
            acc += self._eval_gl3_panel(h_div_18, h7_div_2800, A, B2, p)
        return acc

    def _eval_gl3_range(self, th_lo: arb, th_hi: arb, A: arb, B2: arb, n: int) -> arb:
        if n == 0:
            return arb(0)
        h = (th_hi - th_lo) / arb(n)
        h_div_18 = h * INV18
        h7_div_2800 = arb_from_B48(arb_to_B48((h ** 7) * INV2800, extra_rad=4))
        acc = arb(0)
        for k in range(n):
            p = self._mk_gl3_panel(th_lo + arb(k) * h, th_lo + arb(k + 1) * h)
            acc += self._eval_gl3_panel(h_div_18, h7_div_2800, A, B2, p)
        return acc

    def eval_ell_rho(self, x: arb, y: arb) -> arb:
        u, v = x + y, x - y
        R = (self.au_a * _sq_arb(u) + self.av_a * _sq_arb(v) + self.d2_a).sqrt()
        return self.r0_a + self.delta_a * (-(R - self.d_a)).exp()

    def eval_lsb_q(self, u_q: Q, v_q: Q) -> arb:
        if u_q <= 0 or v_q <= 0:
            return arb(0)
        if u_q >= 1:
            return G.q_to_arb(v_q)
        if v_q >= 1:
            return G.q_to_arb(u_q)
        x, y = self.ppf(u_q), self.ppf(v_q)
        A, B2 = _sq_arb(x) + _sq_arb(y), TWO * x * y
        val = G.q_to_arb(u_q) * G.q_to_arb(v_q) - self._eval_gl3_table(self.panels_sb, A, B2) / (TWO * arb.pi())
        # Add tiny 48-bit rounding cushion (~2e-11)
        return val + arb(0, arb("2e-11"))

    def eval_ellF_q(self, u_q: Q, v_q: Q, n_ex: int = 1) -> Tuple[arb, Tuple[int, int]]:
        if u_q <= 0 or v_q <= 0:
            return arb(0), (CO48, 0)
        if u_q >= 1:
            return G.q_to_arb(v_q), (CO48, 0)
        if v_q >= 1:
            return G.q_to_arb(u_q), (CO48, 0)
        x, y = self.ppf(u_q), self.ppf(v_q)
        rho = self.eval_ell_rho(x, y)
        # Cushion for Lean's B48 evalEllRho48 rounding excess + B48.sinCos01 radius
        # (especially at tail points where x/y have large radius and at high r where 1/sqrt(1-rho^2) ~ 3):
        rho_pad = arb("3e-11") + arb("0.08") * arb(rho.rad())
        rho_lo = arb(rho.lower()) - rho_pad
        rho_hi = arb(rho.upper()) + rho_pad
        if float(rho_lo.lower()) < 0.0:
            rho_lo = arb(0)
        if float(rho_hi.upper()) > 0.999999:
            rho_hi = arb("0.999999")
        th1_mr = arb_to_B48(rho_lo.asin().union(rho_hi.asin()), extra_rad=2048)
        th1_a = arb_from_B48(th1_mr)
        A, B2 = _sq_arb(x) + _sq_arb(y), TWO * x * y
        base = G.q_to_arb(u_q) * G.q_to_arb(v_q) - self._eval_gl3_table(self.panels_r0, A, B2) / (TWO * arb.pi())
        extra = self._eval_gl3_range(self.th0_a, th1_a, A, B2, n_ex) / (TWO * arb.pi())
        return (base - extra) + arb(0, arb("3e-11")), th1_mr

    # --- Gradients & Plain / Aff2 Jets & Hessians ---

    def eval_ell_grad_int(self, x: arb, y: arb) -> Tuple[arb, arb]:
        u, v = x + y, x - y
        R = (self.au_a * _sq_arb(u) + self.av_a * _sq_arb(v) + self.d2_a).sqrt()
        dex = self.delta_a * (-(R - self.d_a)).exp()
        rho = self.r0_a + dex
        sr = (ONE - _sq_arb(rho)).sqrt()
        invR = ONE / R
        sx = (self.au_a * u + self.av_a * v) * invR
        sy = (self.au_a * u - self.av_a * v) * invR
        za = (y + rho * x) / sr
        zb = (x + rho * y) / sr
        fa = G._arb_Phi(za) + (dex * sx / sr) * G._arb_phi(za)
        fb = G._arb_Phi(zb) + (dex * sy / sr) * G._arb_phi(zb)
        return fa + arb(0, arb("2e-11")), fb + arb(0, arb("2e-11"))

    def eval_cgrad_pt(self, u_q: Q, v_q: Q) -> Tuple[arb, arb]:
        if (u_q <= 0 and v_q >= 1) or (u_q >= 1 and v_q <= 0):
            u01 = arb(0).union(ONE)
            return self.c_a * u01, self.c_a * u01
        if u_q <= 0 or v_q <= 0:
            return arb(0), arb(0)
        if u_q >= 1 or v_q >= 1:
            return self.c_a, self.c_a
        fa, fb = self.eval_ell_grad_int(self.ppf(u_q), self.ppf(v_q))
        return self.c_a * fa, self.c_a * fb

    def eval_cgrad_box(self, ul: Q, uh: Q, vl: Q, vh: Q) -> Tuple[arb, arb]:
        if (ul <= 0 and vh >= 1) or (uh >= 1 and vl <= 0):
            u01 = arb(0).union(ONE)
            return self.c_a * u01, self.c_a * u01
        da0, db0 = self.eval_cgrad_pt(ul, vl)
        da1, db1 = self.eval_cgrad_pt(uh, vh)
        return da0.union(da1), db0.union(db1)

    def eval_lsb_grad_pt(self, u_q: Q, v_q: Q) -> Tuple[arb, arb]:
        if (u_q <= 0 and v_q >= 1) or (u_q >= 1 and v_q <= 0):
            u01 = arb(0).union(ONE)
            return u01, u01
        if u_q <= 0 or v_q <= 0:
            return arb(0), arb(0)
        if u_q >= 1 or v_q >= 1:
            return ONE, ONE
        x, y = self.ppf(u_q), self.ppf(v_q)
        return (G._arb_Phi((y + self.rsb_a * x) / self.ssb_a) + arb(0, arb("2e-11")),
                G._arb_Phi((x + self.rsb_a * y) / self.ssb_a) + arb(0, arb("2e-11")))

    def eval_lsb_grad_box(self, ul: Q, uh: Q, vl: Q, vh: Q) -> Tuple[arb, arb]:
        if (ul <= 0 and vh >= 1) or (uh >= 1 and vl <= 0):
            u01 = arb(0).union(ONE)
            return u01, u01
        da0, db0 = self.eval_lsb_grad_pt(ul, vl)
        da1, db1 = self.eval_lsb_grad_pt(uh, vh)
        return da0.union(da1), db0.union(db1)

    @staticmethod
    def _quad_centered(x: arb, y: arb, ac: arb, bc: arb, gc: arb) -> arb:
        x0, y0 = x.mid(), y.mid()
        dx, dy = x - x0, y - y0
        q0 = ac * _sq_arb(x0) + bc * _sq_arb(y0) + gc * x0 * y0
        gx = TWO * ac * x0 + gc * y0
        gy = TWO * bc * y0 + gc * x0
        return q0 + gx * dx + gy * dy + ac * _sq_arb(dx) + bc * _sq_arb(dy) + gc * dx * dy

    def eval_ell_jet_xy(self, x: arb, y: arb):
        u, v = x + y, x - y
        R2 = self.au_a * _sq_arb(u) + self.av_a * _sq_arb(v) + self.d2_a
        R = R2.sqrt()
        invR = ONE / R
        invR3 = _sq_arb(invR) * invR
        dex = self.delta_a * (-(R - self.d_a)).exp()
        rho = self.r0_a + dex
        r2 = _sq_arb(rho)
        s2 = ONE - r2
        invS2 = ONE / s2
        auu, avv = self.au_a * u, self.av_a * v
        sx, sy = (auu + avv) * invR, (auu - avv) * invR
        auav4 = arb(4) * self.auav_a
        x2, y2, xy = _sq_arb(x), _sq_arb(y), x * y
        sxx = (auav4 * y2 + self.apd2_a) * invR3
        syy = (auav4 * x2 + self.apd2_a) * invR3
        sxy = (-auav4 * xy + self.amd2_a) * invR3
        K = (rho * s2 - rho * (x2 + y2) - (ONE + r2) * xy) * _sq_arb(invS2)
        Kdex = K * dex
        xp = (x + rho * y) * invS2
        yp = (y + rho * x) * invS2
        sx2, sy2, sxsy = _sq_arb(sx), _sq_arb(sy), sx * sy
        At = self.r0_a + dex * (ONE - (TWO * xp - x) * sx - (sx2 - sxx) - Kdex * sx2)
        Bt = self.r0_a + dex * (ONE - (TWO * yp - y) * sy - (sy2 - syy) - Kdex * sy2)
        Ct = ONE + dex * (-xp * sy - yp * sx - (sxsy - sxy) - Kdex * sxsy)
        return (rho, -dex * sx, -dex * sy, At, Bt, Ct, K)

    def eval_ell_hess(self, x: arb, y: arb) -> Tuple[arb, arb, arb]:
        rho, _, _, At, Bt, Ct, _ = self.eval_ell_jet_xy(x, y)
        r2 = _sq_arb(rho)
        s2 = ONE - r2
        sr = s2.sqrt()
        invS2 = ONE / s2
        i2s = invS2 * HALF
        k1 = ONE - TWO * r2
        negI2s = -i2s
        neg2RhoI2s = -(rho * invS2)
        negR2I2s = -(r2 * i2s)
        e_aa = self._quad_centered(x, y, k1 * i2s, negI2s, neg2RhoI2s)
        e_bb = self._quad_centered(x, y, negI2s, k1 * i2s, neg2RhoI2s)
        e_ab = self._quad_centered(x, y, negR2I2s, negR2I2s, neg2RhoI2s)
        sc = self.c_a / sr
        return (sc * e_aa.exp() * At, sc * e_ab.exp() * Ct, sc * e_bb.exp() * Bt)

    def eval_ell_jet_aff2(self, x0: arb, y0: arb, rx: arb, ry: arb):
        xA = Aff2.varX(x0)
        yA = Aff2.varY(y0)
        uA = xA.add(yA)
        vA = xA.sub(yA)
        R2A = (uA.sq(rx, ry).scale(self.au_a).add(vA.sq(rx, ry).scale(self.av_a))).add_const(self.d2_a)
        RA = R2A.sqrt(rx, ry)
        if RA is None:
            return None
        invRA = RA.inv(rx, ry)
        if invRA is None:
            return None
        invR3A = invRA.sq(rx, ry).mul(invRA, rx, ry)
        dexA = RA.add_const(-self.d_a).neg().exp(rx, ry).scale(self.delta_a)
        rhoA = dexA.add_const(self.r0_a)
        r2A = rhoA.sq(rx, ry)
        s2A = r2A.neg().add_const(ONE)
        invS2A = s2A.inv(rx, ry)
        srA = s2A.sqrt(rx, ry)
        if invS2A is None or srA is None:
            return None
        auuA = uA.scale(self.au_a)
        avvA = vA.scale(self.av_a)
        sxA = auuA.add(avvA).mul(invRA, rx, ry)
        syA = auuA.sub(avvA).mul(invRA, rx, ry)
        auav4 = arb(4) * self.auav_a
        x2A = xA.sq(rx, ry)
        y2A = yA.sq(rx, ry)
        xyA = xA.mul(yA, rx, ry)
        sxxA = y2A.scale(auav4).add_const(self.apd2_a).mul(invR3A, rx, ry)
        syyA = x2A.scale(auav4).add_const(self.apd2_a).mul(invR3A, rx, ry)
        sxyA = xyA.scale(auav4).neg().add_const(self.amd2_a).mul(invR3A, rx, ry)
        KA = (rhoA.mul(s2A, rx, ry).sub(rhoA.mul(x2A.add(y2A), rx, ry))
              .sub(r2A.add_const(ONE).mul(xyA, rx, ry))).mul(invS2A.sq(rx, ry), rx, ry)
        KdexA = KA.mul(dexA, rx, ry)
        xpA = xA.add(rhoA.mul(yA, rx, ry)).mul(invS2A, rx, ry)
        ypA = yA.add(rhoA.mul(xA, rx, ry)).mul(invS2A, rx, ry)
        sx2A = sxA.sq(rx, ry)
        sy2A = syA.sq(rx, ry)
        sxsyA = sxA.mul(syA, rx, ry)
        AtA = (dexA.mul(
            Aff2.const(ONE)
            .sub(xpA.scale(TWO).sub(xA).mul(sxA, rx, ry))
            .sub(sx2A.sub(sxxA))
            .sub(KdexA.mul(sx2A, rx, ry)), rx, ry)).add_const(self.r0_a)
        BtA = (dexA.mul(
            Aff2.const(ONE)
            .sub(ypA.scale(TWO).sub(yA).mul(syA, rx, ry))
            .sub(sy2A.sub(syyA))
            .sub(KdexA.mul(sy2A, rx, ry)), rx, ry)).add_const(self.r0_a)
        CtA = (dexA.mul(
            xpA.mul(syA, rx, ry).neg()
            .sub(ypA.mul(sxA, rx, ry))
            .sub(sxsyA.sub(sxyA))
            .sub(KdexA.mul(sxsyA, rx, ry)), rx, ry)).add_const(ONE)
        rxA = dexA.mul(sxA, rx, ry).neg()
        ryA = dexA.mul(syA, rx, ry).neg()
        return (rhoA, rxA, ryA, AtA, BtA, CtA, KA, r2A, invS2A, srA, x2A, y2A, xyA)

    def eval_ell_hess_aff2(self, x0: arb, y0: arb, rx: arb, ry: arb) -> Optional[Tuple[Aff2, Aff2, Aff2]]:
        j = self.eval_ell_jet_aff2(x0, y0, rx, ry)
        if j is None:
            return None
        rhoA, _, _, AtA, BtA, CtA, _, r2A, invS2A, srA, x2A, y2A, xyA = j
        invSrA = srA.inv(rx, ry)
        if invSrA is None:
            return None
        i2sA = invS2A.scale(HALF)
        k1A = r2A.scale(TWO).neg().add_const(ONE)
        k1i2sA = k1A.mul(i2sA, rx, ry)
        r2i2sA = r2A.mul(i2sA, rx, ry)
        xy2rA = rhoA.mul(invS2A, rx, ry).mul(xyA, rx, ry).neg()
        e_aaA = k1i2sA.mul(x2A, rx, ry).sub(i2sA.mul(y2A, rx, ry)).add(xy2rA)
        e_bbA = k1i2sA.mul(y2A, rx, ry).sub(i2sA.mul(x2A, rx, ry)).add(xy2rA)
        e_abA = r2i2sA.mul(x2A.add(y2A), rx, ry).neg().add(xy2rA)
        scA = invSrA.scale(self.c_a)
        return (
            scA.mul(e_aaA.exp(rx, ry), rx, ry).mul(AtA, rx, ry),
            scA.mul(e_abA.exp(rx, ry), rx, ry).mul(CtA, rx, ry),
            scA.mul(e_bbA.exp(rx, ry), rx, ry).mul(BtA, rx, ry),
        )

    # --- Leaf Rules (exact mirror of EllTwoPtFastEval.lean) ---

    def try_sb_2d(self, al: Q, ah: Q, bl: Q, bh: Q, n_ex: int = 1):
        m0_hi = G.q_to_arb(G.m0_q(ah, bh))
        if bool(arb((self.c_a * G.q_to_arb(ah) + self.c0_a * m0_hi - self.eps_a).upper()) < arb("-1e-7")):
            return ("sbFast", {})
        f_hi, th_hi = self.eval_ellF_q(ah, bh, n_ex)
        phi_hi = self.c_a * f_hi + self.c0_a * m0_hi - self.eps_a
        if bool(arb(phi_hi.upper()) < arb("-1e-7")):
            return ("sbMono", {"thAhBh": th_hi, "nEx": n_ex})
        lsb_lo = self.eval_lsb_q(al, bl)
        lsb_pos = lsb_lo if bool(arb(lsb_lo.lower()) > 0) else arb(0)
        if bool(arb((phi_hi - lsb_pos).upper()) < arb("-1e-7")):
            return ("sbMono", {"thAhBh": th_hi, "nEx": n_ex})
        am, bm = (al + ah) / 2, (bl + bh) / 2
        ra, rb = G.q_to_arb((ah - al) / 2), G.q_to_arb((bh - bl) / 2)
        da_sm, db_sm = self.eval_cgrad_box(al, ah, bl, bh)
        da_sb, db_sb = self.eval_lsb_grad_box(al, ah, bl, bh)
        dm0 = arb(0) if (ah + bh <= 1) else (ONE if (al + bl >= 1) else arb(0).union(ONE))
        err = _abs_max_arb(da_sm + self.c0_a * dm0 - da_sb) * ra + _abs_max_arb(db_sm + self.c0_a * dm0 - db_sb) * rb
        f_m, th_m = self.eval_ellF_q(am, bm, n_ex)
        m0_m = G.q_to_arb(G.m0_q(am, bm))
        lsb_m = self.eval_lsb_q(am, bm)
        lsb_m_pos = lsb_m if bool(arb(lsb_m.lower()) > 0) else arb(0)
        val = self.c_a * f_m + self.c0_a * m0_m - lsb_m_pos + err - self.eps_a
        if bool(arb(val.upper()) < arb("-1e-7")):
            return ("sbMVT", {"thAmBm": th_m, "nEx": n_ex})
        return None

    def _check_cone_from_jet(self, xCone: arb, yCone: arb, dxHi: arb, dyHi: arb, jet) -> bool:
        rho, rx, ry, At, Bt, Ct, K = jet
        if not (bool(arb(At.lower()) > arb("1e-8")) and bool(arb(Bt.lower()) > arb("1e-8")) and bool(arb(Ct.lower()) >= 0)):
            return False
        rm = self.eval_ell_rho(xCone, yCone)
        sm2 = ONE - _sq_arb(rm)
        invSm2 = ONE / sm2
        drho1 = _abs_max_arb(rx) * dxHi + _abs_max_arb(ry) * dyHi
        drho2 = arb(rho.upper()) - arb(rho.lower())
        drho = drho1 if bool(arb(drho1.upper()) < arb(drho2.upper())) else drho2
        logMHi = _ub_arb(_abs_max_arb(K) * drho)
        pc = -(rm * (rm * xCone + yCone)) * invSm2
        qc = -(rm * (rm * yCone + xCone)) * invSm2
        if bool(arb((pc * qc).lower()) > arb("1e-7")):
            cosh_lo = ONE
        else:
            def tanh_a(z: arb) -> arb:
                e2z = (TWO * z).exp()
                return (e2z - ONE) / (e2z + ONE)
            pMax = tanh_a(_abs_max_arb(pc) * dxHi) * tanh_a(_abs_max_arb(qc) * dyHi)
            cosh_lo = (ONE - pMax) / (ONE + pMax)
        if not bool(arb(cosh_lo.lower()) > arb("1e-8")):
            return False
        expo = -(TWO * rm * dxHi * dyHi) * invSm2 - TWO * logMHi
        tLo = (self.w_sam / self.w_opp) * expo.exp() * cosh_lo
        if not bool(arb(tLo.lower()) > arb("1e-8")):
            return False
        tLoPt = arb(tLo.lower())
        rhs = arb(Ct.upper()) - arb(Ct.lower()) * tLoPt
        if bool(arb(rhs.upper()) < arb("-1e-7")):
            return True
        lhs_sq = _ub_arb(rhs) ** 2
        rhs_sq = arb(At.lower()) * arb(Bt.lower()) * ((ONE + tLoPt) ** 2)
        return bool(arb((rhs_sq - lhs_sq).lower()) > arb("1e-7"))

    def try_cone_cs(self, b: Tuple[Q, ...]) -> Optional[bool]:
        """Returns `False` for plain coneCS, `True` for Aff2 coneCS, or `None` if neither passes."""
        upl, uph, uml, umh, vpl, vph, vml, vmh = b
        if not (uml > 0 and uph < 1 and vml > 0 and vph < 1):
            return None
        xLo, xHi = self.ppf(uml), self.ppf(uph)
        yLo, yHi = self.ppf(vml), self.ppf(vph)
        xBox, yBox = xLo.union(xHi), yLo.union(yHi)
        dxHi = _ub_arb((arb(xHi.upper()) - arb(xLo.lower())) * HALF)
        dyHi = _ub_arb((arb(yHi.upper()) - arb(yLo.lower())) * HALF)
        # Try fast plain coneCS first (much cheaper when it already passes):
        if self._check_cone_from_jet(xBox, yBox, dxHi, dyHi, self.eval_ell_jet_xy(xBox, yBox)):
            return False
        # Try Aff2-boosted coneCS (4x wider collar!):
        x0, rx = xBox.mid(), arb(xBox.rad())
        y0, ry = yBox.mid(), arb(yBox.rad())
        ja = self.eval_ell_jet_aff2(x0, y0, rx, ry)
        if ja is not None:
            rhoB = ja[0].to_ball(rx, ry)
            r2B = _sq_arb(rhoB)
            s2B = ONE - r2B
            if bool(arb(s2B.lower()) > 0):
                invS2B = ONE / s2B
                KB = (rhoB * s2B - rhoB * (_sq_arb(xBox) + _sq_arb(yBox)) - (ONE + r2B) * (xBox * yBox)) * _sq_arb(invS2B)
                jet_aff = (rhoB, ja[1].to_ball(rx, ry), ja[2].to_ball(rx, ry),
                           ja[3].to_ball(rx, ry), ja[4].to_ball(rx, ry), ja[5].to_ball(rx, ry), KB)
                if self._check_cone_from_jet(xBox, yBox, dxHi, dyHi, jet_aff):
                    return True
        return None

    def _eval_L0_and_grad(self, b: Tuple[Q, ...], n_ex: int = 1):
        upl, uph, uml, umh, vpl, vph, vml, vmh = b
        upm, umm = (upl + uph) / 2, (uml + umh) / 2
        vpm, vmm = (vpl + vph) / 2, (vml + vmh) / 2
        am, bm = (upm + umm) / 2, (vpm + vmm) / 2
        xpm, xmm = self.ppf(upm), self.ppf(umm)
        ypm, ymm = self.ppf(vpm), self.ppf(vmm)
        xam, ybm = self.ppf(am), self.ppf(bm)
        da_pm, db_pm = self.eval_ell_grad_int(xpm, ymm)
        da_mp, db_mp = self.eval_ell_grad_int(xmm, ypm)
        da_pp, db_pp = self.eval_ell_grad_int(xpm, ypm)
        da_mm, db_mm = self.eval_ell_grad_int(xmm, ymm)
        da_0, db_0 = self.eval_ell_grad_int(xam, ybm)
        g_sm = [
            self.c_a * (self.w_opp * da_pm + self.w_sam * da_pp - HALF * da_0),
            self.c_a * (self.w_opp * da_mp + self.w_sam * da_mm - HALF * da_0),
            self.c_a * (self.w_opp * db_mp + self.w_sam * db_pp - HALF * db_0),
            self.c_a * (self.w_opp * db_pm + self.w_sam * db_mm - HALF * db_0),
        ]
        f_pm, th_pm = self.eval_ellF_q(upm, vmm, n_ex)
        f_mp, th_mp = self.eval_ellF_q(umm, vpm, n_ex)
        f_pp, th_pp = self.eval_ellF_q(upm, vpm, n_ex)
        f_mm, th_mm = self.eval_ellF_q(umm, vmm, n_ex)
        f_0, th_0 = self.eval_ellF_q(am, bm, n_ex)
        L0 = self.c_a * (self.w_opp * (f_pm + f_mp) + self.w_sam * (f_pp + f_mm) - f_0)
        return L0, g_sm, (th_pm, th_mp, th_pp, th_mm, th_0), (upm, umm, vpm, vmm, am, bm)

    @staticmethod
    def _cholesky4_arb(S):
        L = [[arb(0)] * 4 for _ in range(4)]
        for i in range(4):
            s = S[i][i]
            for k in range(i):
                s -= L[i][k] * L[i][k]
            if not bool(arb(s.lower()) > arb("1e-13")):
                return None
            L[i][i] = s.sqrt()
            for j in range(i + 1, 4):
                s2 = S[j][i]
                for k in range(i):
                    s2 -= L[j][k] * L[i][k]
                L[j][i] = s2 / L[i][i]
        return L

    def _finish_t2_with_S(self, L0: arb, g_sm: List[arb], r_vec: List[arb],
                          S_mat, extra_pen: arb, mids, ths, n_ex: int,
                          b: Tuple[Q, ...]) -> Optional[dict]:
        upl, uph, uml, umh, vpl, vph, vml, vmh = b
        upm, umm, vpm, vmm, am, bm = mids
        # Choose subgradient aPp, aPm, aMp ∈ {0, 1} (or 1/2 if straddling 1):
        def pick_a(ul, uh, vl, vh):
            if uh + vh <= 1:
                return [Q(0)]
            if ul + vl >= 1:
                return [Q(1)]
            return [Q(0), Q(1), Q(1, 2)]

        if not (L0.is_finite() and extra_pen.is_finite()):
            return None
        S_f = np.array([[float(S_mat[i][j].mid()) for j in range(4)] for i in range(4)], dtype=float)
        if not np.all(np.isfinite(S_f)):
            return None
        a_pp_c = pick_a(upl, uph, vpl, vph)
        a_pm_c = pick_a(upl, uph, vml, vmh)
        a_mp_c = pick_a(uml, umh, vpl, vph)
        best = None
        for aPp in a_pp_c:
            for aPm in a_pm_c:
                for aMp in a_mp_c:
                    wPp = self.c0_a * self.w_sam * G.q_to_arb(aPp)
                    wPm = self.c0_a * self.w_opp * G.q_to_arb(aPm)
                    wMp = self.c0_a * self.w_opp * G.q_to_arb(aMp)
                    m0_val = (
                        wPp * G.q_to_arb(upm + vpm - 1)
                        + wPm * G.q_to_arb(upm + vmm - 1)
                        + wMp * G.q_to_arb(umm + vpm - 1)
                    )
                    gt = [
                        (g_sm[0] + wPp + wPm) * r_vec[0],
                        (g_sm[1] + wMp) * r_vec[1],
                        (g_sm[2] + wPp + wMp) * r_vec[2],
                        (g_sm[3] + wPm) * r_vec[3],
                    ]
                    g_f = np.array([float(x.mid()) for x in gt], dtype=float)
                    if not np.all(np.isfinite(g_f)):
                        continue
                    mu_f, _ = opt_diag_mu(S_f, g_f)
                    if not np.all(np.isfinite(mu_f)):
                        continue
                    mu_mrs = [nonneg_pt_B48(float(m)) for m in mu_f]
                    mu_a = [arb_from_B48(mr) for mr in mu_mrs]
                    Smu = [[S_mat[i][j] + (mu_a[i] if i == j else arb(0)) for j in range(4)] for i in range(4)]
                    L = self._cholesky4_arb(Smu)
                    if L is None:
                        continue
                    z = [arb(0)] * 4
                    for i in range(4):
                        s = gt[i]
                        for k in range(i):
                            s -= L[i][k] * z[k]
                        z[i] = s / L[i][i]
                    n2 = sum(zi * zi for zi in z)
                    t2_lb = -HALF * n2 - HALF * sum(mu_a) - extra_pen
                    tot = L0 + m0_val + t2_lb
                    margin = float(tot.lower())
                    if margin > 3e-9:
                        return {
                            "thPm": ths[0], "thMp": ths[1], "thPp": ths[2], "thMm": ths[3], "th0": ths[4],
                            "nEx": n_ex, "mu": mu_mrs, "aPp": aPp, "aPm": aPm, "aMp": aMp, "margin": margin,
                        }
                    if best is None or margin > best:
                        best = margin
        return None

    def try_t2_aff(self, b: Tuple[Q, ...], n_ex_list=(1, 2), l0_cache: Optional[dict] = None) -> Optional[dict]:
        """Exact mirror of `checkLeafT2Aff48` (Aff2 -> Aff4 cubic cancellation + diag mu)."""
        upl, uph, uml, umh, vpl, vph, vml, vmh = b
        if not (uml > 0 and uph < 1 and vml > 0 and vph < 1):
            return None
        al, ah = (upl + uml) / 2, (uph + umh) / 2
        bl, bh = (vpl + vml) / 2, (vph + vmh) / 2
        upm, umm = (upl + uph) / 2, (uml + umh) / 2
        vpm, vmm = (vpl + vph) / 2, (vml + vmh) / 2
        am, bm = (upm + umm) / 2, (vpm + vmm) / 2

        r0 = G.q_to_arb((uph - upl) / 2)
        r1 = G.q_to_arb((umh - uml) / 2)
        r2 = G.q_to_arb((vph - vpl) / 2)
        r3 = G.q_to_arb((vmh - vml) / 2)
        ra = (r0 + r1) * HALF
        rb = (r2 + r3) * HALF

        xpBox = self.ppf(upl).union(self.ppf(uph))
        xmBox = self.ppf(uml).union(self.ppf(umh))
        ypBox = self.ppf(vpl).union(self.ppf(vph))
        ymBox = self.ppf(vml).union(self.ppf(vmh))
        x0Box = self.ppf(al).union(self.ppf(ah))
        y0Box = self.ppf(bl).union(self.ppf(bh))
        xpm, xmm = self.ppf(upm), self.ppf(umm)
        ypm, ymm = self.ppf(vpm), self.ppf(vmm)
        xam, ybm = self.ppf(am), self.ppf(bm)

        k0 = r0 / G._arb_phi(xpm)
        k1 = r1 / G._arb_phi(xmm)
        k2 = r2 / G._arb_phi(ypm)
        k3 = r3 / G._arb_phi(ymm)
        ka0 = (r0 * HALF) / G._arb_phi(xam)
        ka1 = (r1 * HALF) / G._arb_phi(xam)
        kb2 = (r2 * HALF) / G._arb_phi(ybm)
        kb3 = (r3 * HALF) / G._arb_phi(ybm)

        def q_ex(xBox, r):
            ph = G._arb_phi(xBox)
            return _ub_arb(HALF * (_abs_max_arb(xBox) * r * r) / (ph * ph))

        ex0, ex1, ey2, ey3 = q_ex(xpBox, r0), q_ex(xmBox, r1), q_ex(ypBox, r2), q_ex(ymBox, r3)
        exA, eyB = q_ex(x0Box, ra), q_ex(y0Box, rb)
        rx0 = _ub_arb(_abs_max_arb(k0) + ex0)
        rx1 = _ub_arb(_abs_max_arb(k1) + ex1)
        ry2 = _ub_arb(_abs_max_arb(k2) + ey2)
        ry3 = _ub_arb(_abs_max_arb(k3) + ey3)
        rxA = _ub_arb(_abs_max_arb(ka0) + _abs_max_arb(ka1) + exA)
        ryB = _ub_arb(_abs_max_arb(kb2) + _abs_max_arb(kb3) + eyB)

        hPm = self.eval_ell_hess_aff2(xpm, ymm, rx0, ry3)
        hMp = self.eval_ell_hess_aff2(xmm, ypm, rx1, ry2)
        hPp = self.eval_ell_hess_aff2(xpm, ypm, rx0, ry2)
        hMm = self.eval_ell_hess_aff2(xmm, ymm, rx1, ry3)
        h0  = self.eval_ell_hess_aff2(xam, ybm, rxA, ryB)
        if None in (hPm, hMp, hPp, hMm, h0):
            return None

        Z = arb(0)
        def lPm(a): return lift_aff2_to_aff4(a, k0, Z, Z, k3, ex0, ey3)
        def lMp(a): return lift_aff2_to_aff4(a, Z, k1, k2, Z, ex1, ey2)
        def lPp(a): return lift_aff2_to_aff4(a, k0, Z, k2, Z, ex0, ey2)
        def lMm(a): return lift_aff2_to_aff4(a, Z, k1, Z, k3, ex1, ey3)
        def l0(a):  return lift_aff2_to_aff4(a, ka0, ka1, kb2, kb3, exA, eyB)

        q_aa0 = l0(h0[0]).scale(arb("0.25"))
        q_ab0 = l0(h0[1]).scale(arb("0.25"))
        q_bb0 = l0(h0[2]).scale(arb("0.25"))

        m00 = (lPm(hPm[0]).scale(self.w_opp).add(lPp(hPp[0]).scale(self.w_sam)).sub(q_aa0)).scale(r0 * r0)
        m10 = q_aa0.neg().scale(r1 * r0)
        m11 = (lMp(hMp[0]).scale(self.w_opp).add(lMm(hMm[0]).scale(self.w_sam)).sub(q_aa0)).scale(r1 * r1)
        m20 = (lPp(hPp[1]).scale(self.w_sam).sub(q_ab0)).scale(r2 * r0)
        m21 = (lMp(hMp[1]).scale(self.w_opp).sub(q_ab0)).scale(r2 * r1)
        m22 = (lMp(hMp[2]).scale(self.w_opp).add(lPp(hPp[2]).scale(self.w_sam)).sub(q_bb0)).scale(r2 * r2)
        m30 = (lPm(hPm[1]).scale(self.w_opp).sub(q_ab0)).scale(r3 * r0)
        m31 = (lMm(hMm[1]).scale(self.w_sam).sub(q_ab0)).scale(r3 * r1)
        m32 = q_bb0.neg().scale(r3 * r2)
        m33 = (lPm(hPm[2]).scale(self.w_opp).add(lMm(hMm[2]).scale(self.w_sam)).sub(q_bb0)).scale(r3 * r3)

        # Symmetrized cubic L1 sum (exact mirror of sym4Aff4CubicL1):
        c_cubes = _abs_max_arb(m00.g0) + _abs_max_arb(m11.g1) + _abs_max_arb(m22.g2) + _abs_max_arb(m33.g3)
        c_sq = (
            _abs_max_arb(m00.g1 + TWO * m10.g0) + _abs_max_arb(m00.g2 + TWO * m20.g0) + _abs_max_arb(m00.g3 + TWO * m30.g0)
            + _abs_max_arb(m11.g0 + TWO * m10.g1) + _abs_max_arb(m11.g2 + TWO * m21.g1) + _abs_max_arb(m11.g3 + TWO * m31.g1)
            + _abs_max_arb(m22.g0 + TWO * m20.g2) + _abs_max_arb(m22.g1 + TWO * m21.g2) + _abs_max_arb(m22.g3 + TWO * m32.g2)
            + _abs_max_arb(m33.g0 + TWO * m30.g3) + _abs_max_arb(m33.g1 + TWO * m31.g3) + _abs_max_arb(m33.g2 + TWO * m32.g3)
        )
        c_tri = TWO * (
            _abs_max_arb(m10.g2 + m20.g1 + m21.g0)
            + _abs_max_arb(m10.g3 + m30.g1 + m31.g0)
            + _abs_max_arb(m20.g3 + m30.g2 + m32.g0)
            + _abs_max_arb(m21.g3 + m31.g2 + m32.g1)
        )
        cubic_l1 = c_cubes + c_sq + c_tri

        def err1(a: Aff4):
            return arb(a.c.rad()) + a.e

        err_l1 = (err1(m00) + err1(m11) + err1(m22) + err1(m33)
                  + TWO * (err1(m10) + err1(m20) + err1(m21) + err1(m30) + err1(m31) + err1(m32)))
        extra_pen = HALF * err_l1 + (ONE / arb(6)) * cubic_l1

        S_mat = [
            [m00.c.mid(), m10.c.mid(), m20.c.mid(), m30.c.mid()],
            [m10.c.mid(), m11.c.mid(), m21.c.mid(), m31.c.mid()],
            [m20.c.mid(), m21.c.mid(), m22.c.mid(), m32.c.mid()],
            [m30.c.mid(), m31.c.mid(), m32.c.mid(), m33.c.mid()],
        ]
        for n_ex in n_ex_list:
            if l0_cache is not None and n_ex in l0_cache:
                L0, g_sm, ths, mids = l0_cache[n_ex]
            else:
                L0, g_sm, ths, mids = self._eval_L0_and_grad(b, n_ex)
                if l0_cache is not None:
                    l0_cache[n_ex] = (L0, g_sm, ths, mids)
            res = self._finish_t2_with_S(L0, g_sm, [r0, r1, r2, r3], S_mat, extra_pen, mids, ths, n_ex, b)
            if res is not None:
                return res
            if L0.is_finite() and float(L0.rad()) < min(1e-7, 0.05 * abs(float(L0.mid()))):
                break
        return None

    def try_t2_fast(self, b: Tuple[Q, ...], n_ex_list=(1, 2), l0_cache: Optional[dict] = None) -> Optional[dict]:
        """Exact mirror of `checkLeafT2Fast48` (plain 48-bit Hessian + diag mu)."""
        upl, uph, uml, umh, vpl, vph, vml, vmh = b
        if not (uml > 0 and uph < 1 and vml > 0 and vph < 1):
            return None
        al, ah = (upl + uml) / 2, (uph + umh) / 2
        bl, bh = (vpl + vml) / 2, (vph + vmh) / 2
        r0 = G.q_to_arb((uph - upl) / 2)
        r1 = G.q_to_arb((umh - uml) / 2)
        r2 = G.q_to_arb((vph - vpl) / 2)
        r3 = G.q_to_arb((vmh - vml) / 2)
        r_vec = [r0, r1, r2, r3]

        xp = self.ppf(upl).union(self.ppf(uph))
        xm = self.ppf(uml).union(self.ppf(umh))
        yp = self.ppf(vpl).union(self.ppf(vph))
        ym = self.ppf(vml).union(self.ppf(vmh))
        x0 = self.ppf(al).union(self.ppf(ah))
        y0 = self.ppf(bl).union(self.ppf(bh))
        pm = self.eval_ell_hess(xp, ym)
        mp = self.eval_ell_hess(xm, yp)
        pp = self.eval_ell_hess(xp, yp)
        mm = self.eval_ell_hess(xm, ym)
        z0 = self.eval_ell_hess(x0, y0)
        q_aa0, q_ab0, q_bb0 = z0[0] * arb("0.25"), z0[1] * arb("0.25"), z0[2] * arb("0.25")
        H = [
            [self.w_opp * pm[0] + self.w_sam * pp[0] - q_aa0, -q_aa0, self.w_sam * pp[1] - q_ab0, self.w_opp * pm[1] - q_ab0],
            [-q_aa0, self.w_opp * mp[0] + self.w_sam * mm[0] - q_aa0, self.w_opp * mp[1] - q_ab0, self.w_sam * mm[1] - q_ab0],
            [self.w_sam * pp[1] - q_ab0, self.w_opp * mp[1] - q_ab0, self.w_opp * mp[2] + self.w_sam * pp[2] - q_bb0, -q_bb0],
            [self.w_opp * pm[1] - q_ab0, self.w_sam * mm[1] - q_ab0, -q_bb0, self.w_opp * pm[2] + self.w_sam * mm[2] - q_bb0],
        ]
        S_mat = [[r_vec[i] * H[i][j].mid() * r_vec[j] for j in range(4)] for i in range(4)]
        rad_sum = sum(arb(H[i][j].rad()) * r_vec[i] * r_vec[j] for i in range(4) for j in range(4))
        extra_pen = HALF * rad_sum
        for n_ex in n_ex_list:
            if l0_cache is not None and n_ex in l0_cache:
                L0, g_sm, ths, mids = l0_cache[n_ex]
            else:
                L0, g_sm, ths, mids = self._eval_L0_and_grad(b, n_ex)
                if l0_cache is not None:
                    l0_cache[n_ex] = (L0, g_sm, ths, mids)
            res = self._finish_t2_with_S(L0, g_sm, r_vec, S_mat, extra_pen, mids, ths, n_ex, b)
            if res is not None:
                return res
            if L0.is_finite() and float(L0.rad()) < min(1e-7, 0.05 * abs(float(L0.mid()))):
                break
        return None

    def try_lip(self, b: Tuple[Q, ...], n_ex_list=(1, 2)) -> Optional[dict]:
        """Exact mirror of `checkLeafLip48` (Baumann MVT + SB substitution)."""
        upl, uph, uml, umh, vpl, vph, vml, vmh = b
        al, ah = (upl + uml) / 2, (uph + umh) / 2
        bl, bh = (vpl + vml) / 2, (vph + vmh) / 2
        skip_pm = (upl <= 0 and vmh >= 1) or (uph >= 1 and vml <= 0)
        skip_mp = (uml <= 0 and vph >= 1) or (umh >= 1 and vpl <= 0)
        skip_pp = (upl <= 0 and vph >= 1) or (uph >= 1 and vpl <= 0)
        skip_mm = (uml <= 0 and vmh >= 1) or (umh >= 1 and vml <= 0)

        def want_sb(ul: Q, uh: Q, vl: Q, vh: Q) -> bool:
            um, vm = (ul + uh) / 2, (vl + vh) / 2
            f_m, _ = self.eval_ellF_q(um, vm, n_ex_list[0])
            ph_m = self.c_a * f_m + self.c0_a * G.q_to_arb(G.m0_q(um, vm))
            return bool(arb((self.eval_lsb_q(ul, vl) + self.eps_a - ph_m).lower()) > arb("1e-5"))

        sb_pm = want_sb(upl, uph, vml, vmh)
        sb_mp = want_sb(uml, umh, vpl, vph)
        sb_pp = want_sb(upl, uph, vpl, vph)
        sb_mm = want_sb(uml, umh, vml, vmh)
        is_bdry = (uml == 0 or uph == 1 or vml == 0 or vph == 1)
        if not (is_bdry or sb_pm or sb_mp or sb_pp or sb_mm):
            return None

        MARGIN = arb("1e-9")

        def try_cfg(s_pm: bool, s_mp: bool, s_pp: bool, s_mm: bool):
            def dphi_or_zero(skip, use_sb, ul, uh, vl, vh):
                if skip or use_sb:
                    return arb(0), arb(0)
                return self.eval_cgrad_box(ul, uh, vl, vh)

            l_pm_a, l_pm_b = dphi_or_zero(skip_pm, s_pm, upl, uph, vml, vmh)
            l_mp_a, l_mp_b = dphi_or_zero(skip_mp, s_mp, uml, umh, vpl, vph)
            l_pp_a, l_pp_b = dphi_or_zero(skip_pp, s_pp, upl, uph, vpl, vph)
            l_mm_a, l_mm_b = dphi_or_zero(skip_mm, s_mm, uml, umh, vml, vmh)
            l_0_a, l_0_b = self.eval_cgrad_box(al, ah, bl, bh)

            use_pp_m0 = (not s_pp) and (upl + vpl >= 1)
            use_pm_m0 = (not s_pm) and (upl + vml >= 1)
            use_mp_m0 = (not s_mp) and (uml + vpl >= 1)
            c0_sam = self.c0_a * self.w_sam
            c0_opp = self.c0_a * self.w_opp

            g_tot = [
                self.w_opp * l_pm_a + self.w_sam * l_pp_a - HALF * l_0_a + (c0_sam if use_pp_m0 else arb(0)) + (c0_opp if use_pm_m0 else arb(0)),
                self.w_opp * l_mp_a + self.w_sam * l_mm_a - HALF * l_0_a + (c0_opp if use_mp_m0 else arb(0)),
                self.w_opp * l_mp_b + self.w_sam * l_pp_b - HALF * l_0_b + (c0_sam if use_pp_m0 else arb(0)) + (c0_opp if use_mp_m0 else arb(0)),
                self.w_opp * l_pm_b + self.w_sam * l_mm_b - HALF * l_0_b + (c0_opp if use_pm_m0 else arb(0)),
            ]
            lo_q = [upl, uml, vpl, vml]
            hi_q = [uph, umh, vph, vmh]
            xc = []
            err_sum = arb(0)
            for j in range(4):
                glo = arb(g_tot[j].lower())
                ghi = arb(g_tot[j].upper())
                w = G.q_to_arb(hi_q[j] - lo_q[j])
                if bool(glo > MARGIN):
                    xc.append(lo_q[j])
                elif bool(glo >= -MARGIN):
                    return None
                elif bool(ghi < -MARGIN):
                    xc.append(hi_q[j])
                elif bool(ghi <= MARGIN):
                    return None
                elif bool(-TWO * glo < ghi - MARGIN):
                    xc.append(lo_q[j])
                    err_sum += -glo * w
                elif bool(-TWO * glo <= ghi + MARGIN):
                    return None
                elif bool(TWO * ghi < -glo - MARGIN):
                    xc.append(hi_q[j])
                    err_sum += ghi * w
                elif bool(TWO * ghi <= -glo + MARGIN):
                    return None
                else:
                    xc.append((lo_q[j] + hi_q[j]) / 2)
                    mg = -glo if bool(-glo > ghi) else ghi
                    err_sum += mg * (w * HALF)

            upv, umv, vpv, vmv = xc
            av, bv = (upv + umv) / 2, (vpv + vmv) / 2
            m0_v = arb(0)
            if not s_pp:
                m0_v += c0_sam * G.q_to_arb((upv + vpv - 1) if use_pp_m0 else G.m0_q(upl, vpl))
            if not s_pm:
                m0_v += c0_opp * G.q_to_arb((upv + vmv - 1) if use_pm_m0 else G.m0_q(upl, vml))
            if not s_mp:
                m0_v += c0_opp * G.q_to_arb((umv + vpv - 1) if use_mp_m0 else G.m0_q(uml, vpl))

            for n_ex in n_ex_list:
                def cval(skip, use_sb, ul, vl, uv, vv):
                    if use_sb:
                        return self.eval_lsb_q(ul, vl) + self.eps_a, (CO48, 0)
                    if not skip:
                        fv, th = self.eval_ellF_q(uv, vv, n_ex)
                        return self.c_a * fv, th
                    fv, th = self.eval_ellF_q(ul, vl, n_ex)
                    return self.c_a * fv, th

                t_pm, th_pm = cval(skip_pm, s_pm, upl, vml, upv, vmv)
                t_mp, th_mp = cval(skip_mp, s_mp, uml, vpl, umv, vpv)
                t_pp, th_pp = cval(skip_pp, s_pp, upl, vpl, upv, vpv)
                t_mm, th_mm = cval(skip_mm, s_mm, uml, vml, umv, vmv)
                f_0, th_0 = self.eval_ellF_q(av, bv, n_ex)
                t_0 = self.c_a * f_0
                Lv = self.w_opp * (t_pm + t_mp) + self.w_sam * (t_pp + t_mm) - t_0
                enc = Lv + m0_v - err_sum
                if bool(arb(enc.lower()) > arb("1e-7")):
                    return {
                        "sPm": s_pm, "sMp": s_mp, "sPp": s_pp, "sMm": s_mm,
                        "upv": upv, "umv": umv, "vpv": vpv, "vmv": vmv, "av": av, "bv": bv,
                        "thPm": th_pm, "thMp": th_mp, "thPp": th_pp, "thMm": th_mm, "th0": th_0,
                        "nEx": n_ex,
                    }
                if not bool(arb(enc.upper()) > 0):
                    return None
            return None

        res = try_cfg(sb_pm, sb_mp, sb_pp, sb_mm)
        if res is None and is_bdry:
            b_pm = sb_pm or (upl == 0 or uph == 1 or vml == 0 or vmh == 1)
            b_mp = sb_mp or (uml == 0 or umh == 1 or vpl == 0 or vph == 1)
            b_pp = sb_pp or (upl == 0 or uph == 1 or vpl == 0 or vph == 1)
            b_mm = sb_mm or (uml == 0 or umh == 1 or vml == 0 or vmh == 1)
            if (b_pm, b_mp, b_pp, b_mm) != (sb_pm, sb_mp, sb_pp, sb_mm):
                res = try_cfg(b_pm, b_mp, b_pp, b_mm)
        return res


# ---------------------------------------------------------------------------
# Adaptive 4D Fast Tree Builder & Lean 4 Emitter
# ---------------------------------------------------------------------------

def solve_4d_fast_tree(ev: FastEllEvaluator, sb: Tuple[Q, ...], b0: Tuple[Q, ...],
                       stats: Dict[str, int], max_depth: int = 36) -> str:
    b = G.prop_box_4d(sb, b0)
    if G.box4_empty(b):
        stats["pruned"] += 1
        return ".pruned"
    upl, uph, uml, umh, vpl, vph, vml, vmh = b
    al, ah = (upl + uml) / 2, (uph + umh) / 2
    bl, bh = (vpl + vml) / 2, (vph + vmh) / 2

    # Rule 2: SB dominance on center
    sb_res = ev.try_sb_2d(al, ah, bl, bh)
    if sb_res is not None:
        kind, info = sb_res
        stats[kind] += 1
        if kind == "sbFast":
            return ".sbFast"
        if kind == "sbMono":
            iah, ibh = ev.ppf_tbl.intern(ah), ev.ppf_tbl.intern(bh)
            ial, ibl = ev.ppf_tbl.intern(al), ev.ppf_tbl.intern(bl)
            return f"(.sbMono {iah} {ibh} {ial} {ibl} {B48_to_lean(info['thAhBh'])} {info['nEx']})"
        am, bm = (al + ah) / 2, (bl + bh) / 2
        ial, iah = ev.ppf_tbl.intern(al), ev.ppf_tbl.intern(ah)
        ibl, ibh = ev.ppf_tbl.intern(bl), ev.ppf_tbl.intern(bh)
        iam, ibm = ev.ppf_tbl.intern(am), ev.ppf_tbl.intern(bm)
        return f"(.sbMVT {ial} {iah} {ibl} {ibh} {iam} {ibm} {B48_to_lean(info['thAmBm'])} {info['nEx']})"

    # Rule 3: coneCS (plain or Aff2)
    cone_res = ev.try_cone_cs(b)
    if cone_res is not None:
        stats["coneCSAff2" if cone_res else "coneCS"] += 1
        iuml, iuph = ev.ppf_tbl.intern(uml), ev.ppf_tbl.intern(uph)
        ivml, ivph = ev.ppf_tbl.intern(vml), ev.ppf_tbl.intern(vph)
        return f"(.coneCS {'true' if cone_res else 'false'} {iuml} {iuph} {ivml} {ivph})"

    # Rule 4: try fast plain t2Fast first (4x faster Lean kernel replay when it already passes!),
    # then fall back to t2Aff BEFORE splitting (preserving the full 4x-8.6x leaf reduction!).
    t2_kind = None
    t2_res = ev.try_t2_fast(b)
    if t2_res is not None:
        t2_kind = "t2Fast"
    else:
        t2_res = ev.try_t2_aff(b)
        if t2_res is not None:
            t2_kind = "t2Aff"

    if t2_res is not None:
        stats[t2_kind] += 1
        upm, umm = (upl + uph) / 2, (uml + umh) / 2
        vpm, vmm = (vpl + vph) / 2, (vml + vmh) / 2
        am, bm = (upm + umm) / 2, (vpm + vmm) / 2
        idxs = [ev.ppf_tbl.intern(q) for q in (
            upl, uph, uml, umh, vpl, vph, vml, vmh, al, ah, bl, bh,
            upm, umm, vpm, vmm, am, bm,
        )]
        ths = " ".join(B48_to_lean(t2_res[k]) for k in ("thPm", "thMp", "thPp", "thMm", "th0"))
        mus = " ".join(B48_to_lean(m) for m in t2_res["mu"])
        as_ = " ".join(G.q_to_lean(t2_res[k]) for k in ("aPp", "aPm", "aMp"))
        return f"(.{t2_kind} {' '.join(map(str, idxs))} {ths} {t2_res['nEx']} {mus} {as_})"

    # Rule 5: lip (boundary / SB-corner MVT)
    lip_res = ev.try_lip(b)
    if lip_res is not None:
        stats["lip"] += 1
        idxs = [ev.ppf_tbl.intern(q) for q in (
            upl, uph, uml, umh, vpl, vph, vml, vmh, al, ah, bl, bh,
            lip_res["upv"], lip_res["umv"], lip_res["vpv"], lip_res["vmv"],
            lip_res["av"], lip_res["bv"],
        )]
        flags = " ".join("true" if lip_res[k] else "false" for k in ("sPm", "sMp", "sPp", "sMm"))
        ths = " ".join(B48_to_lean(lip_res[k]) for k in ("thPm", "thMp", "thPp", "thMm", "th0"))
        return f"(.lip {flags} {' '.join(map(str, idxs))} {ths} {lip_res['nEx']})"

    if max_depth <= 0:
        raise RuntimeError(f"Exceeded max_depth on box {b}")

    ws = [uph - upl, umh - uml, vph - vpl, vmh - vml]
    ax = max(range(4), key=lambda i: ws[i])
    m = (b[2 * ax] + b[2 * ax + 1]) / 2
    bl_ = list(b); bl_[2 * ax + 1] = m
    bh_ = list(b); bh_[2 * ax] = m
    lo_s = solve_4d_fast_tree(ev, sb, tuple(bl_), stats, max_depth - 1)
    hi_s = solve_4d_fast_tree(ev, sb, tuple(bh_), stats, max_depth - 1)
    return f"(.split{ax} {lo_s} {hi_s})"


def spec_to_lean_fast(spec: dict) -> str:
    return (
        f"{{ r := {G.q_to_lean(spec['r'])}, r_ell0 := {G.q_to_lean(spec['r0'])}, "
        f"r_ell1 := {G.q_to_lean(spec['r1'])}, r_sb := {G.q_to_lean(spec['rsb'])}, "
        f"c_ell := {G.q_to_lean(spec['c'])}, a_u := {G.q_to_lean(spec['au'])}, "
        f"a_v := {G.q_to_lean(spec['av'])}, d_ell := {G.q_to_lean(spec['d'])}, "
        f"eps := {G.q_to_lean(spec['eps'])} }}"
    )


def slab_to_lean(sb: Tuple[Q, ...]) -> str:
    names = ("aLo", "aHi", "bLo", "bHi", "twoHMin", "twoHMax", "twoLMin", "twoLMax")
    return "{ " + ", ".join(f"{n} := {G.q_to_lean(q)}" for n, q in zip(names, sb)) + " }"


def box4_to_lean(b: Tuple[Q, ...]) -> str:
    names = ("upl", "uph", "uml", "umh", "vpl", "vph", "vml", "vmh")
    return "{ " + ", ".join(f"{n} := {G.q_to_lean(q)}" for n, q in zip(names, b)) + " }"


def emit_batch_lean(out_path: str, ns_prefix: str, spec: dict, ev: FastEllEvaluator,
                    items: List[Tuple[Tuple[Q, ...], Tuple[Q, ...], str]]):
    lines = [
        "import YuQ9.Ell.EllTwoPtFastEval",
        "",
        "namespace YuQ9.Ell",
        "",
        f"def {ns_prefix}_spec : EllSpecQ := {spec_to_lean_fast(spec)}",
        f"def {ns_prefix}_th0 : B48 := {B48_to_lean(ev.th0_mr)}",
        f"def {ns_prefix}_thSb : B48 := {B48_to_lean(ev.th_sb_mr)}",
        f"def {ns_prefix}_ppfTbl : Array (QPair × B48) :=",
        ev.ppf_tbl.to_lean(),
        "",
        f"def {ns_prefix}_items : List (SlabBoundsQ × Box4Q × Ell4DFastTree) := [",
    ]
    for idx, (sb, b0, tree_s) in enumerate(items):
        sep = "," if idx + 1 < len(items) else ""
        lines.append(f"  ({slab_to_lean(sb)}, {box4_to_lean(b0)}, {tree_s}){sep}")
    lines += [
        "]",
        "",
        f"theorem {ns_prefix}_ok : checkEll4DFastBatch {ns_prefix}_spec "
        f"{'true' if ev.sign_k_neg else 'false'} {ns_prefix}_th0 {ns_prefix}_thSb "
        f"{ev.n_r0} {ev.n_sb} {ns_prefix}_ppfTbl {ns_prefix}_items = true := by",
        "  decide +kernel",
        "",
        "end YuQ9.Ell",
        "",
    ]
    os.makedirs(os.path.dirname(os.path.abspath(out_path)), exist_ok=True)
    with open(out_path, "w") as f:
        f.write("\n".join(lines))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--anchor", default=os.path.join(ROOT, "refs/q9_audit_bundle/anchors/phi_ell_cert_r0637.json"))
    ap.add_argument("--slab", type=int, default=17)
    ap.add_argument("--sign", type=int, default=-1)
    ap.add_argument("--shard-start", type=int, default=0)
    ap.add_argument("--shard-count", type=int, default=1)
    ap.add_argument("--n-r0", type=int, default=6)
    ap.add_argument("--n-sb", type=int, default=6)
    ap.add_argument("--prefix", default="BenchFast")
    ap.add_argument("--out", default="/tmp/bench_fast_s17.lean")
    args = ap.parse_args()

    data, spec = G.load_spec_dict(args.anchor)
    # Build slab schedule using gen_ell_twopt_lean's exact slab decomposition:
    ev = FastEllEvaluator(spec, sign_k=args.sign, n_r0=args.n_r0, n_sb=args.n_sb)
    s_info = data["slabs"][args.slab]
    ab_str = s_info["active_box"]
    p1, p2 = ab_str.split("x")
    a_lo, a_hi = [Q(t.strip()) for t in p1.strip("[]").split(",")]
    b_lo, b_hi = [Q(t.strip()) for t in p2.strip("[]").split(",")]
    sb = (a_lo, a_hi, b_lo, b_hi, Q(0), Q(2) * a_hi, Q(0), Q(2) * b_hi)
    # Build initial 4D seed boxes for this slab matching gen_ell_twopt_lean:
    root_box = (a_lo, Q(1), Q(0), a_hi, b_lo, Q(1), Q(0), b_hi)
    # Split root_box into 256 uniform sub-boxes (representative bulk shards):
    boxes = [G.prop_box_4d(sb, root_box)]
    while len(boxes) < 256:
        nxt = []
        for b in boxes:
            ws = [b[1] - b[0], b[3] - b[2], b[5] - b[4], b[7] - b[6]]
            ax = max(range(4), key=lambda i: ws[i])
            m = (b[2 * ax] + b[2 * ax + 1]) / 2
            bl = list(b); bl[2 * ax + 1] = m
            bh = list(b); bh[2 * ax] = m
            for cand in (tuple(bl), tuple(bh)):
                cp = G.prop_box_4d(sb, cand)
                if not G.box4_empty(cp):
                    nxt.append(cp)
        boxes = nxt
    sel = boxes[args.shard_start : args.shard_start + args.shard_count]
    stats = {"pruned": 0, "sbFast": 0, "sbMono": 0, "sbMVT": 0, "coneCS": 0,
             "coneCSAff2": 0, "t2Aff": 0, "t2Fast": 0, "lip": 0}
    t0 = time.time()
    items = []
    for b0 in sel:
        tree_s = solve_4d_fast_tree(ev, sb, b0, stats)
        items.append((sb, b0, tree_s))
    dt = time.time() - t0
    emit_batch_lean(args.out, args.prefix, spec, ev, items)
    tot_leaves = sum(stats.values())
    print(f"Generated {len(items)} shards (slab={args.slab}, sign={args.sign}) in {dt:.2f}s -> {args.out}")
    print(f"  ppfTbl entries: {len(ev.ppf_tbl.entries)}, total leaves: {tot_leaves}")
    print(f"  breakdown: {stats}")


if __name__ == "__main__":
    main()
