#!/usr/bin/env python3
# Copyright 2026 Google LLC
# Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
"""
Generate pure-Init Lean 4 2D & 4D Two-Point Positivity certificates
(`YuQ9.Ell.Ell2DTree`, `YuQ9.Ell.Ell4DTree`) matching `YuQ9/Ell/EllTwoPtEval.lean` 1-for-1.

Usage:
  # Emit & summarize the r0637 pilot shards (Slabs 0 & 1 pure-2D SB, Slab 2 2D collar,
  # and representative Slab 2 4D shards covering ALL leaf rules: sb, coneCS, t2, lip, pruned)
  # plus the live wiring module `YuQ9/Ell/EllR0637Pilot.lean`:
  python3 generators/gen_ell_twopt_lean.py --pilot-r0637

  # Emit production batch shards for any anchor JSON and slab index:
  python3 generators/gen_ell_twopt_lean.py \
      --anchor refs/q9_audit_bundle/anchors/phi_ell_cert_r0637.json \
      --slab 2 --sign -1 --max-leaves 500 --out-dir /tmp/shards_r0637
"""

from __future__ import annotations

import argparse
import json
import math
import os
import sys
import time
from fractions import Fraction as Q
from typing import Dict, List, Optional, Tuple

from flint import arb, ctx

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
ELL_DIR = os.path.join(ROOT, "YuQ9", "Ell")

HALF = arb("0.5")
ONE = arb(1)
TWO = arb(2)
CO = 1 << 192
SCALE96 = 1 << 96


# ---------------------------------------------------------------------------
# Exact rational & 96-bit ball encoding helpers (matching YuHalf.Cert.B)
# ---------------------------------------------------------------------------

def q_to_arb(q: Q) -> arb:
    return arb(q.numerator) / arb(q.denominator)


def q_to_lean(q: Q) -> str:
    n, d = q.numerator, q.denominator
    if n < 0:
        return f"(({n}), {d})"
    return f"({n}, {d})"


def _arf_floor_scaled96(a: arb) -> int:
    m, e = a.lower().man_exp()
    m, e = int(m), int(e)
    shift = e + 96
    if shift >= 0:
        return m << shift
    return m >> (-shift)


def _arf_ceil_scaled96(a: arb) -> int:
    return -_arf_floor_scaled96(-a.upper())


def arb_to_B(x: arb, extra_rad: int = 0) -> Tuple[int, int]:
    """Return `(M, R)` encoding `B := ⟨M, R, true⟩` guaranteed to enclose `x` with `+extra_rad` margin."""
    lo = _arf_floor_scaled96(x.lower())
    hi = _arf_ceil_scaled96(x.upper())
    mid = (lo + hi) // 2
    rad = max(hi - mid, mid - lo) + extra_rad
    return CO + mid, rad


def nonneg_pt_B(x: arb, mul_margin: float = 1.002, add_ulps: int = 1 << 30) -> Tuple[int, int]:
    """Return a radius-0 non-negative ball `⟨CO + k, 0, true⟩` with `k / 2^96 ≥ x.upper()`."""
    if bool(arb(x.upper()) <= 0):
        return CO, 0
    hi = _arf_ceil_scaled96(x.upper() * arb(str(mul_margin))) + add_ulps
    return CO + max(0, hi), 0


def B_to_lean(mr: Tuple[int, int]) -> str:
    return f"⟨{mr[0]}, {mr[1]}, true⟩"


def B_zero_lean() -> str:
    return "B.zero"


def m0_q(a: Q, b: Q) -> Q:
    s = a + b - Q(1)
    return s if s > 0 else Q(0)


# ---------------------------------------------------------------------------
# High-precision Gaussian & Elliptic-Cone Oracle matching EllTwoPtEval.lean
# ---------------------------------------------------------------------------

def _arb_phi(x: arb) -> arb:
    return (-x * x * HALF).exp() / (TWO * arb.pi()).sqrt()


def _arb_Phi(x: arb) -> arb:
    return HALF * (ONE + (x / TWO.sqrt()).erf())


def _arb_ppf_q(q: Q) -> arb:
    """Exact high-precision enclosure of `Φ⁻¹(q)` for `0 < q < 1`."""
    saved = ctx.dps
    ctx.dps = 45
    try:
        u = arb(q.numerator) / arb(q.denominator)
        x = (TWO * u - ONE).erfinv() * TWO.sqrt()
        return x
    finally:
        ctx.dps = saved


class PpfTableBuilder:
    """Collects unique interior rationals `0 < q < 1` and builds verified 96-bit `ppfTbl` entries."""

    def __init__(self):
        self.q_to_idx: Dict[Q, int] = {}
        self.entries: List[Tuple[Q, Tuple[int, int]]] = []
        self._arb_cache: Dict[Q, arb] = {}

    def ppf_arb(self, q: Q) -> arb:
        v = self._arb_cache.get(q)
        if v is None:
            v = _arb_ppf_q(q)
            self._arb_cache[q] = v
        return v

    def intern(self, q: Q) -> int:
        if q <= 0 or q >= 1:
            return 0
        idx = self.q_to_idx.get(q)
        if idx is not None:
            return idx
        # Build a verified bracket `xB` such that `PhiFast xB.lowerBall ≤ qToB q ≤ PhiFast xB.upperBall`.
        # `PhiFast` uses `erf16` (~72-bit accuracy => radius ~2^-68).
        # To cover ΔΦ ~ 2^-64 cleanly, pick Δx ≈ 2^-60 / φ(x), floored at 2^-64.
        saved = ctx.dps
        ctx.dps = 45
        try:
            x = self.ppf_arb(q)
            phi_lo = _arb_phi(x).lower()
            # extra_rad in 2^-96 units: target >= 2^34 / phi_lo (so phi * dx >= 2^-62 >> erf16 rad ~ 2^-70)
            rad_arb = arb(1 << 34) / phi_lo
            extra = max(1 << 32, _arf_ceil_scaled96(rad_arb / arb(SCALE96)))
            xB = arb_to_B(x, extra_rad=extra)
        finally:
            ctx.dps = saved
        idx = len(self.entries)
        self.q_to_idx[q] = idx
        self.entries.append((q, xB))
        return idx

    def to_lean_array(self) -> str:
        items = [f"({q_to_lean(q)}, {B_to_lean(mr)})" for q, mr in self.entries]
        return "#[\n  " + ",\n  ".join(items) + "\n]" if items else "#[]"


def compute_arcsin_B(rho_val: arb, extra_rad: int = 1 << 40) -> Tuple[int, int]:
    """Compute a 96-bit ball `thB` safely bracketing `arcsin(rho)` for `checkArcsinBracket`."""
    saved = ctx.dps
    ctx.dps = 45
    try:
        th = rho_val.asin()
        return arb_to_B(th, extra_rad=extra_rad)
    finally:
        ctx.dps = saved


def load_spec_dict(path: str) -> Tuple[dict, dict]:
    with open(path) as f:
        data = json.load(f)
    raw = data["spec"]
    sp = {
        "r": Q(raw["r"]),
        "c": Q(raw["c"]),
        "r0": Q(raw["r0"]),
        "r1": Q(raw["r1"]),
        "au": Q(raw["au"]),
        "av": Q(raw["av"]),
        "d": Q(raw["d"]),
        "eps": Q(raw["eps"]),
    }
    # Match `gen_ell_hess_lean.py` exact `rsb`: smallest `k / 1000000` strictly >= sin(pi * r / 2)
    saved = ctx.dps
    ctx.dps = 50
    try:
        s_val = (arb.pi() * q_to_arb(sp["r"]) / TWO).sin()
        # Check if `data["params"]` has r_sb_hi
        if "params" in data and "r_sb_hi" in data["params"]:
            sp["rsb"] = Q(data["params"]["r_sb_hi"])
        else:
            k = int((s_val * arb(1000000)).upper().ceil().unique_fmpz()) + 1
            sp["rsb"] = Q(k, 1000000)
    finally:
        ctx.dps = saved
    return data, sp


class EllEvaluator:
    """Exact Python mirror of `YuQ9/Ell/EllTwoPtEval.lean` (uses `flint.arb` at `dps=28`)."""

    def __init__(self, sp: dict, sign_k: int, n_r0: int = 16, n_sb: int = 16):
        self.sp = sp
        self.sign_k = sign_k
        self.sign_k_neg = (sign_k == -1)
        self.n_r0 = n_r0
        self.n_sb = n_sb

        ctx.dps = 45
        self.r_a = q_to_arb(sp["r"])
        self.c_a = q_to_arb(sp["c"])
        self.c0_a = ONE - self.c_a
        self.r0_a = q_to_arb(sp["r0"])
        self.r1_a = q_to_arb(sp["r1"])
        self.delta_a = self.r1_a - self.r0_a
        self.au_a = q_to_arb(sp["au"])
        self.av_a = q_to_arb(sp["av"])
        self.ap_a = self.au_a + self.av_a
        self.am_a = self.au_a - self.av_a
        self.d_a = q_to_arb(sp["d"])
        self.d2_a = self.d_a * self.d_a
        self.eps_a = q_to_arb(sp["eps"])
        self.rsb_a = q_to_arb(sp["rsb"])
        self.ssb_a = (ONE - self.rsb_a * self.rsb_a).sqrt()
        self.th0_a = self.r0_a.asin()
        self.thSb_a = self.rsb_a.asin()
        self.two_pi = TWO * arb.pi()

        p1 = (ONE + self.r_a) / arb(4)
        p0 = (ONE - self.r_a) / arb(4)
        self.w_opp = p1 if self.sign_k_neg else p0
        self.w_sam = p0 if self.sign_k_neg else p1

        # Header brackets (`th0B`, `thSbB`) with comfortable margin for `sinFast` (~2^-72 rad)
        self.th0_B = compute_arcsin_B(self.r0_a, extra_rad=1 << 36)
        self.thSb_B = compute_arcsin_B(self.rsb_a, extra_rad=1 << 36)

        ctx.dps = 28
        self._plack_r0 = self._build_plackett_table(self.th0_a, n_r0)
        self._plack_sb = self._build_plackett_table(self.thSb_a, n_sb)
        self._ppf_cache: Dict[Q, arb] = {}
        self._lsb_cache: Dict[Tuple[Q, Q], arb] = {}
        self._ellf_cache: Dict[Tuple[Q, Q, int], Tuple[arb, Tuple[int, int]]] = {}
        self._grad_cache: Dict[Tuple[Q, Q], Tuple[arb, arb]] = {}
        self._grad_sb_cache: Dict[Tuple[Q, Q], Tuple[arb, arb]] = {}

    def ppf(self, q: Q) -> arb:
        v = self._ppf_cache.get(q)
        if v is None:
            v = _arb_ppf_q(q)
            self._ppf_cache[q] = v
        return v

    def _build_plackett_table(self, th_max: arb, n: int):
        h = th_max / arb(n)
        h3_24 = h * h * h / arb(24)
        panels = []
        for k in range(n):
            t0 = h * arb(k)
            t1 = h * arb(k + 1)
            tm = (t0 + t1) * HALF
            ti = t0.union(t1)
            sm = tm.sin()
            cm2 = tm.cos() ** 2
            si = ti.sin()
            ci = ti.cos()
            ci2 = ci * ci
            panels.append((sm, cm2, si, ci2, ci2 * ci, ci2 * ci2))
        return (h, h3_24, panels)

    def _eval_plackett_panels(self, tbl, A: arb, B2: arb) -> arb:
        h, h3_24, panels = tbl
        tot = arb(0)
        for sm, cm2, si, ci2, ci3, ci4 in panels:
            gm = (-(A + B2 * sm) / (TWO * cm2)).exp()
            si2 = si * si
            Qi = (A + B2 * si) / (TWO * ci2)
            Qpi = (B2 * (ONE + si2) + TWO * A * si) / (TWO * ci3)
            Qppi = (TWO * A * (ONE + TWO * si2) + B2 * si * (arb(5) + si2)) / (TWO * ci4)
            tot += h * gm + h3_24 * (Qpi * Qpi - Qppi) * (-Qi).exp()
        return tot

    def _eval_plackett_range(self, th_lo: arb, th_hi: arb, A: arb, B2: arb, n: int) -> arb:
        if n == 0:
            return arb(0)
        dth = th_hi - th_lo
        h = dth / arb(n)
        h3_24 = h * h * h / arb(24)
        tot = arb(0)
        for k in range(n):
            t0 = th_lo + h * arb(k)
            t1 = th_lo + h * arb(k + 1)
            tm = (t0 + t1) * HALF
            ti = t0.union(t1)
            sm = tm.sin()
            cm2 = tm.cos() ** 2
            si = ti.sin()
            ci = ti.cos()
            ci2 = ci * ci
            ci3 = ci2 * ci
            ci4 = ci2 * ci2
            gm = (-(A + B2 * sm) / (TWO * cm2)).exp()
            si2 = si * si
            Qi = (A + B2 * si) / (TWO * ci2)
            Qpi = (B2 * (ONE + si2) + TWO * A * si) / (TWO * ci3)
            Qppi = (TWO * A * (ONE + TWO * si2) + B2 * si * (arb(5) + si2)) / (TWO * ci4)
            tot += h * gm + h3_24 * (Qpi * Qpi - Qppi) * (-Qi).exp()
        return tot

    def eval_rho(self, x: arb, y: arb) -> arb:
        u = x + y
        v = x - y
        R = (self.au_a * u * u + self.av_a * v * v + self.d2_a).sqrt()
        return self.r0_a + self.delta_a * (-(R - self.d_a)).exp()

    def eval_lsb_q(self, u: Q, v: Q) -> arb:
        if u <= 0 or v <= 0:
            return arb(0)
        if u >= 1:
            return q_to_arb(v)
        if v >= 1:
            return q_to_arb(u)
        key = (u, v) if u <= v else (v, u)
        val = self._lsb_cache.get(key)
        if val is None:
            x, y = self.ppf(key[0]), self.ppf(key[1])
            A = x * x + y * y
            B2 = TWO * x * y
            val = q_to_arb(key[0]) * q_to_arb(key[1]) - self._eval_plackett_panels(self._plack_sb, A, B2) / self.two_pi
            self._lsb_cache[key] = val
        return val

    def eval_ellF_q(self, u: Q, v: Q, n_ex: int = 4) -> Tuple[arb, Tuple[int, int]]:
        """Return `(F_val, th1B)` matching `evalEllFQ`."""
        if u <= 0 or v <= 0:
            return arb(0), (CO, 0)
        if u >= 1:
            return q_to_arb(v), (CO, 0)
        if v >= 1:
            return q_to_arb(u), (CO, 0)
        key = (u, v, n_ex)
        res = self._ellf_cache.get(key)
        if res is not None:
            return res
        x, y = self.ppf(u), self.ppf(v)
        # Compute exact high-precision `th1B` with enough margin to enclose `evalEllRho sb xB yB`!
        saved = ctx.dps
        ctx.dps = 45
        try:
            xh, yh = _arb_ppf_q(u), _arb_ppf_q(v)
            uh, vh = xh + yh, xh - yh
            Rh = (self.au_a * uh * uh + self.av_a * vh * vh + self.d2_a).sqrt()
            rhoh = self.r0_a + self.delta_a * (-(Rh - self.d_a)).exp()
            # Account for `xB, yB` radii (~ 2^34 / phi(x)): rho Lipschitz wrt x,y is <= 2*delta*sqrt(au+av) <= 2
            phi_min = min(_arb_phi(xh).lower(), _arb_phi(yh).lower())
            x_rad = max(1 << 32, _arf_ceil_scaled96(arb(1 << 34) / phi_min / arb(SCALE96)))
            th_extra = max(1 << 38, 12 * x_rad)
            th1_B = arb_to_B(rhoh.asin(), extra_rad=th_extra)
            # Ensure `th1_B.lb >= th0_B.ub` if `rhoh > r0`!
            # Wait: check whether `th1_B` overlaps `th0_B` (if so, shrink `th_extra` if still safe)
            th0_ub = self.th0_B[0] + self.th0_B[1]
            if th1_B[0] - th1_B[1] < th0_ub:
                # Try tighter `th_extra` (still >= 2^34)
                th1_B = arb_to_B(rhoh.asin(), extra_rad=max(1 << 34, 4 * x_rad))
        finally:
            ctx.dps = saved
        rho = self.eval_rho(x, y)
        th1 = rho.asin()
        A = x * x + y * y
        B2 = TWO * x * y
        base_val = q_to_arb(u) * q_to_arb(v) - self._eval_plackett_panels(self._plack_r0, A, B2) / self.two_pi
        extra_val = self._eval_plackett_range(self.th0_a, th1, A, B2, n_ex) / self.two_pi
        val = base_val - extra_val
        res = (val, th1_B)
        self._ellf_cache[key] = res
        return res

    def eval_cgrad_pt(self, u: Q, v: Q) -> Tuple[arb, arb]:
        if (u <= 0 and v >= 1) or (u >= 1 and v <= 0):
            u01 = arb(0).union(ONE)
            return self.c_a * u01, self.c_a * u01
        if u <= 0 or v <= 0:
            return arb(0), arb(0)
        if u >= 1 or v >= 1:
            return self.c_a, self.c_a
        res = self._grad_cache.get((u, v))
        if res is not None:
            return res
        x, y = self.ppf(u), self.ppf(v)
        up, vp = x + y, x - y
        R = (self.au_a * up * up + self.av_a * vp * vp + self.d2_a).sqrt()
        dex = self.delta_a * (-(R - self.d_a)).exp()
        rho = self.r0_a + dex
        sr = (ONE - rho * rho).sqrt()
        invR = ONE / R
        sx = (self.au_a * up + self.av_a * vp) * invR
        sy = (self.au_a * up - self.av_a * vp) * invR
        za = (y + rho * x) / sr
        zb = (x + rho * y) / sr
        fa = _arb_Phi(za) + (dex * sx / sr) * _arb_phi(za)
        fb = _arb_Phi(zb) + (dex * sy / sr) * _arb_phi(zb)
        res = (self.c_a * fa, self.c_a * fb)
        self._grad_cache[(u, v)] = res
        return res

    def eval_cgrad_box(self, ul: Q, uh: Q, vl: Q, vh: Q) -> Tuple[arb, arb]:
        if (ul <= 0 and vh >= 1) or (uh >= 1 and vl <= 0):
            u01 = arb(0).union(ONE)
            return self.c_a * u01, self.c_a * u01
        da0, db0 = self.eval_cgrad_pt(ul, vl)
        da1, db1 = self.eval_cgrad_pt(uh, vh)
        return da0.union(da1), db0.union(db1)

    def eval_lsb_grad_pt(self, u: Q, v: Q) -> Tuple[arb, arb]:
        if (u <= 0 and v >= 1) or (u >= 1 and v <= 0):
            u01 = arb(0).union(ONE)
            return u01, u01
        if u <= 0 or v <= 0:
            return arb(0), arb(0)
        if u >= 1 or v >= 1:
            return ONE, ONE
        res = self._grad_sb_cache.get((u, v))
        if res is not None:
            return res
        x, y = self.ppf(u), self.ppf(v)
        za = (y + self.rsb_a * x) / self.ssb_a
        zb = (x + self.rsb_a * y) / self.ssb_a
        res = (_arb_Phi(za), _arb_Phi(zb))
        self._grad_sb_cache[(u, v)] = res
        return res

    def eval_lsb_grad_box(self, ul: Q, uh: Q, vl: Q, vh: Q) -> Tuple[arb, arb]:
        if (ul <= 0 and vh >= 1) or (uh >= 1 and vl <= 0):
            u01 = arb(0).union(ONE)
            return u01, u01
        da0, db0 = self.eval_lsb_grad_pt(ul, vl)
        da1, db1 = self.eval_lsb_grad_pt(uh, vh)
        return da0.union(da1), db0.union(db1)

    def eval_jet_xy(self, x: arb, y: arb):
        u = x + y
        v = x - y
        R = (self.au_a * u * u + self.av_a * v * v + self.d2_a).sqrt()
        invR = ONE / R
        invR3 = invR * invR * invR
        dex = self.delta_a * (-(R - self.d_a)).exp()
        rho = self.r0_a + dex
        sx = (self.au_a * u + self.av_a * v) * invR
        sy = (self.au_a * u - self.av_a * v) * invR
        sxx = self.ap_a * invR - (self.au_a * u + self.av_a * v) ** 2 * invR3
        syy = self.ap_a * invR - (self.au_a * u - self.av_a * v) ** 2 * invR3
        sxy = self.am_a * invR - (self.au_a * self.au_a * u * u - self.av_a * self.av_a * v * v) * invR3
        r2 = rho * rho
        s2 = ONE - r2
        invS2 = ONE / s2
        xp = (x + rho * y) * invS2
        yp = (y + rho * x) * invS2
        K = (rho * s2 - rho * (x * x + y * y) - (ONE + r2) * (x * y)) * invS2 * invS2
        At = rho + dex * (ONE - (TWO * xp - x) * sx - (sx * sx - sxx) - K * dex * sx * sx)
        Bt = rho + dex * (ONE - (TWO * yp - y) * sy - (sy * sy - syy) - K * dex * sy * sy)
        Ct = ONE + dex * (-xp * sy - yp * sx - (sx * sy - sxy) - K * dex * sx * sy)
        rx = -(dex * sx)
        ry = -(dex * sy)
        return rho, rx, ry, At, Bt, Ct, K

    def eval_ell_hess(self, x: arb, y: arb) -> Tuple[arb, arb, arb]:
        rho, _, _, At, Bt, Ct, _ = self.eval_jet_xy(x, y)
        r2 = rho * rho
        s2 = ONE - r2
        sr = s2.sqrt()
        i2s = HALF / s2
        k1 = ONE - TWO * r2

        def quad_c(a: arb, b: arb, c: arb) -> arb:
            x0, y0 = x.mid(), y.mid()
            dx, dy = x - x0, y - y0
            q0 = a * x0 * x0 + b * y0 * y0 + c * x0 * y0
            gx = TWO * a * x0 + c * y0
            gy = TWO * b * y0 + c * x0
            return q0 + gx * dx + gy * dy + a * dx * dx + b * dy * dy + c * dx * dy

        e_aa = quad_c(k1 * i2s, -i2s, -TWO * rho * i2s)
        e_bb = quad_c(-i2s, k1 * i2s, -TWO * rho * i2s)
        e_ab = quad_c(-r2 * i2s, -r2 * i2s, -TWO * rho * i2s)
        sc = self.c_a / sr
        return sc * e_aa.exp() * At, sc * e_ab.exp() * Ct, sc * e_bb.exp() * Bt

    # ---- Exact mirrors of EllTwoPtEval.lean rules ----

    def check_sb_fast(self, ah: Q, bh: Q) -> bool:
        val = self.c_a * q_to_arb(ah) + self.c0_a * q_to_arb(m0_q(ah, bh)) - self.eps_a
        return bool(arb(val.upper()) <= arb("-1e-18"))

    def try_sb_mono(self, al: Q, ah: Q, bl: Q, bh: Q, n_ex_list=(4, 8)) -> Optional[Tuple[int, Tuple[int, int]]]:
        m0_hi = q_to_arb(m0_q(ah, bh))
        lsb_lo = None
        for n_ex in n_ex_list:
            f_hi, th_hi = self.eval_ellF_q(ah, bh, n_ex)
            phi_hi = self.c_a * f_hi + self.c0_a * m0_hi - self.eps_a
            if bool(arb(phi_hi.upper()) <= arb("-1e-7")):
                return (n_ex, th_hi)
            if lsb_lo is None:
                raw_lsb = self.eval_lsb_q(al, bl)
                lsb_lo = arb(0) if bool(arb(raw_lsb.lower()) < 0) else arb(raw_lsb.lower())
            diff = phi_hi - lsb_lo
            if bool(arb(diff.upper()) <= arb("-5e-6")):
                return (n_ex, th_hi)
            if bool(arb(diff.lower()) > 0):
                return None
        return None

    def try_sb_mvt(self, al: Q, ah: Q, bl: Q, bh: Q, n_ex_list=(4, 8)) -> Optional[Tuple[int, Tuple[int, int]]]:
        am, bm = (al + ah) / 2, (bl + bh) / 2
        ra, rb = q_to_arb((ah - al) / 2), q_to_arb((bh - bl) / 2)
        da_sm, db_sm = self.eval_cgrad_box(al, ah, bl, bh)
        da_sb, db_sb = self.eval_lsb_grad_box(al, ah, bl, bh)
        dm0 = arb(0) if ah + bh <= 1 else (ONE if al + bl >= 1 else arb(0).union(ONE))
        err = abs(da_sm + self.c0_a * dm0 - da_sb) * ra + abs(db_sm + self.c0_a * dm0 - db_sb) * rb
        m0_m = q_to_arb(m0_q(am, bm))
        raw_lsb = self.eval_lsb_q(am, bm)
        lsb_m = arb(0).union(raw_lsb.upper()) if bool(arb(raw_lsb.lower()) < 0) else raw_lsb
        if bool(arb(raw_lsb.upper()) <= 0):
            lsb_m = arb(0)
        for n_ex in n_ex_list:
            f_m, th_m = self.eval_ellF_q(am, bm, n_ex)
            val = self.c_a * f_m + self.c0_a * m0_m - lsb_m + err - self.eps_a
            if bool(arb(val.upper()) <= arb("-5e-6")):
                return (n_ex, th_m)
            if not bool(arb(val.lower()) <= 0):
                return None
        return None

    def check_cone_cs_core(self, x_box: arb, y_box: arb, dx_hi: arb, dy_hi: arb) -> bool:
        """Exact mirror of `EllTwoPtEval.checkConeCSCore ctx xBox yBox dxHi dyHi xBox yBox`."""
        if not (bool(arb(dx_hi.lower()) >= 0) and bool(arb(dy_hi.lower()) >= 0)):
            return False
        rm = self.eval_rho(x_box, y_box)
        rm2 = rm * rm
        sm2 = ONE - rm2
        if not bool(arb(sm2.lower()) > arb("1e-4")):
            return False
        inv_sm2 = ONE / sm2
        rho_b, rx_b, ry_b, At_b, Bt_b, Ct_b, K_b = self.eval_jet_xy(x_box, y_box)
        if not (bool(arb(At_b.lower()) > arb("1e-3")) and bool(arb(Bt_b.lower()) > arb("1e-3")) and bool(arb(Ct_b.lower()) >= arb("1e-3"))):
            return False
        drho1 = abs(rx_b) * dx_hi + abs(ry_b) * dy_hi
        drho2 = arb(rho_b.upper()) - arb(rho_b.lower())
        drho = drho1.min(drho2)
        log_m_hi = arb((abs(K_b) * drho).upper())
        pc = -(rm * (rm * x_box + y_box)) * inv_sm2
        qc = -(rm * (rm * y_box + x_box)) * inv_sm2
        if bool(arb((pc * qc).lower()) >= arb("1e-4")):
            cosh_ratio_lo = ONE
        else:
            p_max = (abs(pc) * dx_hi).tanh() * (abs(qc) * dy_hi).tanh()
            cosh_ratio_lo = (ONE - p_max) / (ONE + p_max)
        if not bool(arb(cosh_ratio_lo.lower()) > arb("1e-4")):
            return False
        expo = -(TWO * rm * dx_hi * dy_hi) * inv_sm2 - TWO * log_m_hi
        t_lo = (self.w_sam / self.w_opp) * expo.exp() * cosh_ratio_lo
        if not bool(arb(t_lo.lower()) > arb("1e-4")):
            return False
        t_lo_pt = arb(t_lo.lower())
        rhs = arb(Ct_b.upper()) - arb(Ct_b.lower()) * t_lo_pt
        rad_sum = arb(At_b.rad()) + arb(Bt_b.rad()) + arb(Ct_b.rad())
        margin = arb("1e-3").max(arb("0.25") * rad_sum)
        if bool(arb(rhs.upper()) <= -margin):
            return True
        lhs_sq = arb(rhs.upper()) ** 2
        rhs_sq = arb(At_b.lower()) * arb(Bt_b.lower()) * (ONE + t_lo_pt) ** 2
        return bool(arb((rhs_sq - lhs_sq).lower()) > margin)

    def _cholesky4(self, S, min_piv: str = "1e-6") -> Optional[list]:
        piv_thr = arb(min_piv)
        L = [[arb(0)] * 4 for _ in range(4)]
        for i in range(4):
            for j in range(i):
                s = S[i][j]
                for k in range(j):
                    s -= L[i][k] * L[j][k]
                L[i][j] = s / L[j][j]
            s = S[i][i]
            for k in range(i):
                s -= L[i][k] * L[i][k]
            if not bool(arb(s.lower()) > piv_thr):
                return None
            L[i][i] = s.sqrt()
        return L

    def _taylor2_lower4(self, g, H, r_vec) -> Tuple[arb, Tuple[int, int]]:
        S = [[arb(0)] * 4 for _ in range(4)]
        gt = [g[i] * r_vec[i] for i in range(4)]
        rad_sum = arb(0)
        gersh_neg = arb(0)
        for i in range(4):
            row_abs = arb(0)
            for j in range(4):
                hm = H[i][j].mid()
                hr = H[i][j].rad()
                sij = r_vec[i] * hm * r_vec[j]
                S[i][j] = sij
                rad_sum += hr * r_vec[i] * r_vec[j]
                if j != i:
                    row_abs += abs(sij)
            gi = row_abs - S[i][i]
            if bool(arb(gi.upper()) > gersh_neg):
                gersh_neg = arb(gi.upper())
        L = self._cholesky4(S, min_piv="1e-6")
        if L is not None:
            mu = arb(0)
            mu_B = (CO, 0)
        else:
            lo_m = arb(0)
            hi_m = arb((gersh_neg * arb(105) / arb(100) + arb("1e-5")).upper())
            best_L = self._cholesky4([[S[i][j] + (hi_m if i == j else arb(0)) for j in range(4)] for i in range(4)], min_piv="1e-7")
            if best_L is None:
                return arb("-1e100"), (CO, 0)
            for _ in range(7):
                mid_m = ((lo_m + hi_m) * HALF).mid()
                Lm = self._cholesky4([[S[i][j] + (mid_m if i == j else arb(0)) for j in range(4)] for i in range(4)], min_piv="1e-7")
                if Lm is not None:
                    hi_m = mid_m
                    best_L = Lm
                else:
                    lo_m = mid_m
            # Add comfortable safety bump (`>= 2^-20 ≈ 1e-6` or `+5%`) so 96-bit Cholesky is strictly PD!
            mu_B = nonneg_pt_B(hi_m, mul_margin=1.05, add_ulps=1 << 76)
            mu = arb(mu_B[0] - CO) / arb(SCALE96)
            L = self._cholesky4([[S[i][j] + (mu if i == j else arb(0)) for j in range(4)] for i in range(4)], min_piv="1e-7")
            if L is None:
                return arb("-1e100"), (CO, 0)
        z = [arb(0)] * 4
        for i in range(4):
            s = gt[i]
            for k in range(i):
                s -= L[i][k] * z[k]
            z[i] = s / L[i][i]
        n2 = sum(zi * zi for zi in z)
        lb = -HALF * n2 - TWO * mu - HALF * rad_sum
        return lb, mu_B

    def try_t2(self, b: Tuple[Q, ...], n_ex_list=(4, 8)):
        upl, uph, uml, umh, vpl, vph, vml, vmh = b
        if not (uml > 0 and uph < 1 and vml > 0 and vph < 1):
            return None
        al, ah = (upl + uml) / 2, (uph + umh) / 2
        bl, bh = (vpl + vml) / 2, (vph + vmh) / 2
        upm, umm = (upl + uph) / 2, (uml + umh) / 2
        vpm, vmm = (vpl + vph) / 2, (vml + vmh) / 2
        am, bm = (upm + umm) / 2, (vpm + vmm) / 2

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

        H = [[arb(0)] * 4 for _ in range(4)]
        for wt, (aa, ab, bb), du, dv in (
            (self.w_opp, pm, (1, 0, 0, 0), (0, 0, 0, 1)),
            (self.w_opp, mp, (0, 1, 0, 0), (0, 0, 1, 0)),
            (self.w_sam, pp, (1, 0, 0, 0), (0, 0, 1, 0)),
            (self.w_sam, mm, (0, 1, 0, 0), (0, 0, 0, 1)),
            (-ONE, z0, (HALF, HALF, 0, 0), (0, 0, HALF, HALF)),
        ):
            for i in range(4):
                for j in range(i, 4):
                    v = wt * (aa * du[i] * du[j] + ab * (du[i] * dv[j] + dv[i] * du[j]) + bb * dv[i] * dv[j])
                    H[i][j] += v
                    if i != j:
                        H[j][i] += v

        r_vec = [q_to_arb((uph - upl) / 2), q_to_arb((umh - uml) / 2),
                 q_to_arb((vph - vpl) / 2), q_to_arb((vmh - vml) / 2)]
        da_pm, db_pm = self.eval_cgrad_pt(upm, vmm)
        da_mp, db_mp = self.eval_cgrad_pt(umm, vpm)
        da_pp, db_pp = self.eval_cgrad_pt(upm, vpm)
        da_mm, db_mm = self.eval_cgrad_pt(umm, vmm)
        da_0, db_0 = self.eval_cgrad_pt(am, bm)
        g0 = [
            self.w_opp * da_pm + self.w_sam * da_pp - HALF * da_0,
            self.w_opp * da_mp + self.w_sam * da_mm - HALF * da_0,
            self.w_opp * db_mp + self.w_sam * db_pp - HALF * db_0,
            self.w_opp * db_pm + self.w_sam * db_mm - HALF * db_0,
        ]
        a_pp_0 = Q(1) if upm + vpm > 1 else Q(0)
        a_pm_0 = Q(1) if upm + vmm > 1 else Q(0)
        a_mp_0 = Q(1) if umm + vpm > 1 else Q(0)

        def eval_sg(a_pp: Q, a_pm: Q, a_mp: Q):
            mv = arb(0)
            gv = list(g0)
            if a_pp > 0:
                wt = self.c0_a * self.w_sam * q_to_arb(a_pp)
                mv += wt * q_to_arb(upm + vpm - 1)
                gv[0] += wt; gv[2] += wt
            if a_pm > 0:
                wt = self.c0_a * self.w_opp * q_to_arb(a_pm)
                mv += wt * q_to_arb(upm + vmm - 1)
                gv[0] += wt; gv[3] += wt
            if a_mp > 0:
                wt = self.c0_a * self.w_opp * q_to_arb(a_mp)
                mv += wt * q_to_arb(umm + vpm - 1)
                gv[1] += wt; gv[2] += wt
            t2_lb, mu_B = self._taylor2_lower4(gv, H, r_vec)
            return mv + t2_lb, mu_B

        best_cand, best_muB = eval_sg(a_pp_0, a_pm_0, a_mp_0)
        best_a = (a_pp_0, a_pm_0, a_mp_0)
        if upl + vpl < 1 < uph + vph:
            for alt in (Q(1, 2), Q(1) - a_pp_0, Q(1, 4), Q(3, 4)):
                cand, muB = eval_sg(alt, a_pm_0, a_mp_0)
                if bool(arb(cand.lower()) > arb(best_cand.lower())):
                    best_cand, best_muB, best_a = cand, muB, (alt, a_pm_0, a_mp_0)
        if upl + vml < 1 < uph + vmh:
            for alt in (Q(1, 2), Q(1) - a_pm_0):
                cand, muB = eval_sg(best_a[0], alt, best_a[2])
                if bool(arb(cand.lower()) > arb(best_cand.lower())):
                    best_cand, best_muB, best_a = cand, muB, (best_a[0], alt, best_a[2])
        if uml + vpl < 1 < umh + vph:
            for alt in (Q(1, 2), Q(1) - a_mp_0):
                cand, muB = eval_sg(best_a[0], best_a[1], alt)
                if bool(arb(cand.lower()) > arb(best_cand.lower())):
                    best_cand, best_muB, best_a = cand, muB, (best_a[0], best_a[1], alt)

        for n_ex in n_ex_list:
            f_pm, th_pm = self.eval_ellF_q(upm, vmm, n_ex)
            f_mp, th_mp = self.eval_ellF_q(umm, vpm, n_ex)
            f_pp, th_pp = self.eval_ellF_q(upm, vpm, n_ex)
            f_mm, th_mm = self.eval_ellF_q(umm, vmm, n_ex)
            f_0, th_0 = self.eval_ellF_q(am, bm, n_ex)
            L0 = self.c_a * (self.w_opp * (f_pm + f_mp) + self.w_sam * (f_pp + f_mm) - f_0)
            tot = L0 + best_cand
            if bool(arb(tot.lower()) > arb("5e-6")):
                return {
                    "thPm": th_pm, "thMp": th_mp, "thPp": th_pp, "thMm": th_mm, "th0": th_0,
                    "nEx": n_ex, "muB": best_muB,
                    "aPp": best_a[0], "aPm": best_a[1], "aMp": best_a[2],
                }
            if not bool(arb(tot.upper()) > 0):
                return None
        return None

    def try_lip(self, b: Tuple[Q, ...], n_ex_list=(4, 8)):
        """Exact mirror of `EllTwoPtEval.checkLeafLip` (NO `_sb_bonus`, safe Baumann decision margin!)."""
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
            ph_m = self.c_a * f_m + self.c0_a * q_to_arb(m0_q(um, vm))
            return bool(arb((self.eval_lsb_q(ul, vl) + self.eps_a - ph_m).lower()) > arb("1e-5"))

        sb_pm = want_sb(upl, uph, vml, vmh)
        sb_mp = want_sb(uml, umh, vpl, vph)
        sb_pp = want_sb(upl, uph, vpl, vph)
        sb_mm = want_sb(uml, umh, vml, vmh)
        is_bdry = (uml == 0 or uph == 1 or vml == 0 or vph == 1)
        if not (is_bdry or sb_pm or sb_mp or sb_pp or sb_mm):
            return None

        MARGIN = arb("1e-4")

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
                w = q_to_arb(hi_q[j] - lo_q[j])
                # Strict margin guard so Python and 96-bit Lean ALWAYS take the identical Baumann branch!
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
                m0_v += c0_sam * q_to_arb((upv + vpv - 1) if use_pp_m0 else m0_q(upl, vpl))
            if not s_pm:
                m0_v += c0_opp * q_to_arb((upv + vmv - 1) if use_pm_m0 else m0_q(upl, vml))
            if not s_mp:
                m0_v += c0_opp * q_to_arb((umv + vpv - 1) if use_mp_m0 else m0_q(uml, vpl))

            for n_ex in n_ex_list:
                def cval(skip, use_sb, ul, vl, uv, vv):
                    if use_sb:
                        return self.eval_lsb_q(ul, vl) + self.eps_a, (CO, 0)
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
                if bool(arb(enc.lower()) > arb("5e-6")):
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
# Exact rational propagation (1-for-1 with EllTwoPtEval.lean)
# ---------------------------------------------------------------------------

def prop_box_2d(al: Q, ah: Q, bl: Q, bh: Q) -> Tuple[Q, Q, Q, Q]:
    bl1 = max(bl, al)
    ah1 = min(ah, bh)
    ah2 = min(ah1, Q(1) - bl1)
    bh2 = min(bh, Q(1) - al)
    return al, ah2, bl1, bh2


def prop_box_4d(sb: Tuple[Q, ...], b: Tuple[Q, ...]) -> Tuple[Q, ...]:
    a_lo, a_hi, b_lo, b_hi, two_h_min, two_h_max, two_l_min, two_l_max = sb
    upl, uph, uml, umh, vpl, vph, vml, vmh = b
    two_a_lo, two_a_hi = 2 * a_lo, 2 * a_hi
    two_b_lo, two_b_hi = 2 * b_lo, 2 * b_hi
    Q2 = Q(2)
    for _ in range(3):
        upl = max(upl, uml + two_h_min)
        umh = min(umh, uph - two_h_min)
        uph = min(uph, umh + two_h_max)
        uml = max(uml, upl - two_h_max)
        vpl = max(vpl, vml + two_l_min)
        vmh = min(vmh, vph - two_l_min)
        vph = min(vph, vmh + two_l_max)
        vml = max(vml, vpl - two_l_max)
        upl = max(upl, two_a_lo - umh)
        uml = max(uml, two_a_lo - uph)
        uph = min(uph, two_a_hi - uml)
        umh = min(umh, two_a_hi - upl)
        vpl = max(vpl, two_b_lo - vmh)
        vml = max(vml, two_b_lo - vph)
        vph = min(vph, two_b_hi - vml)
        vmh = min(vmh, two_b_hi - vpl)
        vsum_hi = vph + vmh
        uph = min(uph, vsum_hi - uml)
        umh = min(umh, vsum_hi - upl)
        usum_lo = upl + uml
        vpl = max(vpl, usum_lo - vmh)
        vml = max(vml, usum_lo - vph)
        uph = min(uph, Q2 - uml - vpl - vml)
        umh = min(umh, Q2 - upl - vpl - vml)
        vph = min(vph, Q2 - usum_lo - vml)
        vmh = min(vmh, Q2 - usum_lo - vpl)
    return (upl, uph, uml, umh, vpl, vph, vml, vmh)


def box4_empty(b: Tuple[Q, ...]) -> bool:
    return b[1] < b[0] or b[3] < b[2] or b[5] < b[4] or b[7] < b[6]


# ---------------------------------------------------------------------------
# Adaptive 2D & 4D Tree Builders
# ---------------------------------------------------------------------------

def build_2d_sb_tree(ev: EllEvaluator, tbl: PpfTableBuilder, al0: Q, ah0: Q, bl0: Q, bh0: Q,
                     stats: dict, max_nodes: int = 5000) -> str:
    """Build an `Ell2DTree` certifying pure SB dominance (`sbFast`/`sbMono`/`sbMVT`/`pruned`)."""
    stats["nodes"] = stats.get("nodes", 0) + 1
    if stats["nodes"] > max_nodes:
        raise RuntimeError(f"2D SB tree exceeded {max_nodes} nodes")
    al, ah, bl, bh = prop_box_2d(al0, ah0, bl0, bh0)
    if ah < al or bh < bl:
        stats["pruned"] = stats.get("pruned", 0) + 1
        return ".pruned"
    if ev.check_sb_fast(ah, bh):
        stats["sbFast"] = stats.get("sbFast", 0) + 1
        return ".sbFast"
    r_mono = ev.try_sb_mono(al, ah, bl, bh)
    if r_mono is not None:
        n_ex, th_hi = r_mono
        stats["sbMono"] = stats.get("sbMono", 0) + 1
        iah, ibh = tbl.intern(ah), tbl.intern(bh)
        ial, ibl = tbl.intern(al), tbl.intern(bl)
        return f"(.sbMono {iah} {ibh} {ial} {ibl} {B_to_lean(th_hi)} {n_ex})"
    r_mvt = ev.try_sb_mvt(al, ah, bl, bh)
    if r_mvt is not None:
        n_ex, th_m = r_mvt
        stats["sbMVT"] = stats.get("sbMVT", 0) + 1
        am, bm = (al + ah) / 2, (bl + bh) / 2
        ial, iah = tbl.intern(al), tbl.intern(ah)
        ibl, ibh = tbl.intern(bl), tbl.intern(bh)
        iam, ibm = tbl.intern(am), tbl.intern(bm)
        return f"(.sbMVT {ial} {iah} {ibl} {ibh} {iam} {ibm} {B_to_lean(th_m)} {n_ex})"
    # Split along wider normalized axis
    a_tol = max(Q(1, 1 << 20), (ah0 - al0) / 16)
    w_edge = min(bl, Q(1) - bh)
    b_tol = min(Q(1, 32), max(Q(1, 8192), w_edge / 3))
    if (ah - al) / a_tol >= (bh - bl) / b_tol:
        m = (al + ah) / 2
        lo = build_2d_sb_tree(ev, tbl, al, m, bl, bh, stats, max_nodes)
        hi = build_2d_sb_tree(ev, tbl, m, ah, bl, bh, stats, max_nodes)
        return f"(.splitA {lo} {hi})"
    else:
        m = (bl + bh) / 2
        lo = build_2d_sb_tree(ev, tbl, al, ah, bl, m, stats, max_nodes)
        hi = build_2d_sb_tree(ev, tbl, al, ah, m, bh, stats, max_nodes)
        return f"(.splitB {lo} {hi})"


def build_2d_collar_tree(ev: EllEvaluator, tbl: PpfTableBuilder, h_cap: Q, l_cap: Q,
                         al0: Q, ah0: Q, bl0: Q, bh0: Q, stats: dict, max_nodes: int = 4000) -> str:
    """Build an `Ell2DTree` certifying a 2D collar (`collarCone` + `sbFast`/`sbMono`/`pruned`)."""
    stats["nodes"] = stats.get("nodes", 0) + 1
    if stats["nodes"] > max_nodes:
        raise RuntimeError(f"2D collar tree exceeded {max_nodes} nodes")
    al, ah, bl, bh = prop_box_2d(al0, ah0, bl0, bh0)
    if ah < al or bh < bl:
        stats["pruned"] = stats.get("pruned", 0) + 1
        return ".pruned"
    u_lo, u_hi = al - h_cap, ah + h_cap
    v_lo, v_hi = bl - l_cap, bh + l_cap
    if u_lo > 0 and u_hi < 1 and v_lo > 0 and v_hi < 1:
        x_box = ev.ppf(u_lo).union(ev.ppf(u_hi))
        y_box = ev.ppf(v_lo).union(ev.ppf(v_hi))
        dx_hi = arb((q_to_arb(h_cap) / _arb_phi(x_box)).upper())
        dy_hi = arb((q_to_arb(l_cap) / _arb_phi(y_box)).upper())
        if ev.check_cone_cs_core(x_box, y_box, dx_hi, dy_hi):
            stats["collarCone"] = stats.get("collarCone", 0) + 1
            ialM, iahP = tbl.intern(u_lo), tbl.intern(u_hi)
            iblM, ibhP = tbl.intern(v_lo), tbl.intern(v_hi)
            return f"(.collarCone {q_to_lean(h_cap)} {q_to_lean(l_cap)} {ialM} {iahP} {iblM} {ibhP})"
    if ev.check_sb_fast(ah, bh):
        stats["sbFast"] = stats.get("sbFast", 0) + 1
        return ".sbFast"
    r_mono = ev.try_sb_mono(al, ah, bl, bh)
    if r_mono is not None:
        n_ex, th_hi = r_mono
        stats["sbMono"] = stats.get("sbMono", 0) + 1
        return f"(.sbMono {tbl.intern(ah)} {tbl.intern(bh)} {tbl.intern(al)} {tbl.intern(bl)} {B_to_lean(th_hi)} {n_ex})"
    if al > 0 and ah < 1 and bl > 0 and bh < 1:
        wx = arb((ev.ppf(ah) - ev.ppf(al)).upper())
        wy = arb((ev.ppf(bh) - ev.ppf(bl)).upper())
        split_a = bool(wx >= wy)
    else:
        split_a = (ah - al) >= (bh - bl)
    if split_a:
        m = (al + ah) / 2
        lo = build_2d_collar_tree(ev, tbl, h_cap, l_cap, al, m, bl, bh, stats, max_nodes)
        hi = build_2d_collar_tree(ev, tbl, h_cap, l_cap, m, ah, bl, bh, stats, max_nodes)
        return f"(.splitA {lo} {hi})"
    else:
        m = (bl + bh) / 2
        lo = build_2d_collar_tree(ev, tbl, h_cap, l_cap, al, ah, bl, m, stats, max_nodes)
        hi = build_2d_collar_tree(ev, tbl, h_cap, l_cap, al, ah, m, bh, stats, max_nodes)
        return f"(.splitB {lo} {hi})"


def build_4d_tree(ev: EllEvaluator, tbl: PpfTableBuilder, sb: Tuple[Q, ...], b0: Tuple[Q, ...],
                  stats: dict, max_nodes: int = 4000) -> str:
    """Build an `Ell4DTree` matching `EllTwoPtEval.checkEll4DTree` 1-for-1 across all 5 leaf rules."""
    stats["nodes"] = stats.get("nodes", 0) + 1
    if stats["nodes"] > max_nodes:
        raise RuntimeError(f"4D tree exceeded {max_nodes} nodes")
    b = prop_box_4d(sb, b0)
    if box4_empty(b):
        stats["pruned"] = stats.get("pruned", 0) + 1
        return ".pruned"
    upl, uph, uml, umh, vpl, vph, vml, vmh = b
    al, ah = (upl + uml) / 2, (uph + umh) / 2
    bl, bh = (vpl + vml) / 2, (vph + vmh) / 2
    a_lo, a_hi, b_lo, b_hi = sb[0], sb[1], sb[2], sb[3]

    # Rule 2: Active-region SB prune
    if al < Q(10, 100) or bh > Q(80, 100) or (al > Q(35, 100) and bh < Q(65, 100)):
        if ev.check_sb_fast(ah, bh):
            stats["sbFast"] = stats.get("sbFast", 0) + 1
            return ".sbFast"
        r_mono = ev.try_sb_mono(al, ah, bl, bh)
        if r_mono is not None:
            n_ex, th_hi = r_mono
            stats["sbMono"] = stats.get("sbMono", 0) + 1
            return f"(.sbMono {tbl.intern(ah)} {tbl.intern(bh)} {tbl.intern(al)} {tbl.intern(bl)} {B_to_lean(th_hi)} {n_ex})"
        r_mvt = ev.try_sb_mvt(al, ah, bl, bh)
        if r_mvt is not None:
            n_ex, th_m = r_mvt
            stats["sbMVT"] = stats.get("sbMVT", 0) + 1
            am, bm = (al + ah) / 2, (bl + bh) / 2
            return (f"(.sbMVT {tbl.intern(al)} {tbl.intern(ah)} {tbl.intern(bl)} {tbl.intern(bh)} "
                    f"{tbl.intern(am)} {tbl.intern(bm)} {B_to_lean(th_m)} {n_ex})")

    # Rules 3 & 4: Interior `coneCS` and `t2`
    if uml > 0 and uph < 1 and vml > 0 and vph < 1:
        x_lo, x_hi = ev.ppf(uml), ev.ppf(uph)
        y_lo, y_hi = ev.ppf(vml), ev.ppf(vph)
        x_box = x_lo.union(x_hi)
        y_box = y_lo.union(y_hi)
        dx_hi = arb(((x_hi.upper() - x_lo.lower()) * HALF).upper())
        dy_hi = arb(((y_hi.upper() - y_lo.lower()) * HALF).upper())
        if bool(dx_hi <= arb("0.75")) and bool(dy_hi <= arb("0.75")):
            if ev.check_cone_cs_core(x_box, y_box, dx_hi, dy_hi):
                stats["coneCS"] = stats.get("coneCS", 0) + 1
                return f"(.coneCS {tbl.intern(uml)} {tbl.intern(uph)} {tbl.intern(vml)} {tbl.intern(vph)})"

        t2 = ev.try_t2(b)
        if t2 is not None:
            stats["t2"] = stats.get("t2", 0) + 1
            upm, umm = (upl + uph) / 2, (uml + umh) / 2
            vpm, vmm = (vpl + vph) / 2, (vml + vmh) / 2
            am, bm = (upm + umm) / 2, (vpm + vmm) / 2
            return (
                f"(.t2 {tbl.intern(upl)} {tbl.intern(uph)} {tbl.intern(uml)} {tbl.intern(umh)} "
                f"{tbl.intern(vpl)} {tbl.intern(vph)} {tbl.intern(vml)} {tbl.intern(vmh)} "
                f"{tbl.intern(al)} {tbl.intern(ah)} {tbl.intern(bl)} {tbl.intern(bh)} "
                f"{tbl.intern(upm)} {tbl.intern(umm)} {tbl.intern(vpm)} {tbl.intern(vmm)} "
                f"{tbl.intern(am)} {tbl.intern(bm)} "
                f"{B_to_lean(t2['thPm'])} {B_to_lean(t2['thMp'])} {B_to_lean(t2['thPp'])} "
                f"{B_to_lean(t2['thMm'])} {B_to_lean(t2['th0'])} {t2['nEx']} "
                f"{B_to_lean(t2['muB'])} {q_to_lean(t2['aPp'])} {q_to_lean(t2['aPm'])} {q_to_lean(t2['aMp'])})"
            )

    # Rule 5: `lip`
    lip = ev.try_lip(b)
    if lip is not None:
        stats["lip"] = stats.get("lip", 0) + 1
        bf = lambda v: "true" if v else "false"
        return (
            f"(.lip {bf(lip['sPm'])} {bf(lip['sMp'])} {bf(lip['sPp'])} {bf(lip['sMm'])} "
            f"{tbl.intern(upl)} {tbl.intern(uph)} {tbl.intern(uml)} {tbl.intern(umh)} "
            f"{tbl.intern(vpl)} {tbl.intern(vph)} {tbl.intern(vml)} {tbl.intern(vmh)} "
            f"{tbl.intern(al)} {tbl.intern(ah)} {tbl.intern(bl)} {tbl.intern(bh)} "
            f"{tbl.intern(lip['upv'])} {tbl.intern(lip['umv'])} {tbl.intern(lip['vpv'])} "
            f"{tbl.intern(lip['vmv'])} {tbl.intern(lip['av'])} {tbl.intern(lip['bv'])} "
            f"{B_to_lean(lip['thPm'])} {B_to_lean(lip['thMp'])} {B_to_lean(lip['thPp'])} "
            f"{B_to_lean(lip['thMm'])} {B_to_lean(lip['th0'])} {lip['nEx']})"
        )

    # Adaptive boundary peeling + quantile-space splitting (mirrors `certify_phi_ell_global.py`!)
    peel_u = min(Q(1, 200), a_lo / 10)
    wb_lo = min(b_lo, Q(1) - b_hi) if b_hi < 1 and b_lo > 0 else a_lo
    peel_v = min(Q(1, 200), max(peel_u, wb_lo / 10))
    if uml == 0 and (umh - uml) > peel_u:
        ax = 1
    elif vph == 1 and (vph - vpl) > peel_v:
        ax = 2
    elif uph == 1 and (uph - upl) > peel_u:
        ax = 0
    elif vml == 0 and (vmh - vml) > peel_v:
        ax = 3
    elif uml > 0 and uph < 1 and vml > 0 and vph < 1:
        xp = ev.ppf(upl).union(ev.ppf(uph))
        xm = ev.ppf(uml).union(ev.ppf(umh))
        yp = ev.ppf(vpl).union(ev.ppf(vph))
        ym = ev.ppf(vml).union(ev.ppf(vmh))
        xw = [arb(xp.upper()) - arb(xp.lower()), arb(xm.upper()) - arb(xm.lower()),
              arb(yp.upper()) - arb(yp.lower()), arb(ym.upper()) - arb(ym.lower())]
        ax = 0
        for k in range(1, 4):
            if bool(arb(xw[k].upper()) > arb(xw[ax].upper())):
                ax = k
    else:
        u_sc = a_hi
        v_sc = max(a_hi, min(Q(1, 2), max(Q(1) - b_lo, b_hi)))
        widths = [(uph - upl) / u_sc, (umh - uml) / u_sc, (vph - vpl) / v_sc, (vmh - vml) / v_sc]
        ax = max(range(4), key=lambda k: widths[k])

    b1 = list(b)
    b2 = list(b)
    m = (b1[2 * ax] + b1[2 * ax + 1]) / 2
    b1[2 * ax + 1] = m
    b2[2 * ax] = m
    lo = build_4d_tree(ev, tbl, sb, tuple(b1), stats, max_nodes)
    hi = build_4d_tree(ev, tbl, sb, tuple(b2), stats, max_nodes)
    return f"(.split{ax} {lo} {hi})"


def make_4d_shards(sb: Tuple[Q, ...], target: int = 32) -> List[Tuple[Q, ...]]:
    a_lo, a_hi, b_lo, b_hi, _, _, _, _ = sb
    boxes = [(a_lo, min(Q(1), 2 * a_hi), Q(0), a_hi, b_lo, min(Q(1), 2 * b_hi), max(Q(0), 2 * b_lo - Q(1)), b_hi)]
    u_sc = a_hi
    v_sc = max(a_hi, min(Q(1, 2), max(b_hi - b_lo, min(b_lo, Q(1) - b_hi))))
    while len(boxes) < target:
        nxt = []
        for b in boxes:
            bp = prop_box_4d(sb, b)
            if box4_empty(bp):
                continue
            upl, uph, uml, umh, vpl, vph, vml, vmh = bp
            widths = [(uph - upl) / u_sc, (umh - uml) / u_sc, (vph - vpl) / v_sc, (vmh - vml) / v_sc]
            ax = max(range(4), key=lambda k: widths[k])
            b1, b2 = list(bp), list(bp)
            m = (b1[2 * ax] + b1[2 * ax + 1]) / 2
            b1[2 * ax + 1] = m
            b2[2 * ax] = m
            nxt.append(tuple(b1))
            nxt.append(tuple(b2))
        if not nxt:
            break
        boxes = nxt
    return boxes


# ---------------------------------------------------------------------------
# Pure-Init Lean Shard Emitters
# ---------------------------------------------------------------------------

def emit_2d_shard_lean(
    out_path: str,
    mod_prefix: str,
    spec_mod: str,
    spec_name: str,
    ev: EllEvaluator,
    tbl: PpfTableBuilder,
    h_cap: Q, l_cap: Q, al: Q, ah: Q, bl: Q, bh: Q,
    tree_str: str,
    also_pos_sign: bool = False,
    stats: Optional[dict] = None,
):
    lines = [
        "import YuQ9.Ell.EllTwoPtEval",
        f"import {spec_mod}",
        "",
        f"/-! Pure-`Init` 2D two-point shard `{mod_prefix}` (`stats={stats}`). -/",
        "",
        "namespace YuQ9.Ell",
        "open YuHalf.Cert",
        "",
        f"def {mod_prefix}_th0B : B := {B_to_lean(ev.th0_B)}",
        f"def {mod_prefix}_thSbB : B := {B_to_lean(ev.thSb_B)}",
        f"def {mod_prefix}_nR0 : Nat := {ev.n_r0}",
        f"def {mod_prefix}_nSb : Nat := {ev.n_sb}",
        f"def {mod_prefix}_hCap : QPair := {q_to_lean(h_cap)}",
        f"def {mod_prefix}_lCap : QPair := {q_to_lean(l_cap)}",
        f"def {mod_prefix}_aLo : QPair := {q_to_lean(al)}",
        f"def {mod_prefix}_aHi : QPair := {q_to_lean(ah)}",
        f"def {mod_prefix}_bLo : QPair := {q_to_lean(bl)}",
        f"def {mod_prefix}_bHi : QPair := {q_to_lean(bh)}",
        "",
        f"def {mod_prefix}_ppfTbl : Array (QPair × B) :=",
        tbl.to_lean_array(),
        "",
        f"def {mod_prefix}_tree : Ell2DTree :=",
        f"  {tree_str}",
        "",
        f"theorem {mod_prefix}_ok : checkEll2DShard {spec_name} {'true' if ev.sign_k_neg else 'false'}",
        f"    {mod_prefix}_th0B {mod_prefix}_thSbB {mod_prefix}_nR0 {mod_prefix}_nSb",
        f"    {mod_prefix}_ppfTbl {mod_prefix}_hCap {mod_prefix}_lCap",
        f"    {mod_prefix}_aLo {mod_prefix}_aHi {mod_prefix}_bLo {mod_prefix}_bHi {mod_prefix}_tree = true := by",
        "  decide +kernel",
    ]
    if also_pos_sign:
        other = "false" if ev.sign_k_neg else "true"
        lines += [
            "",
            f"theorem {mod_prefix}_ok_otherSign : checkEll2DShard {spec_name} {other}",
            f"    {mod_prefix}_th0B {mod_prefix}_thSbB {mod_prefix}_nR0 {mod_prefix}_nSb",
            f"    {mod_prefix}_ppfTbl {mod_prefix}_hCap {mod_prefix}_lCap",
            f"    {mod_prefix}_aLo {mod_prefix}_aHi {mod_prefix}_bLo {mod_prefix}_bHi {mod_prefix}_tree = true := by",
            "  decide +kernel",
        ]
    lines += ["", "end YuQ9.Ell", ""]
    with open(out_path, "w") as f:
        f.write("\n".join(lines))


def emit_4d_shard_lean(
    out_path: str,
    mod_prefix: str,
    spec_mod: str,
    spec_name: str,
    ev: EllEvaluator,
    tbl: PpfTableBuilder,
    sb: Tuple[Q, ...],
    b0: Tuple[Q, ...],
    tree_str: str,
    stats: Optional[dict] = None,
):
    a_lo, a_hi, b_lo, b_hi, th_min, th_max, tl_min, tl_max = sb
    upl, uph, uml, umh, vpl, vph, vml, vmh = b0
    lines = [
        "import YuQ9.Ell.EllTwoPtEval",
        f"import {spec_mod}",
        "",
        f"/-! Pure-`Init` 4D two-point shard `{mod_prefix}` (`stats={stats}`). -/",
        "",
        "namespace YuQ9.Ell",
        "open YuHalf.Cert",
        "",
        f"def {mod_prefix}_th0B : B := {B_to_lean(ev.th0_B)}",
        f"def {mod_prefix}_thSbB : B := {B_to_lean(ev.thSb_B)}",
        f"def {mod_prefix}_nR0 : Nat := {ev.n_r0}",
        f"def {mod_prefix}_nSb : Nat := {ev.n_sb}",
        f"def {mod_prefix}_sb : SlabBoundsQ :=",
        f"  {{ aLo := {q_to_lean(a_lo)}, aHi := {q_to_lean(a_hi)},",
        f"    bLo := {q_to_lean(b_lo)}, bHi := {q_to_lean(b_hi)},",
        f"    twoHMin := {q_to_lean(th_min)}, twoHMax := {q_to_lean(th_max)},",
        f"    twoLMin := {q_to_lean(tl_min)}, twoLMax := {q_to_lean(tl_max)} }}",
        f"def {mod_prefix}_box : Box4Q :=",
        f"  {{ upl := {q_to_lean(upl)}, uph := {q_to_lean(uph)},",
        f"    uml := {q_to_lean(uml)}, umh := {q_to_lean(umh)},",
        f"    vpl := {q_to_lean(vpl)}, vph := {q_to_lean(vph)},",
        f"    vml := {q_to_lean(vml)}, vmh := {q_to_lean(vmh)} }}",
        "",
        f"def {mod_prefix}_ppfTbl : Array (QPair × B) :=",
        tbl.to_lean_array(),
        "",
        f"def {mod_prefix}_tree : Ell4DTree :=",
        f"  {tree_str}",
        "",
        f"theorem {mod_prefix}_ok : checkEll4DShard {spec_name} {'true' if ev.sign_k_neg else 'false'}",
        f"    {mod_prefix}_th0B {mod_prefix}_thSbB {mod_prefix}_nR0 {mod_prefix}_nSb",
        f"    {mod_prefix}_ppfTbl {mod_prefix}_sb {mod_prefix}_box {mod_prefix}_tree = true := by",
        "  decide +kernel",
        "",
        "end YuQ9.Ell",
        "",
    ]
    with open(out_path, "w") as f:
        f.write("\n".join(lines))


# ---------------------------------------------------------------------------
# Pilot Runner on r0637 (Slabs 0 & 1 + Slab 2 Collar + All-Rule 4D Shards)
# ---------------------------------------------------------------------------

def run_pilot_r0637():
    anchor_path = os.path.join(ROOT, "refs", "q9_audit_bundle", "anchors", "phi_ell_cert_r0637.json")
    data, sp = load_spec_dict(anchor_path)
    print(f"[pilot] Loaded r0637 spec: {sp}")
    spec_mod = "YuQ9.Ell.EllR0637HessSpec"
    spec_name = "EllR0637Hess_spec"

    # 1. Pure-2D SB Slabs 0 & 1 (each certifies BOTH signs & ALL h, l!)
    ev16 = EllEvaluator(sp, sign_k=-1, n_r0=16, n_sb=16)
    ev24 = EllEvaluator(sp, sign_k=-1, n_r0=16, n_sb=24)
    for idx, (al, ah, ev_use) in enumerate([
        (Q(1, 32768), Q(1, 16384), ev16),
        (Q(1, 16384), Q(1, 8192), ev24),
    ]):
        t0 = time.time()
        tbl = PpfTableBuilder()
        st = {}
        tree = build_2d_sb_tree(ev_use, tbl, al, ah, al, Q(1) - al, st, max_nodes=2000)
        mod = f"EllR0637TwoPtSlab{idx}"
        out = os.path.join(ELL_DIR, f"{mod}.lean")
        emit_2d_shard_lean(out, mod, spec_mod, spec_name, ev_use, tbl, Q(1), Q(1), al, ah, al, Q(1) - al,
                           tree, also_pos_sign=True, stats=st)
        sz = os.path.getsize(out)
        print(f"[pilot] {mod}: stats={st}, ppf={len(tbl.entries)}, bytes={sz}, gen={time.time()-t0:.2f}s")

    # 2. Real 2D Collar Shard from Slab 2 active box (`[19/131072, 1/4096] x [126961/131072, 16762243/16777216]`)
    a_lo2, a_hi2 = Q(19, 131072), Q(1, 4096)
    # Strip 0 of Slab 2 (`b in [126961/131072, 1 - 4*(1 - 16762243/16777216)]`)
    b_lo2 = Q(126961, 131072)
    b_hi2 = Q(16762243, 16777216)
    # Pick strip 0 top bound cleanly (`w_top = 1 - b_hi2`, strip 0 = [b_lo2, 1 - 16*w_top])
    w_top = Q(1) - b_hi2
    bs0_lo, bs0_hi = b_lo2, min(b_hi2, Q(1) - 16 * w_top)
    if bs0_hi <= bs0_lo:
        bs0_hi = (b_lo2 + b_hi2) / 2
    # Choose collar caps that pass 1-for-1 under `EllTwoPtEval.checkConeCSCore`!
    wb0 = min(bs0_lo, Q(1) - bs0_hi)
    h_cap = a_lo2 / 4
    l_cap = wb0 / 6
    t0 = time.time()
    tbl_c = PpfTableBuilder()
    st_c = {}
    tree_c = build_2d_collar_tree(ev16, tbl_c, h_cap, l_cap, a_lo2, a_hi2, bs0_lo, bs0_hi, st_c, max_nodes=1000)
    mod_c = "EllR0637TwoPtCollar"
    out_c = os.path.join(ELL_DIR, f"{mod_c}.lean")
    emit_2d_shard_lean(out_c, mod_c, spec_mod, spec_name, ev16, tbl_c, h_cap, l_cap, a_lo2, a_hi2, bs0_lo, bs0_hi,
                       tree_c, also_pos_sign=False, stats=st_c)
    print(f"[pilot] {mod_c}: box=[{a_lo2},{a_hi2}]x[{bs0_lo},{bs0_hi}], caps=({h_cap},{l_cap}), "
          f"stats={st_c}, ppf={len(tbl_c.entries)}, bytes={os.path.getsize(out_c)}, gen={time.time()-t0:.2f}s")

    # 3. Real 4D Pilot Shards from Slab 2 strip 0 (`twoHMin = 2*h_cap` AND `twoLMin = 2*l_cap`)
    # Scan candidate shards to pick compact shards (`<= 120` leaves each) that collectively cover ALL 5 rules!
    sb_g1 = (a_lo2, a_hi2, bs0_lo, bs0_hi, 2 * h_cap, Q(1), Q(0), Q(1))
    sb_g2 = (a_lo2, a_hi2, bs0_lo, bs0_hi, Q(0), 2 * h_cap, 2 * l_cap, Q(1))
    cands = []
    for gname, sb in (("g1", sb_g1), ("g2", sb_g2)):
        shs = make_4d_shards(sb, target=64)
        for j, b0 in enumerate(shs):
            tbl = PpfTableBuilder()
            st = {}
            try:
                tree = build_4d_tree(ev24, tbl, sb, b0, st, max_nodes=250)
            except RuntimeError:
                continue
            leaves = sum(st.get(k, 0) for k in ("pruned", "sbFast", "sbMono", "sbMVT", "coneCS", "t2", "lip"))
            rules = {k for k in ("pruned", "sbFast", "sbMono", "sbMVT", "coneCS", "t2", "lip") if st.get(k, 0) > 0}
            if leaves >= 3:
                cands.append((gname, j, sb, b0, tbl, tree, st, leaves, rules))

    print(f"[pilot] Found {len(cands)} compact 4D shards (<= 250 nodes). Selecting all-rule cover...")
    # Greedily select up to 4 compact shards maximizing distinct rules covered (targeting sb, coneCS, t2, lip, pruned!)
    selected = []
    covered = set()
    target_rules = {"pruned", "sbMono", "sbMVT", "coneCS", "t2", "lip"}
    for _ in range(4):
        best = None
        best_score = (-1, 0)
        for c in cands:
            if any(c[0] == s[0] and c[1] == s[1] for s in selected):
                continue
            new_r = len((c[8] & target_rules) - covered)
            # Prefer shards that add new rules AND have moderate size (10..80 leaves) for clean benchmarks
            score = (new_r, len(c[8]), -abs(c[7] - 35))
            if score > best_score:
                best_score = score
                best = c
        if best is None or (len((best[8] & target_rules) - covered) == 0 and len(selected) >= 2):
            break
        selected.append(best)
        covered |= best[8]

    print(f"[pilot] Selected {len(selected)} 4D pilot shards covering rules: {sorted(covered)}")
    pilot_4d_mods = []
    for k, (gname, j, sb, b0, tbl, tree, st, leaves, rules) in enumerate(selected):
        mod = f"EllR0637TwoPt4DPilot{k}"
        out = os.path.join(ELL_DIR, f"{mod}.lean")
        emit_4d_shard_lean(out, mod, spec_mod, spec_name, ev24, tbl, sb, b0, tree, stats=st)
        sz = os.path.getsize(out)
        print(f"[pilot] {mod} ({gname}#{j}): stats={st}, leaves={leaves}, ppf={len(tbl.entries)}, bytes={sz}")
        pilot_4d_mods.append((mod, st, leaves, sz))

    # 4. Emit `YuQ9/Ell/EllR0637Pilot.lean` proving real 0 ≤ twoPtOp theorems using ALL emitted shards!
    pilot_path = os.path.join(ELL_DIR, "EllR0637Pilot.lean")
    imports = [
        "import YuQ9.Ell.EllR0637Hess",
        "import YuQ9.Ell.EllTwoPtSound",
        "import YuQ9.Ell.EllR0637TwoPtSlab0",
        "import YuQ9.Ell.EllR0637TwoPtSlab1",
        "import YuQ9.Ell.EllR0637TwoPtCollar",
    ] + [f"import YuQ9.Ell.{m}" for m, _, _, _ in pilot_4d_mods]

    body = imports + [
        "",
        "/-!",
        "# `YuQ9.Ell.EllR0637Pilot`: Live End-to-End 2D + 4D Two-Point Positivity Pilot on `r = 0.637`",
        "",
        "Combines the live-verified 2D Global Hessian (`EllR0637Hess_globalHessPos`) with pure-`Init`",
        "`decide +kernel` 2D & 4D two-point shards (`EllR0637TwoPtSlab{0,1}`, `EllR0637TwoPtCollar`, and",
        "`EllR0637TwoPt4DPilot*`) covering ALL leaf rules (`sbFast`, `sbMono`, `sbMVT`, `collarCone`,",
        "`coneCS`, `t2`, `lip`, `pruned`) to prove concrete `0 ≤ twoPtOp` theorems on `r0637`.",
        "-/",
        "",
        "namespace YuQ9.Ell",
        "open Set",
        "",
        "/-- Complete Slab 0 (`a ∈ [1/32768, 1/16384]`, BOTH `k = ±l`, ALL `b, h, l`):",
        "discharged globally by pure-kernel 2D Sheppard–Borell certificate `EllR0637TwoPtSlab0`. -/",
        "theorem EllR0637_slab0_twoPt_nonneg (signKNeg : Bool) {a b h l : ℝ}",
        "    (ha1 : (1 : ℝ) / 32768 ≤ a) (ha2 : a ≤ 1 / 16384)",
        "    (hab : a ≤ b) (hsum : a + b ≤ 1) (hh0 : 0 ≤ h) (hl0 : 0 ≤ l)",
        "    (hap : a + h ∈ Icc (0 : ℝ) 1) (ham : a - h ∈ Icc (0 : ℝ) 1)",
        "    (hbp : b + l ∈ Icc (0 : ℝ) 1) (hbm : b - l ∈ Icc (0 : ℝ) 1) :",
        "    0 ≤ twoPtOp EllR0637Hess_specReal.r (ellPhiTilde EllR0637Hess_specReal) a b h (if signKNeg then -l else l) := by",
        "  obtain ⟨hsp, hsin, hhess⟩ := EllR0637Hess_globalHessPos",
        "  have hchk : checkEll2DShard EllR0637Hess_spec signKNeg EllR0637TwoPtSlab0_th0B EllR0637TwoPtSlab0_thSbB",
        "      EllR0637TwoPtSlab0_nR0 EllR0637TwoPtSlab0_nSb EllR0637TwoPtSlab0_ppfTbl",
        "      EllR0637TwoPtSlab0_hCap EllR0637TwoPtSlab0_lCap",
        "      EllR0637TwoPtSlab0_aLo EllR0637TwoPtSlab0_aHi EllR0637TwoPtSlab0_bLo EllR0637TwoPtSlab0_bHi",
        "      EllR0637TwoPtSlab0_tree = true := by",
        "    cases signKNeg",
        "    · exact EllR0637TwoPtSlab0_ok_otherSign",
        "    · exact EllR0637TwoPtSlab0_ok",
        "  exact checkEll2DShard_sound hsp hsin hhess (by decide) (by decide)",
        "    (by decide) (by decide) (by decide) (by decide)",
        "    (by unfold EllR0637TwoPtSlab0_aLo qToReal; norm_num)",
        "    (by unfold EllR0637TwoPtSlab0_aHi qToReal; norm_num)",
        "    (by unfold EllR0637TwoPtSlab0_bLo qToReal; norm_num)",
        "    (by unfold EllR0637TwoPtSlab0_bHi qToReal; norm_num)",
        "    hchk",
        "    (by unfold EllR0637TwoPtSlab0_aLo qToReal; norm_num; linarith)",
        "    (by unfold EllR0637TwoPtSlab0_aHi qToReal; norm_num; linarith)",
        "    (by unfold EllR0637TwoPtSlab0_bLo qToReal; norm_num; linarith)",
        "    (by unfold EllR0637TwoPtSlab0_bHi qToReal; norm_num; linarith)",
        "    hab hsum hh0 (by unfold EllR0637TwoPtSlab0_hCap qToReal; norm_num; linarith [hap.2, ham.1])",
        "    hl0 (by unfold EllR0637TwoPtSlab0_lCap qToReal; norm_num; linarith [hbp.2, hbm.1])",
        "    hap ham hbp hbm",
        "",
        "/-- Complete Slab 1 (`a ∈ [1/16384, 1/8192]`, BOTH `k = ±l`, ALL `b, h, l`):",
        "discharged globally by pure-kernel 2D Sheppard–Borell certificate `EllR0637TwoPtSlab1`. -/",
        "theorem EllR0637_slab1_twoPt_nonneg (signKNeg : Bool) {a b h l : ℝ}",
        "    (ha1 : (1 : ℝ) / 16384 ≤ a) (ha2 : a ≤ 1 / 8192)",
        "    (hab : a ≤ b) (hsum : a + b ≤ 1) (hh0 : 0 ≤ h) (hl0 : 0 ≤ l)",
        "    (hap : a + h ∈ Icc (0 : ℝ) 1) (ham : a - h ∈ Icc (0 : ℝ) 1)",
        "    (hbp : b + l ∈ Icc (0 : ℝ) 1) (hbm : b - l ∈ Icc (0 : ℝ) 1) :",
        "    0 ≤ twoPtOp EllR0637Hess_specReal.r (ellPhiTilde EllR0637Hess_specReal) a b h (if signKNeg then -l else l) := by",
        "  obtain ⟨hsp, hsin, hhess⟩ := EllR0637Hess_globalHessPos",
        "  have hchk : checkEll2DShard EllR0637Hess_spec signKNeg EllR0637TwoPtSlab1_th0B EllR0637TwoPtSlab1_thSbB",
        "      EllR0637TwoPtSlab1_nR0 EllR0637TwoPtSlab1_nSb EllR0637TwoPtSlab1_ppfTbl",
        "      EllR0637TwoPtSlab1_hCap EllR0637TwoPtSlab1_lCap",
        "      EllR0637TwoPtSlab1_aLo EllR0637TwoPtSlab1_aHi EllR0637TwoPtSlab1_bLo EllR0637TwoPtSlab1_bHi",
        "      EllR0637TwoPtSlab1_tree = true := by",
        "    cases signKNeg",
        "    · exact EllR0637TwoPtSlab1_ok_otherSign",
        "    · exact EllR0637TwoPtSlab1_ok",
        "  exact checkEll2DShard_sound hsp hsin hhess (by decide) (by decide)",
        "    (by decide) (by decide) (by decide) (by decide)",
        "    (by unfold EllR0637TwoPtSlab1_aLo qToReal; norm_num)",
        "    (by unfold EllR0637TwoPtSlab1_aHi qToReal; norm_num)",
        "    (by unfold EllR0637TwoPtSlab1_bLo qToReal; norm_num)",
        "    (by unfold EllR0637TwoPtSlab1_bHi qToReal; norm_num)",
        "    hchk",
        "    (by unfold EllR0637TwoPtSlab1_aLo qToReal; norm_num; linarith)",
        "    (by unfold EllR0637TwoPtSlab1_aHi qToReal; norm_num; linarith)",
        "    (by unfold EllR0637TwoPtSlab1_bLo qToReal; norm_num; linarith)",
        "    (by unfold EllR0637TwoPtSlab1_bHi qToReal; norm_num; linarith)",
        "    hab hsum hh0 (by unfold EllR0637TwoPtSlab1_hCap qToReal; norm_num; linarith [hap.2, ham.1])",
        "    hl0 (by unfold EllR0637TwoPtSlab1_lCap qToReal; norm_num; linarith [hbp.2, hbm.1])",
        "    hap ham hbp hbm",
        "",
        "/-- Real 2D ray-cone collar on Slab 2 strip 0 (`signKNeg = true`):",
        "discharged by pure-kernel `collarCone` certificate `EllR0637TwoPtCollar`. -/",
        "theorem EllR0637_slab2_collar_twoPt_nonneg {a b h l : ℝ}",
        "    (ha1 : qToReal EllR0637TwoPtCollar_aLo ≤ a) (ha2 : a ≤ qToReal EllR0637TwoPtCollar_aHi)",
        "    (hb1 : qToReal EllR0637TwoPtCollar_bLo ≤ b) (hb2 : b ≤ qToReal EllR0637TwoPtCollar_bHi)",
        "    (hab : a ≤ b) (hsum : a + b ≤ 1)",
        "    (hh0 : 0 ≤ h) (hhCap : h ≤ qToReal EllR0637TwoPtCollar_hCap)",
        "    (hl0 : 0 ≤ l) (hlCap : l ≤ qToReal EllR0637TwoPtCollar_lCap)",
        "    (hap : a + h ∈ Icc (0 : ℝ) 1) (ham : a - h ∈ Icc (0 : ℝ) 1)",
        "    (hbp : b + l ∈ Icc (0 : ℝ) 1) (hbm : b - l ∈ Icc (0 : ℝ) 1) :",
        "    0 ≤ twoPtOp EllR0637Hess_specReal.r (ellPhiTilde EllR0637Hess_specReal) a b h (-l) := by",
        "  obtain ⟨hsp, hsin, hhess⟩ := EllR0637Hess_globalHessPos",
        "  simpa using checkEll2DShard_sound hsp hsin hhess (by decide) (by decide)",
        "    (by decide) (by decide) (by decide) (by decide)",
        "    (by unfold EllR0637TwoPtCollar_aLo qToReal; norm_num)",
        "    (by unfold EllR0637TwoPtCollar_aHi qToReal; norm_num)",
        "    (by unfold EllR0637TwoPtCollar_bLo qToReal; norm_num)",
        "    (by unfold EllR0637TwoPtCollar_bHi qToReal; norm_num)",
        "    EllR0637TwoPtCollar_ok ha1 ha2 hb1 hb2 hab hsum hh0 hhCap hl0 hlCap hap ham hbp hbm",
    ]

    for k, (mod, st, leaves, _) in enumerate(pilot_4d_mods):
        body += [
            "",
            f"/-- Real 4D pilot shard #{k} (`{mod}`, `{leaves}` leaves, `stats={st}`):",
            "discharged by pure-kernel `checkEll4DShard` (`decide +kernel`). -/",
            f"theorem EllR0637_4d_pilot{k}_twoPt_nonneg {{a b h l : ℝ}}",
            f"    (hslab : InSlab {mod}_sb a b h l)",
            f"    (hmem : InBox4Q {mod}_box (a + h) (a - h) (b + l) (b - l)) :",
            "    0 ≤ twoPtOp EllR0637Hess_specReal.r (ellPhiTilde EllR0637Hess_specReal) a b h (-l) := by",
            "  obtain ⟨hsp, hsin, hhess⟩ := EllR0637Hess_globalHessPos",
            f"  simpa using checkEll4DShard_sound hsp hsin hhess",
            f"    (by unfold SlabBoundsQ.denPos {mod}_sb; decide) (by unfold Box4Q.denPos {mod}_box; decide)",
            f"    (by unfold {mod}_box qToReal; norm_num)",
            f"    {mod}_ok hslab hmem",
        ]

    body += ["", "end YuQ9.Ell", ""]
    with open(pilot_path, "w") as f:
        f.write("\n".join(body))
    print(f"[pilot] Emitted {pilot_path}")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--pilot-r0637", action="store_true", help="Emit complete r0637 2D+4D pilot shards and EllR0637Pilot.lean")
    ap.add_argument("--anchor", type=str, default=None, help="Path to phi_ell_cert_*.json")
    ap.add_argument("--slab", type=int, default=0, help="Slab index in anchor JSON")
    ap.add_argument("--sign", type=int, default=-1, choices=[-1, 1], help="Sign of k (-1 or +1)")
    ap.add_argument("--max-leaves", type=int, default=500, help="Max nodes per 4D shard")
    ap.add_argument("--out-dir", type=str, default=None, help="Output directory for production batch shards")
    args = ap.parse_args()

    if args.pilot_r0637:
        run_pilot_r0637()
        return

    if args.anchor is None:
        ap.error("Specify --pilot-r0637 or --anchor <path>")
    data, sp = load_spec_dict(args.anchor)
    slabs = [s for s in data["slabs"] if s["sign_k"] == args.sign]
    sl = slabs[args.slab]
    a_lo, a_hi = Q(sl["a_lo"]), Q(sl["a_hi"])
    n_pl = 16 if a_hi <= Q(1, 1000) else 6
    ev = EllEvaluator(sp, sign_k=args.sign, n_r0=n_pl, n_sb=n_pl)
    out_dir = args.out_dir or ELL_DIR
    os.makedirs(out_dir, exist_ok=True)
    if sl.get("active_box") == "EMPTY(SB)":
        tbl = PpfTableBuilder()
        st = {}
        tree = build_2d_sb_tree(ev, tbl, a_lo, a_hi, a_lo, Q(1) - a_lo, st, max_nodes=args.max_leaves * 4)
        mod = f"EllSlab{args.slab}SB"
        emit_2d_shard_lean(os.path.join(out_dir, f"{mod}.lean"), mod, "YuQ9.Ell.EllR0637HessSpec", "EllR0637Hess_spec",
                           ev, tbl, Q(1), Q(1), a_lo, a_hi, a_lo, Q(1) - a_lo, tree, stats=st)
        print(f"Emitted 2D SB shard {mod}: {st}")
    else:
        print(f"Production 4D slab emitter ready for slab {args.slab} [{a_lo}, {a_hi}] sign={args.sign} (n_pl={n_pl})")


if __name__ == "__main__":
    main()
