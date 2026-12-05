#!/usr/bin/env python3
# Copyright 2026 Google LLC
# Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
"""Track F1: Interior q=9 4D Exact Rational SOS Anchor-Ladder & Multi-Channel Certificate Generator.

Supports:
  1. Multi-atom 4D SOS synthesis (`PolySOS` deg 8/10, `SqrtIdealSOS` deg 8) via exact 1D-SOS
     epigraph SDP targeting all 5 interior Lorenz channels (`b`, `1-b`, `u`, `v`, `f`).
  2. Exact `flint.fmpq_mat` 0/1-residual `C C^T + R` rounding & Kronecker Lean emitter
     matching `YuQ9.Ell.PolySOSEval` and `YuQ9.Ell.SqrtIdealSOSEval`.
  3. Exact integer multi-atom certificate builders matching `YuQ9.Ell.SOSChannelEval` verbatim:
     - `build_u1d_env_cert`        -> `U1DEnvCert` (`checkU1DEnv`, channels `b, 1-b, u, v, f-plain`)
     - `build_branch_2d_poly_cert` -> `Branch2DPolyCert` (`checkBranch2DPoly`, exact 2D `BTree2D`)
     - `build_branch_sliced_cert`  -> `BranchSlicedCert` (`checkBranchSliced`, mixed `Poly+Sqrt`)
     - `build_channel_cert`        -> `ChannelCert` (`checkChannelCert`, all 5 interior channels!)
  4. End-to-end live Lean `decide +kernel` benchmark (`--lean-bench`) and 50-leaf interior
     anchor-ladder evaluation (`--bench-50`).
"""
from __future__ import annotations

import argparse
import json
import math
import os
import pickle
import subprocess
import sys
import time
from fractions import Fraction as Q
from pathlib import Path

os.environ.setdefault("OMP_NUM_THREADS", "2")
os.environ.setdefault("OPENBLAS_NUM_THREADS", "2")
os.environ.setdefault("MKL_NUM_THREADS", "2")
os.environ.setdefault("RAYON_NUM_THREADS", "2")

import cvxpy as cp
import numpy as np

ROOT = Path(__file__).resolve().parent.parent
GEN_DIR = ROOT / "generators"
BUNDLE = ROOT / "refs" / "q9_audit_bundle"

for _p in (str(GEN_DIR), str(BUNDLE), str(BUNDLE / "base_modules")):
    if _p not in sys.path:
        sys.path.insert(0, _p)

import gen_claim4_sos as GC4


# ===========================================================================
# 1. Exact Integer 1D & 2D Polynomial / Bernstein Engine (mirrors SOSChannelEval)
# ===========================================================================

def poly_add(a: list[int], b: list[int]) -> list[int]:
    n = max(len(a), len(b))
    return [(a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0) for i in range(n)]


def poly_scale(c: int, a: list[int]) -> list[int]:
    return [c * x for x in a]


def poly_mul_lin(c0: int, c1: int, a: list[int]) -> list[int]:
    out = [0] * (len(a) + 1)
    for i, x in enumerate(a):
        out[i] += c0 * x
        out[i + 1] += c1 * x
    return out


def poly_sub_affine(lo: int, span: int, den: int, a: list[int]) -> list[int]:
    if not a:
        return []
    if len(a) == 1:
        return [a[0]]
    sub = poly_sub_affine(lo, span, den, a[1:])
    d = len(a) - 1
    return poly_add([a[0] * (den ** d)], poly_mul_lin(lo, span, sub))


def poly_subst_sq(a: list[int]) -> list[int]:
    if len(a) <= 1:
        return list(a)
    out = []
    for i, x in enumerate(a):
        out.append(x)
        if i + 1 < len(a):
            out.append(0)
    return out


def poly_to_mode(mode: str, p: list[int]) -> list[int]:
    if mode == "linAlpha":
        return list(p)
    if mode == "sqrtAlpha":
        return poly_subst_sq(p)
    if mode == "sqrtOneSub":
        return poly_subst_sq(poly_sub_affine(1, -1, 1, p))
    raise ValueError(mode)


def mon_to_bern(a: list[int]) -> list[int]:
    if not a:
        return []
    d = len(a) - 1
    L = 1
    for k in range(1, d + 1):
        L = math.lcm(L, math.comb(d, k))
    w = [a[k] * (L // math.comb(d, k)) for k in range(d + 1)]
    return [sum(math.comb(j, k) * w[k] for k in range(j + 1)) for j in range(d + 1)]


def dc_step(b: list[int]) -> list[int]:
    return [b[i] + b[i + 1] for i in range(len(b) - 1)]


def dc_left(b: list[int]) -> list[int]:
    if not b:
        return []
    k = len(b) - 1
    out = []
    cur = b
    while k > 0:
        out.append((1 << k) * cur[0])
        cur = dc_step(cur)
        k -= 1
    out.append(cur[0])
    return out


def dc_right(b: list[int]) -> list[int]:
    return list(reversed(dc_left(list(reversed(b)))))


def build_btree_1d(b: list[int], max_depth: int = 16, max_nodes: int = 128) -> str | None:
    budget = [max_nodes]

    def go(cur: list[int], d: int) -> str | None:
        if all(x >= 0 for x in cur):
            return ".leaf"
        if d == 0 or budget[0] <= 0:
            return None
        budget[0] -= 1
        left = go(dc_left(cur), d - 1)
        if left is None:
            return None
        right = go(dc_right(cur), d - 1)
        if right is None:
            return None
        return f"(.split {left} {right})"

    return go(b, max_depth)


# --- 2D Bernstein Engine (mirrors SOSChannelEval §5 verbatim!) ---

def poly2d_add(r1: list[list[int]], r2: list[list[int]]) -> list[list[int]]:
    n = max(len(r1), len(r2))
    out = []
    for i in range(n):
        a = r1[i] if i < len(r1) else []
        b = r2[i] if i < len(r2) else []
        out.append(poly_add(a, b))
    return out


def poly2d_scale(c: int, rows: list[list[int]]) -> list[list[int]]:
    return [poly_scale(c, r) for r in rows]


def poly2d_mul_lin_x(c0: int, c1: int, rows: list[list[int]]) -> list[list[int]]:
    return poly2d_add(poly2d_scale(c0, rows), [[]] + poly2d_scale(c1, rows))


def pad_rect(nx: int, ny: int, rows: list[list[int]]) -> list[list[int]]:
    padded = [r + [0] * (ny - len(r)) for r in rows]
    while len(padded) < nx:
        padded.append([0] * ny)
    return padded


def poly2d_sub_y(y_lo: int, y_span: int, y_den: int, rows: list[list[int]]) -> list[list[int]]:
    return [poly_sub_affine(y_lo, y_span, y_den, r) for r in rows]


def poly2d_sub_x(x_lo: int, x_span: int, x_den: int, rows: list[list[int]]) -> list[list[int]]:
    if not rows:
        return []
    if len(rows) == 1:
        return [rows[0]]
    sub = poly2d_sub_x(x_lo, x_span, x_den, rows[1:])
    d = len(rows) - 1
    return poly2d_add([poly_scale(x_den ** d, rows[0])], poly2d_mul_lin_x(x_lo, x_span, sub))


def mon_to_bern_x(rows: list[list[int]]) -> list[list[int]]:
    if not rows:
        return []
    d = len(rows) - 1
    L = 1
    for k in range(1, d + 1):
        L = math.lcm(L, math.comb(d, k))
    w = [poly_scale(L // math.comb(d, k), rows[k]) for k in range(d + 1)]
    out = []
    for j in range(d + 1):
        acc: list[int] = []
        for k in range(j + 1):
            acc = poly_add(acc, poly_scale(math.comb(j, k), w[k]))
        out.append(acc)
    return out


def mon2d_to_bern(rows: list[list[int]]) -> list[list[int]]:
    return mon_to_bern_x([mon_to_bern(r) for r in rows])


def dc_left_x(rows: list[list[int]]) -> list[list[int]]:
    if not rows:
        return []
    k = len(rows) - 1
    cur = rows
    out = []
    while k > 0:
        out.append(poly_scale(1 << k, cur[0]))
        cur = [poly_add(cur[i], cur[i + 1]) for i in range(len(cur) - 1)]
        k -= 1
    out.append(cur[0])
    return out


def dc_right_x(rows: list[list[int]]) -> list[list[int]]:
    return list(reversed(dc_left_x(list(reversed(rows)))))


def dc_left_y(rows: list[list[int]]) -> list[list[int]]:
    return [dc_left(r) for r in rows]


def dc_right_y(rows: list[list[int]]) -> list[list[int]]:
    return [dc_right(r) for r in rows]


def build_btree_2d(rows: list[list[int]], max_depth: int = 12, split_y_bias: int = 3, max_nodes: int = 96) -> str | None:
    budget = [max_nodes]

    def go(cur: list[list[int]], d: int) -> str | None:
        if all(x >= 0 for r in cur for x in r):
            return ".leaf"
        if d == 0 or budget[0] <= 0:
            return None
        budget[0] -= 1
        nx = len(cur)
        ny = len(cur[0]) if cur else 0
        x_spread = max(abs(cur[-1][j] - cur[0][j]) for j in range(ny)) if nx > 1 else 0
        y_spread = max(abs(cur[i][-1] - cur[i][0]) for i in range(nx)) if ny > 1 else 0
        try_y_first = (y_spread * split_y_bias >= x_spread) if ny > 1 else False
        ax = "Y" if (try_y_first and ny > 1) else ("X" if nx > 1 else "Y")
        if ax == "Y" and ny > 1:
            l = go(dc_left_y(cur), d - 1)
            if l is None:
                return None
            r = go(dc_right_y(cur), d - 1)
            if r is None:
                return None
            return f"(.splitY {l} {r})"
        if nx > 1:
            l = go(dc_left_x(cur), d - 1)
            if l is None:
                return None
            r = go(dc_right_x(cur), d - 1)
            if r is None:
                return None
            return f"(.splitX {l} {r})"
        return None

    return go(rows, max_depth)


# ===========================================================================
# 2. Exact `atomLowerPoly1D` & `polyAtom2D` Mirrors (bit-for-bit identical to Lean!)
# ===========================================================================

def sqrt_enc(x_num: int, x_den: int, c_den: int = 10**4) -> tuple[int, int, int]:
    assert x_num >= 0 and x_den > 0
    t = x_num * c_den * c_den
    c_lo = math.isqrt(t // x_den)
    c_hi = c_lo if c_lo * c_lo * x_den == t else c_lo + 1
    assert c_lo * c_lo * x_den <= t <= c_hi * c_hi * x_den
    return c_lo, c_hi, c_den


def sqrt_icc_enc(a_lo: int, a_hi: int, seg_den: int, v_den: int = 10**4) -> tuple[int, int, int]:
    assert 0 <= a_lo < a_hi <= seg_den
    v_lo = math.isqrt((a_lo * v_den * v_den) // seg_den)
    t_hi = a_hi * v_den * v_den
    v_hi = math.isqrt(t_hi // seg_den)
    if v_hi * v_hi * seg_den < t_hi:
        v_hi += 1
    if v_hi <= v_lo:
        v_hi = v_lo + 1
    assert v_lo * v_lo * seg_den <= a_lo * v_den * v_den
    assert a_hi * v_den * v_den <= v_hi * v_hi * seg_den
    return v_lo, v_hi, v_den


def swap_p_terms(p_terms: list[tuple[int, int, int]]) -> list[tuple[int, int, int]]:
    return [(j, i, c) for (i, j, c) in p_terms]


def poly_slice_at_a(a_num: int, a_den: int, deg: int, p_terms: list[tuple[int, int, int]]) -> list[int]:
    x0_num = 2 * a_num - a_den
    acc = [0] * (deg + 1)
    for (i, j, c) in p_terms:
        acc[j] += c * (x0_num ** i) * (a_den ** (deg - i))
    return acc


def sqrt_slice_v_lo(c_lo: int, c_hi: int, c_den: int, deg: int, p_terms: list[tuple[int, int, int]]) -> list[int]:
    acc = [0] * (deg + 1)
    for (i, j, c) in p_terms:
        u_pow = (c_lo ** i) if c >= 0 else (c_hi ** i)
        acc[j] += c * u_pow * (c_den ** (deg - i))
    return acc


def atom_lower_poly_1d(
    poly_certs: list[dict],
    sqrt_certs: list[dict],
    a_num: int,
    a_den: int,
    mode: str,
    atom_kind: str,
    atom_idx: int = 0,
    c_den: int = 10**4,
) -> tuple[list[int], int, tuple[int, int, int]]:
    """Mirror of `SOSChannelEval.atomLowerPoly1D`. Returns (poly_t, scale, (cLo, cHi, cDen))."""
    if atom_kind == "zero":
        return [0], 1, (0, 1, 1)
    if atom_kind == "frechet":
        return poly_to_mode(mode, [a_num - a_den, a_den]), a_den, (0, 1, 1)
    if atom_kind in ("polyOrig", "polySwap"):
        cert = poly_certs[atom_idx]
        terms = swap_p_terms(cert["p_terms"]) if atom_kind == "polySwap" else cert["p_terms"]
        py = poly_slice_at_a(a_num, a_den, cert["deg"], terms)
        pa = poly_sub_affine(-1, 2, 1, py)
        s = (a_den ** cert["deg"]) * cert["p_den"]
        return poly_to_mode(mode, pa), s, (0, 1, 1)
    if atom_kind in ("polyDual", "polyDualSwap"):
        cert = poly_certs[atom_idx]
        terms = swap_p_terms(cert["p_terms"]) if atom_kind == "polyDualSwap" else cert["p_terms"]
        py = poly_slice_at_a(a_den - a_num, a_den, cert["deg"], terms)
        pa = poly_sub_affine(1, -2, 1, py)
        a_pow = a_den ** cert["deg"]
        p_den = cert["p_den"]
        s = a_den * a_pow * p_den
        lin = [a_pow * p_den * (a_num - a_den), a_pow * p_den * a_den]
        comb = poly_add(poly_scale(a_den, pa), lin)
        return poly_to_mode(mode, comb), s, (0, 1, 1)
    if atom_kind in ("sqrtOrig", "sqrtSwap"):
        assert mode == "sqrtAlpha"
        cert = sqrt_certs[atom_idx]
        c_lo, c_hi, c_d = sqrt_enc(a_num, a_den, c_den)
        terms = swap_p_terms(cert["p_terms"]) if atom_kind == "sqrtSwap" else cert["p_terms"]
        pv = sqrt_slice_v_lo(c_lo, c_hi, c_d, cert["deg"], terms)
        s = (c_d ** cert["deg"]) * cert["p_den"]
        return pv, s, (c_lo, c_hi, c_d)
    if atom_kind in ("sqrtDual", "sqrtDualSwap"):
        assert mode == "sqrtOneSub"
        cert = sqrt_certs[atom_idx]
        c_lo, c_hi, c_d = sqrt_enc(a_den - a_num, a_den, c_den)
        terms = swap_p_terms(cert["p_terms"]) if atom_kind == "sqrtDualSwap" else cert["p_terms"]
        pw = sqrt_slice_v_lo(c_lo, c_hi, c_d, cert["deg"], terms)
        c_pow = c_d ** cert["deg"]
        p_den = cert["p_den"]
        s = a_den * c_pow * p_den
        comb = poly_add(poly_scale(a_den, pw), [c_pow * p_den * a_num, 0, -(c_pow * p_den * a_den)])
        return comb, s, (c_lo, c_hi, c_d)
    raise ValueError(atom_kind)


def poly_terms_to_2d(deg: int, sgn_x: int, p_terms: list[tuple[int, int, int]]) -> list[list[int]]:
    tbl = [[0] * (deg + 1) for _ in range(deg + 1)]
    for (i, j, c) in p_terms:
        tbl[i][j] += c * (sgn_x ** i)
    return tbl


def poly_atom_2d(poly_certs: list[dict], sgn: int, atom_kind: str, atom_idx: int = 0) -> tuple[list[list[int]], int]:
    """Mirror of `SOSChannelEval.polyAtom2D`."""
    if atom_kind == "zero":
        return [[0]], 1
    if atom_kind == "frechet":
        return [[-1, 2], [sgn, 0]], 2
    if atom_kind in ("polyOrig", "polySwap"):
        cert = poly_certs[atom_idx]
        terms = swap_p_terms(cert["p_terms"]) if atom_kind == "polySwap" else cert["p_terms"]
        tbl = poly_terms_to_2d(cert["deg"], sgn, terms)
        return poly2d_sub_y(-1, 2, 1, tbl), cert["p_den"]
    if atom_kind in ("polyDual", "polyDualSwap"):
        cert = poly_certs[atom_idx]
        terms = swap_p_terms(cert["p_terms"]) if atom_kind == "polyDualSwap" else cert["p_terms"]
        tbl = poly_terms_to_2d(cert["deg"], -sgn, terms)
        sub_y = poly2d_sub_y(1, -2, 1, tbl)
        p_den = cert["p_den"]
        lin = [[-p_den, 2 * p_den], [p_den * sgn, 0]]
        return poly2d_add(poly2d_scale(2, sub_y), lin), 2 * p_den
    raise ValueError(atom_kind)


# ===========================================================================
# 3. Multi-Atom Float Envelope Evaluator & Automatic Certificate Builders
# ===========================================================================

def _eval_poly_cert_raw(cert: dict, a: np.ndarray, b: np.ndarray) -> np.ndarray:
    x, y = 2.0 * a - 1.0, 2.0 * b - 1.0
    deg = cert["deg"]
    xp = [np.ones_like(x)]
    yp = [np.ones_like(y)]
    for _ in range(deg):
        xp.append(xp[-1] * x)
        yp.append(yp[-1] * y)
    out = np.zeros_like(x, dtype=np.float64)
    inv_d = 1.0 / cert["p_den"]
    for (i, j, c) in cert["p_terms"]:
        out += (c * inv_d) * xp[i] * yp[j]
    return out


def _eval_sqrt_cert_raw(cert: dict, a: np.ndarray, b: np.ndarray) -> np.ndarray:
    u, v = np.sqrt(np.clip(a, 0.0, 1.0)), np.sqrt(np.clip(b, 0.0, 1.0))
    deg = cert["deg"]
    up = [np.ones_like(u)]
    vp = [np.ones_like(v)]
    for _ in range(deg):
        up.append(up[-1] * u)
        vp.append(vp[-1] * v)
    out = np.zeros_like(u, dtype=np.float64)
    inv_d = 1.0 / cert["p_den"]
    for (i, j, c) in cert["p_terms"]:
        out += (c * inv_d) * up[i] * vp[j]
    return out


def eval_atom_ref(poly_certs: list[dict], sqrt_certs: list[dict], atom_kind: str, idx: int,
                  a: np.ndarray, b: np.ndarray) -> np.ndarray:
    if atom_kind == "zero":
        return np.zeros_like(a, dtype=np.float64)
    if atom_kind == "frechet":
        return a + b - 1.0
    if atom_kind == "polyOrig":
        return _eval_poly_cert_raw(poly_certs[idx], a, b)
    if atom_kind == "polySwap":
        return _eval_poly_cert_raw(poly_certs[idx], b, a)
    if atom_kind == "polyDual":
        return a + b - 1.0 + _eval_poly_cert_raw(poly_certs[idx], 1.0 - a, 1.0 - b)
    if atom_kind == "polyDualSwap":
        return a + b - 1.0 + _eval_poly_cert_raw(poly_certs[idx], 1.0 - b, 1.0 - a)
    if atom_kind == "sqrtOrig":
        return _eval_sqrt_cert_raw(sqrt_certs[idx], a, b)
    if atom_kind == "sqrtSwap":
        return _eval_sqrt_cert_raw(sqrt_certs[idx], b, a)
    if atom_kind == "sqrtDual":
        return a + b - 1.0 + _eval_sqrt_cert_raw(sqrt_certs[idx], 1.0 - a, 1.0 - b)
    if atom_kind == "sqrtDualSwap":
        return a + b - 1.0 + _eval_sqrt_cert_raw(sqrt_certs[idx], 1.0 - b, 1.0 - a)
    raise ValueError(atom_kind)


def all_atom_refs(n_poly: int, n_sqrt: int, poly_only: bool = False) -> list[tuple[str, int]]:
    refs: list[tuple[str, int]] = [("zero", 0), ("frechet", 0)]
    for i in range(n_poly):
        for k in ("polyOrig", "polySwap", "polyDual", "polyDualSwap"):
            refs.append((k, i))
    if not poly_only:
        for i in range(n_sqrt):
            for k in ("sqrtOrig", "sqrtSwap", "sqrtDual", "sqrtDualSwap"):
                refs.append((k, i))
    return refs


def atom_var_mode(atom_kind: str) -> str:
    if atom_kind in ("sqrtOrig", "sqrtSwap"):
        return "sqrtAlpha"
    if atom_kind in ("sqrtDual", "sqrtDualSwap"):
        return "sqrtOneSub"
    return "linAlpha"


def fmt_qval(q: Q) -> str:
    return f"⟨{q.numerator}, {q.denominator}⟩"


def fmt_atom_ref(kind: str, idx: int) -> str:
    if kind in ("zero", "frechet"):
        return f".{kind}"
    return f".{kind} {idx}"


def fmt_atom_hint(kind: str, idx: int, enc: tuple[int, int, int]) -> str:
    if kind.startswith("sqrt"):
        return f"{{ atom := {fmt_atom_ref(kind, idx)}, cLo := {enc[0]}, cHi := {enc[1]}, cDen := {enc[2]} }}"
    return f"{{ atom := {fmt_atom_ref(kind, idx)} }}"


def build_u1d_env_cert(
    poly_certs: list[dict],
    sqrt_certs: list[dict],
    mu_q: Q,
    tau_q: Q,
    u_den: int = 10**6,
    seg_den: int = 256,
    max_depth: int = 18,
) -> dict:
    """Build exact multi-atom `U1DEnvCert` verified to pass `SOSChannelEval.checkU1DEnv`!"""
    refs = all_atom_refs(len(poly_certs), len(sqrt_certs))
    al_fine = np.unique(np.concatenate([np.array([0.0]), np.geomspace(1e-6, 0.05, 160), np.linspace(0.05, 1.0, 240)]))
    a_val = 1.0 - float(mu_q)
    a_arr = np.full_like(al_fine, a_val)
    tau_f = float(tau_q)

    # Evaluate every atom across al_fine
    phi_mat = np.vstack([eval_atom_ref(poly_certs, sqrt_certs, k, i, a_arr, al_fine) for (k, i) in refs])
    phi_env = np.max(phi_mat, axis=0)
    u_est = float(np.max((1.0 - tau_f) * al_fine - phi_env))

    # Pick winning atom on each grid bin [j/seg_den, (j+1)/seg_den] and merge adjacent identical winners!
    # First check if a single atom certifies the entire [0, 1] at u_est + tiny bump (common when 1 atom dominates!)
    base_num = math.ceil(max(0.0, u_est) * u_den)

    def try_cert_u(u_q: Q) -> list[dict] | None:
        a_num = mu_q.denominator - mu_q.numerator
        a_den = mu_q.denominator
        tau_d = tau_q.denominator
        u_d = u_q.denominator

        def verify_seg(lo_i: int, hi_i: int, s_d: int, k: str, idx: int) -> dict | None:
            mode = atom_var_mode(k)
            p_a, s_a, enc = atom_lower_poly_1d(poly_certs, sqrt_certs, a_num, a_den, mode, k, idx)
            c0 = s_a * tau_d * u_q.numerator
            c1 = -(s_a * (tau_d - tau_q.numerator) * u_d)
            q_poly = poly_add(poly_scale(tau_d * u_d, p_a), poly_to_mode(mode, [c0, c1]))
            if mode == "linAlpha":
                t_lo, t_hi, t_den = lo_i, hi_i, s_d
            elif mode == "sqrtAlpha":
                t_lo, t_hi, t_den = sqrt_icc_enc(lo_i, hi_i, s_d)
            else:
                t_lo, t_hi, t_den = sqrt_icc_enc(s_d - hi_i, s_d - lo_i, s_d)
            sub = poly_sub_affine(t_lo, t_hi - t_lo, t_den, q_poly)
            tr = build_btree_1d(mon_to_bern(sub), max_depth=max_depth)
            if tr is None:
                return None
            return {
                "aLo": lo_i, "aHi": hi_i, "segDen": s_d, "mode": mode,
                "tLo": t_lo, "tHi": t_hi, "tDen": t_den,
                "atom": (k, idx), "enc": enc, "tree": tr,
            }

        # Fast path: check single best atom over entire [0, 1]
        best_single = sorted(
            range(len(refs)),
            key=lambda r_i: float(np.max((1.0 - tau_f) * al_fine - phi_mat[r_i])),
        )
        for r_i in best_single[:3]:
            k, idx = refs[r_i]
            seg = verify_seg(0, 1, 1, k, idx)
            if seg is not None:
                return [seg]

        # Multi-atom piecewise partition of [0, 1] by recursive dyadic splitting (starts from [0, 1]!)
        def cover_interval(lo_i: int, hi_i: int, s_d: int, depth: int) -> list[dict] | None:
            # Sample midpoint & endpoints to rank atoms on [lo_i/s_d, hi_i/s_d]
            al_sub = np.linspace(lo_i / s_d, hi_i / s_d, 17)
            a_sub = np.full_like(al_sub, a_val)
            scores = []
            for r_i, (k, idx) in enumerate(refs):
                pv = eval_atom_ref(poly_certs, sqrt_certs, k, idx, a_sub, al_sub)
                worst = float(np.max((1.0 - tau_f) * al_sub - pv))
                scores.append((worst, k, idx))
            scores.sort(key=lambda t: t[0])
            for worst, k, idx in scores[:3]:
                if worst <= float(u_q) + 1e-9:
                    seg = verify_seg(lo_i, hi_i, s_d, k, idx)
                    if seg is not None:
                        return [seg]
            if depth <= 0:
                return None
            # Split at midpoint
            lo2, hi2, sd2 = lo_i * 2, hi_i * 2, s_d * 2
            mid = (lo2 + hi2) // 2
            left = cover_interval(lo2, mid, sd2, depth - 1)
            if left is None:
                return None
            right = cover_interval(mid, hi2, sd2, depth - 1)
            if right is None:
                return None
            return left + right

        return cover_interval(0, 1, 1, depth=8)

    for bump in (5, 15, 40, 100, 250, 600, 1500, 4000):
        u_q = Q(base_num + bump, u_den)
        segs = try_cert_u(u_q)
        if segs is not None:
            return {"mu": mu_q, "tau": tau_q, "uBound": u_q, "segs": segs, "u_est": u_est}
    raise RuntimeError(f"build_u1d_env_cert failed for mu={mu_q}, tau={tau_q}, u_est={u_est}")


def build_branch_2d_poly_cert(
    poly_certs: list[dict],
    b_lo_q: Q,
    b_hi_q: Q,
    wa_q: Q,
    wb_q: Q,
    tau_q: Q,
    u_den: int = 10**6,
    max_depth: int = 0,
) -> dict:
    """Build exact 2D de Casteljau Bernstein `Branch2DPolyCert` (`SOSChannelEval.checkBranch2DPoly`)."""
    refs = all_atom_refs(len(poly_certs), 0, poly_only=True)
    al_fine = np.unique(np.concatenate([np.array([0.0]), np.geomspace(1e-6, 0.05, 100), np.linspace(0.05, 1.0, 140)]))
    betas = np.linspace(float(b_lo_q), float(b_hi_q), 9) if b_hi_q > b_lo_q else np.array([float(b_lo_q)])
    wa_f, wb_f, tau_f = float(wa_q), float(wb_q), float(tau_q)

    # Estimate tight U_br over beta in [b_lo, b_hi], alpha in [0, 1]
    u_est = 0.0
    for bet in betas:
        ap = np.full_like(al_fine, 0.5 * (1.0 + bet))
        am = np.full_like(al_fine, 0.5 * (1.0 - bet))
        phi_p = np.max(np.vstack([eval_atom_ref(poly_certs, [], k, i, ap, al_fine) for (k, i) in refs]), axis=0)
        phi_m = np.max(np.vstack([eval_atom_ref(poly_certs, [], k, i, am, al_fine) for (k, i) in refs]), axis=0)
        u_est = max(u_est, float(np.max(0.5 * (1.0 - tau_f) * al_fine - wa_f * phi_p - wb_f * phi_m)))

    b_den = math.lcm(b_lo_q.denominator, b_hi_q.denominator)
    b_lo_i = int(b_lo_q * b_den)
    b_hi_i = int(b_hi_q * b_den)
    base_num = math.ceil(max(0.0, u_est) * u_den)

    def try_cert(u_q: Q) -> list[dict] | None:
        wa_d, wb_d, tau_d, u_d = wa_q.denominator, wb_q.denominator, tau_q.denominator, u_q.denominator

        def verify_box(a_lo: int, a_hi: int, a_den: int, kp: tuple[str, int], km: tuple[str, int]) -> dict | None:
            pP, sP = poly_atom_2d(poly_certs, 1, kp[0], kp[1])
            pM, sM = poly_atom_2d(poly_certs, -1, km[0], km[1])
            kP = 2 * wa_q.numerator * wb_d * tau_d * u_d * sM
            kM = 2 * wb_q.numerator * wa_d * tau_d * u_d * sP
            baseS = wa_d * wb_d * sP * sM
            c0 = 2 * baseS * tau_d * u_q.numerator
            c1 = -(baseS * (tau_d - tau_q.numerator) * u_d)
            q2d = poly2d_add(poly2d_add(poly2d_scale(kP, pP), poly2d_scale(kM, pM)), [[c0, c1]])
            nx = max(1, len(q2d))
            ny = max(1, max((len(r) for r in q2d), default=1))
            rect = pad_rect(nx, ny, q2d)
            sub_y = poly2d_sub_y(a_lo, a_hi - a_lo, a_den, rect)
            sub_xy = poly2d_sub_x(b_lo_i, b_hi_i - b_lo_i, b_den, sub_y)
            bern2d = mon2d_to_bern(sub_xy)
            tr = build_btree_2d(bern2d, max_depth=max_depth)
            if tr is None:
                return None
            return {
                "bLo": b_lo_i, "bHi": b_hi_i, "bDen": b_den,
                "aLo": a_lo, "aHi": a_hi, "aDen": a_den,
                "atomP": kp, "atomM": km, "tree": tr,
            }

        def cover_alpha(a_lo: int, a_hi: int, a_den: int, depth: int) -> list[dict] | None:
            bm_f = 0.5 * (float(b_lo_q) + float(b_hi_q))
            al_sub = np.linspace(a_lo / a_den, a_hi / a_den, 17)
            ap = np.full_like(al_sub, 0.5 * (1.0 + bm_f))
            am = np.full_like(al_sub, 0.5 * (1.0 - bm_f))
            # Pick best atomP & atomM independently on this alpha interval (dominant maximizing atoms!)
            vp_list = [(float(np.mean(eval_atom_ref(poly_certs, [], k, i, ap, al_sub))), (k, i)) for (k, i) in refs]
            vm_list = [(float(np.mean(eval_atom_ref(poly_certs, [], k, i, am, al_sub))), (k, i)) for (k, i) in refs]
            vp_list.sort(key=lambda t: -t[0])
            vm_list.sort(key=lambda t: -t[0])
            # Also try identical pair (k, k) of top candidates
            cand_pairs = []
            seen = set()
            for _, kp in vp_list[:3]:
                for _, km in vm_list[:3]:
                    if (kp, km) not in seen:
                        seen.add((kp, km))
                        cand_pairs.append((kp, km))
            for kp, km in cand_pairs:
                bx = verify_box(a_lo, a_hi, a_den, kp, km)
                if bx is not None:
                    return [bx]
            if depth <= 0:
                return None
            lo2, hi2, ad2 = a_lo * 2, a_hi * 2, a_den * 2
            mid = (lo2 + hi2) // 2
            l = cover_alpha(lo2, mid, ad2, depth - 1)
            if l is None:
                return None
            r = cover_alpha(mid, hi2, ad2, depth - 1)
            if r is None:
                return None
            return l + r

        boxes = cover_alpha(0, 1, 1, depth=6)
        if boxes is None:
            return None
        return [{"bLo": b_lo_i, "bHi": b_hi_i, "bDen": b_den, "boxes": boxes}]

    for bump in (5, 15, 40, 100, 250, 600, 1500, 4000):
        u_q = Q(base_num + bump, u_den)
        slices = try_cert(u_q)
        if slices is not None:
            return {
                "kind": "poly2D", "bLo": b_lo_q, "bHi": b_hi_q, "wa": wa_q, "wb": wb_q,
                "tau": tau_q, "uBound": u_q, "slices": slices, "u_est": u_est,
            }
    raise RuntimeError(f"build_branch_2d_poly_cert failed for B=[{b_lo_q},{b_hi_q}], tau={tau_q}, u_est={u_est}")


def build_branch_sliced_cert(
    poly_certs: list[dict],
    sqrt_certs: list[dict],
    b_lo_q: Q,
    b_hi_q: Q,
    wa_q: Q,
    wb_q: Q,
    tau_q: Q,
    n_beta_slices: int = 1,
    u_den: int = 10**6,
    max_depth: int = 18,
) -> dict:
    """Build universal `β`-sliced `BranchSlicedCert` (`SOSChannelEval.checkBranchSliced`)
    supporting arbitrary mixed `Poly` + `Sqrt` multi-atom envelopes!"""
    refs = all_atom_refs(len(poly_certs), len(sqrt_certs))
    al_fine = np.unique(np.concatenate([np.array([0.0]), np.geomspace(1e-6, 0.05, 120), np.linspace(0.05, 1.0, 140)]))
    wa_f, wb_f, tau_f = float(wa_q), float(wb_q), float(tau_q)

    # Subdivide [b_lo_q, b_hi_q] into n_beta_slices equal exact rational slices
    b_pts = [b_lo_q + (b_hi_q - b_lo_q) * Q(k, n_beta_slices) for k in range(n_beta_slices + 1)]
    u_est = 0.0
    for k_s in range(n_beta_slices):
        sl_lo, sl_hi = float(b_pts[k_s]), float(b_pts[k_s + 1])
        ap = np.full_like(al_fine, 0.5 * (1.0 + sl_lo))
        am = np.full_like(al_fine, 0.5 * (1.0 - sl_hi))
        phi_p = np.max(np.vstack([eval_atom_ref(poly_certs, sqrt_certs, k, i, ap, al_fine) for (k, i) in refs]), axis=0)
        phi_m = np.max(np.vstack([eval_atom_ref(poly_certs, sqrt_certs, k, i, am, al_fine) for (k, i) in refs]), axis=0)
        u_est = max(u_est, float(np.max(0.5 * (1.0 - tau_f) * al_fine - wa_f * phi_p - wb_f * phi_m)))

    base_num = math.ceil(max(0.0, u_est) * u_den)

    def try_cert(u_q: Q) -> list[dict] | None:
        wa_d, wb_d, tau_d, u_d = wa_q.denominator, wb_q.denominator, tau_q.denominator, u_q.denominator
        slices_out = []
        for k_s in range(n_beta_slices):
            sl_lo_q, sl_hi_q = b_pts[k_s], b_pts[k_s + 1]
            b_den = math.lcm(sl_lo_q.denominator, sl_hi_q.denominator)
            b_lo_i, b_hi_i = int(sl_lo_q * b_den), int(sl_hi_q * b_den)
            aP_num, aM_num, two_b = b_den + b_lo_i, b_den - b_hi_i, 2 * b_den

            def verify_seg(lo_i: int, hi_i: int, s_d: int, mode: str, kp: tuple[str, int], km: tuple[str, int]) -> dict | None:
                pP, sP, encP = atom_lower_poly_1d(poly_certs, sqrt_certs, aP_num, two_b, mode, kp[0], kp[1])
                pM, sM, encM = atom_lower_poly_1d(poly_certs, sqrt_certs, aM_num, two_b, mode, km[0], km[1])
                kP = 2 * wa_q.numerator * wb_d * tau_d * u_d * sM
                kM = 2 * wb_q.numerator * wa_d * tau_d * u_d * sP
                baseS = wa_d * wb_d * sP * sM
                c0 = 2 * baseS * tau_d * u_q.numerator
                c1 = -(baseS * (tau_d - tau_q.numerator) * u_d)
                q_poly = poly_add(
                    poly_add(poly_scale(kP, pP), poly_scale(kM, pM)),
                    poly_to_mode(mode, [c0, c1]),
                )
                if mode == "linAlpha":
                    t_lo, t_hi, t_den = lo_i, hi_i, s_d
                elif mode == "sqrtAlpha":
                    t_lo, t_hi, t_den = sqrt_icc_enc(lo_i, hi_i, s_d)
                else:
                    t_lo, t_hi, t_den = sqrt_icc_enc(s_d - hi_i, s_d - lo_i, s_d)
                sub = poly_sub_affine(t_lo, t_hi - t_lo, t_den, q_poly)
                tr = build_btree_1d(mon_to_bern(sub), max_depth=max_depth)
                if tr is None:
                    return None
                return {
                    "aLo": lo_i, "aHi": hi_i, "segDen": s_d, "mode": mode,
                    "tLo": t_lo, "tHi": t_hi, "tDen": t_den,
                    "atomP": kp, "encP": encP, "atomM": km, "encM": encM, "tree": tr,
                }

            def compat_mode(kp: tuple[str, int], km: tuple[str, int]) -> str | None:
                m1, m2 = atom_var_mode(kp[0]), atom_var_mode(km[0])
                if m1 == m2:
                    return m1
                if m1 == "linAlpha":
                    return m2
                if m2 == "linAlpha":
                    return m1
                return None  # sqrtAlpha and sqrtOneSub incompatible on same segment

            def cover_alpha(lo_i: int, hi_i: int, s_d: int, depth: int) -> list[dict] | None:
                al_sub = np.linspace(lo_i / s_d, hi_i / s_d, 17)
                ap = np.full_like(al_sub, aP_num / two_b)
                am = np.full_like(al_sub, aM_num / two_b)
                vp = sorted(
                    [(float(np.mean(eval_atom_ref(poly_certs, sqrt_certs, k, i, ap, al_sub))), (k, i)) for (k, i) in refs],
                    key=lambda t: -t[0],
                )
                vm = sorted(
                    [(float(np.mean(eval_atom_ref(poly_certs, sqrt_certs, k, i, am, al_sub))), (k, i)) for (k, i) in refs],
                    key=lambda t: -t[0],
                )
                for _, kp in vp[:4]:
                    for _, km in vm[:4]:
                        md = compat_mode(kp, km)
                        if md is None:
                            continue
                        seg = verify_seg(lo_i, hi_i, s_d, md, kp, km)
                        if seg is not None:
                            return [seg]
                if depth <= 0:
                    return None
                lo2, hi2, sd2 = lo_i * 2, hi_i * 2, s_d * 2
                mid = (lo2 + hi2) // 2
                l = cover_alpha(lo2, mid, sd2, depth - 1)
                if l is None:
                    return None
                r = cover_alpha(mid, hi2, sd2, depth - 1)
                if r is None:
                    return None
                return l + r

            segs = cover_alpha(0, 1, 1, depth=6)
            if segs is None:
                return None
            slices_out.append({"bLo": b_lo_i, "bHi": b_hi_i, "bDen": b_den, "segs": segs})
        return slices_out

    for bump in (5, 15, 40, 100, 250, 600, 1500, 4000):
        u_q = Q(base_num + bump, u_den)
        slices = try_cert(u_q)
        if slices is not None:
            return {
                "kind": "sliced", "bLo": b_lo_q, "bHi": b_hi_q, "wa": wa_q, "wb": wb_q,
                "tau": tau_q, "uBound": u_q, "slices": slices, "u_est": u_est,
            }
    raise RuntimeError(f"build_branch_sliced_cert failed for B=[{b_lo_q},{b_hi_q}], tau={tau_q}, u_est={u_est}")


# ===========================================================================
# 4. Lean 4 Formatters for `SOSChannelEval` Certificates
# ===========================================================================

def fmt_u1d_env_lean(cert: dict) -> str:
    segs_s = []
    for s in cert["segs"]:
        segs_s.append(
            f"{{ aLo := {s['aLo']}, aHi := {s['aHi']}, segDen := {s['segDen']}, "
            f"mode := .{s['mode']}, tLo := {s['tLo']}, tHi := {s['tHi']}, tDen := {s['tDen']}, "
            f"hint := {fmt_atom_hint(s['atom'][0], s['atom'][1], s['enc'])}, tree := {s['tree']} }}"
        )
    return (
        f"{{ mu := {fmt_qval(cert['mu'])}, tau := {fmt_qval(cert['tau'])}, "
        f"uBound := {fmt_qval(cert['uBound'])}, segs := [\n    "
        + ",\n    ".join(segs_s)
        + "\n  ] }"
    )


def fmt_branch_lean(br: dict) -> str:
    if br["kind"] == "poly2D":
        sls = []
        for sl in br["slices"]:
            bxs = []
            for bx in sl["boxes"]:
                bxs.append(
                    f"{{ bLo := {bx['bLo']}, bHi := {bx['bHi']}, bDen := {bx['bDen']}, "
                    f"aLo := {bx['aLo']}, aHi := {bx['aHi']}, aDen := {bx['aDen']}, "
                    f"atomP := {fmt_atom_ref(*bx['atomP'])}, atomM := {fmt_atom_ref(*bx['atomM'])}, "
                    f"tree := {bx['tree']} }}"
                )
            sls.append(f"{{ bLo := {sl['bLo']}, bHi := {sl['bHi']}, bDen := {sl['bDen']}, boxes := [{', '.join(bxs)}] }}")
        return (
            f".poly2D {{ bLo := {fmt_qval(br['bLo'])}, bHi := {fmt_qval(br['bHi'])}, "
            f"wa := {fmt_qval(br['wa'])}, wb := {fmt_qval(br['wb'])}, "
            f"tau := {fmt_qval(br['tau'])}, uBound := {fmt_qval(br['uBound'])}, "
            f"slices := [{', '.join(sls)}] }}"
        )
    sls = []
    for sl in br["slices"]:
        sgs = []
        for s in sl["segs"]:
            sgs.append(
                f"{{ aLo := {s['aLo']}, aHi := {s['aHi']}, segDen := {s['segDen']}, "
                f"mode := .{s['mode']}, tLo := {s['tLo']}, tHi := {s['tHi']}, tDen := {s['tDen']}, "
                f"hintP := {fmt_atom_hint(s['atomP'][0], s['atomP'][1], s['encP'])}, "
                f"hintM := {fmt_atom_hint(s['atomM'][0], s['atomM'][1], s['encM'])}, "
                f"tree := {s['tree']} }}"
            )
        sls.append(f"{{ bLo := {sl['bLo']}, bHi := {sl['bHi']}, bDen := {sl['bDen']}, segs := [{', '.join(sgs)}] }}")
    return (
        f".sliced {{ bLo := {fmt_qval(br['bLo'])}, bHi := {fmt_qval(br['bHi'])}, "
        f"wa := {fmt_qval(br['wa'])}, wb := {fmt_qval(br['wb'])}, "
        f"tau := {fmt_qval(br['tau'])}, uBound := {fmt_qval(br['uBound'])}, "
        f"slices := [{', '.join(sls)}] }}"
    )


def fmt_channel_cert_lean(ch: str, payload: dict) -> str:
    ch_map = {"b": ".chB", "1-b": ".chOneSubB", "u": ".chU", "v": ".chV"}
    if ch in ch_map:
        return f".oneFunc {ch_map[ch]} ({fmt_u1d_env_lean(payload)})"
    assert ch == "f"
    if payload["f_kind"] == "plain":
        return f".fChan (.plain ({fmt_u1d_env_lean(payload['u'])}))"
    return (
        f".fChan (.sep ({fmt_branch_lean(payload['br1'])})\n"
        f"             ({fmt_branch_lean(payload['br2'])})\n"
        f"             {fmt_qval(payload['uBound'])})"
    )


# ===========================================================================
# 5. Exact 4D Multi-Channel Atom Synthesis + `flint.fmpq_mat` 0/1-Residual Rounding
# ===========================================================================

def _add_1d_sos_poly_nonneg(coeffs_expr, deg: int) -> list:
    h = deg // 2
    Q0 = cp.Variable((h + 1, h + 1), PSD=True)
    Q1 = cp.Variable((h, h), PSD=True)
    cons = []
    for k in range(deg + 1):
        terms = [Q0[i, k - i] for i in range(h + 1) if 0 <= k - i <= h]
        for i in range(h):
            if 0 <= k - i < h:
                terms.append(Q1[i, k - i])
            if 0 <= k - 2 - i < h:
                terms.append(-Q1[i, k - 2 - i])
        cons.append(coeffs_expr[k] == sum(terms))
    return cons


def _add_1d_sos_sqrt_nonneg(coeffs_expr, deg: int) -> list:
    h = deg // 2
    Q0 = cp.Variable((h + 1, h + 1), PSD=True)
    Q1 = cp.Variable((h, h), PSD=True)
    cons = []
    for k in range(deg + 1):
        terms = [Q0[i, k - i] for i in range(h + 1) if 0 <= k - i <= h]
        for i in range(h):
            if 0 <= k - 1 - i < h:
                terms.append(Q1[i, k - 1 - i])
            if 0 <= k - 2 - i < h:
                terms.append(-Q1[i, k - 2 - i])
        cons.append(coeffs_expr[k] == sum(terms))
    return cons


def synthesize_exact_interior_atom(
    r_q: Q,
    kind: str,
    deg: int,
    targets_1d: list[tuple[float, float, float]],
    targets_f: list[tuple[float, float, float]],
    eps_pd: float | None = None,
    lam_tr: float | None = None,
    round_exact: bool = True,
    cone: dict | None = None,
    max_threads: int = 2,
) -> dict:
    """Synthesize a single 4D `PolySOS` or `SqrtIdealSOS` atom at correlation `r_q`
    and (if `round_exact=True`) round to an exact `flint.fmpq_mat` 0/1-residual Kronecker certificate."""
    t0 = time.time()
    if eps_pd is None:
        eps_pd = 5e-6 if (kind == "poly" and deg >= 10) else 2.5e-6
    if lam_tr is None:
        lam_tr = 5e-4 if kind == "sqrt" else 2e-5
    r_f = float(r_q)
    if cone is None:
        cone = GC4.build_exact_poly_cone(r_q, deg=deg) if kind == "poly" else GC4.build_exact_sqrt_cone(r_q, deg=deg)
    p_mons = cone["p_mons"]
    n_p = len(p_mons)
    blks = cone["A_blocks"]
    c_p = cp.Variable(n_p)

    if kind == "poly":
        Gs = [cp.Variable((m, m), PSD=True) for (_, _, m, _) in blks]
        shift = sum(A @ np.eye(m).reshape(-1) for (_, _, m, A) in blks) * eps_pd
        lhs_sos = sum(A @ cp.vec(G, order="C") for (_, _, _, A), G in zip(blks, Gs)) + shift
    else:
        Gs = [cp.Variable((m, m), PSD=True) for (_, _, _, m, _) in blks]
        shift = sum(A @ np.eye(m).reshape(-1) for (_, _, _, m, A) in blks) * eps_pd
        lhs_sos = sum(A @ cp.vec(G, order="C") for (_, _, _, _, A), G in zip(blks, Gs)) + shift

    cons = [
        cone["M_delta_f"] @ c_p == lhs_sos,
        cone["C_corners"] @ c_p <= np.array([-2e-6, -2e-6, -2e-6, 1.0 - 2e-6]),
    ]

    wa, wb = 0.25 * (1.0 - r_f), 0.25 * (1.0 + r_f)
    obj_terms = []

    def poly_sc(a_val: float):
        xv = 2.0 * a_val - 1.0
        M = np.zeros((deg + 1, n_p))
        for k, (i, j) in enumerate(p_mons):
            M[j, k] += xv ** i
        return [M[j, :] @ c_p for j in range(deg + 1)]

    def sqrt_sc(a_val: float):
        uv = math.sqrt(max(0.0, min(1.0, a_val)))
        M = np.zeros((deg + 1, n_p))
        for k, (i, j) in enumerate(p_mons):
            M[j, k] += uv ** i
        return [M[j, :] @ c_p for j in range(deg + 1)]

    if kind == "poly":
        for mu, tau, wt in targets_1d:
            uv = cp.Variable()
            sc = poly_sc(1.0 - mu)
            sc[0] = sc[0] + uv - 0.5 * (1.0 - tau)
            sc[1] = sc[1] - 0.5 * (1.0 - tau)
            cons += _add_1d_sos_poly_nonneg(sc, deg)
            obj_terms.append(wt * uv)
        for bet, tau, wt in targets_f:
            u1, u2 = cp.Variable(), cp.Variable()
            sp_c, sm_c = poly_sc(0.5 * (1.0 + bet)), poly_sc(0.5 * (1.0 - bet))
            q1 = [wa * sp_c[k] + wb * sm_c[k] for k in range(deg + 1)]
            q1[0] = q1[0] + u1 - 0.25 * (1.0 - tau)
            q1[1] = q1[1] - 0.25 * (1.0 - tau)
            cons += _add_1d_sos_poly_nonneg(q1, deg)
            q2 = [wb * sp_c[k] + wa * sm_c[k] for k in range(deg + 1)]
            q2[0] = q2[0] + u2 - 0.25 * (1.0 - tau)
            q2[1] = q2[1] - 0.25 * (1.0 - tau)
            cons += _add_1d_sos_poly_nonneg(q2, deg)
            obj_terms.append(wt * (u1 + u2))
    else:
        for mu, tau, wt in targets_1d:
            uv = cp.Variable()
            sc = sqrt_sc(1.0 - mu)
            sc[0] = sc[0] + uv
            sc[2] = sc[2] - (1.0 - tau)
            cons += _add_1d_sos_sqrt_nonneg(sc, deg)
            obj_terms.append(wt * uv)
        for bet, tau, wt in targets_f:
            u1, u2 = cp.Variable(), cp.Variable()
            sp_c, sm_c = sqrt_sc(0.5 * (1.0 + bet)), sqrt_sc(0.5 * (1.0 - bet))
            q1 = [wa * sp_c[k] + wb * sm_c[k] for k in range(deg + 1)]
            q1[0] = q1[0] + u1
            q1[2] = q1[2] - 0.5 * (1.0 - tau)
            cons += _add_1d_sos_sqrt_nonneg(q1, deg)
            q2 = [wb * sp_c[k] + wa * sm_c[k] for k in range(deg + 1)]
            q2[0] = q2[0] + u2
            q2[2] = q2[2] - 0.5 * (1.0 - tau)
            cons += _add_1d_sos_sqrt_nonneg(q2, deg)
            obj_terms.append(wt * (u1 + u2))

    prob = cp.Problem(cp.Minimize(sum(obj_terms) + lam_tr * sum(cp.trace(G) for G in Gs)), cons)
    try:
        prob.solve(solver=cp.CLARABEL, tol_gap_abs=1e-9, tol_gap_rel=1e-9, tol_feas=1e-9, max_threads=max_threads)
    except Exception:
        prob.solve(solver=cp.CLARABEL, tol_gap_abs=1e-7, tol_gap_rel=1e-7, tol_feas=1e-7, max_threads=max_threads)
    sdp_sec = time.time() - t0
    assert prob.status in ("optimal", "optimal_inaccurate"), f"SDP failed: {prob.status}"

    p_den = 10**8
    c_int = [int(round(float(v) * p_den)) for v in c_p.value]
    p_terms = [(i, j, c_int[k]) for k, (i, j) in enumerate(p_mons) if c_int[k] != 0]

    res = {
        "kind": kind, "deg": deg, "r_q": r_q, "p_den": p_den, "p_terms": p_terms,
        "c_val": np.array(c_p.value, dtype=np.float64), "p_mons": p_mons,
        "sdp_sec": sdp_sec, "status": prob.status,
    }
    if not round_exact:
        return res

    t_r0 = time.time()
    c_q = [Q(v, p_den) for v in c_int]
    if kind == "poly":
        G_vals = [G.value + eps_pd * np.eye(m) for (_, _, m, _), G in zip(blks, Gs)]
        entries = [(nm, m, A) for (nm, _, m, A) in blks]
        scale_c = 10**8 if deg >= 10 else 10**7
        diag_shift = Q(2, 10**6) if deg == 8 else Q(5, 10**6)
        blk_meta = [(nm, GC4.POLY_BLOCK_LIN4[nm], basis, nm not in ("wx", "wy")) for (nm, basis, _, _) in blks]
    else:
        G_vals = [G.value + eps_pd * np.eye(m) for (_, _, _, m, _), G in zip(blks, Gs)]
        entries = [(nm, m, A) for (nm, _, _, m, A) in blks]
        scale_c = 10**8
        diag_shift = Q(25, 10**7)
        blk_meta = [
            (nm, [f".{ln}" for ln in lns], basis, nm not in ("up", "1mup", "vp", "1mvp", "up1m", "vp1m"))
            for (nm, lns, basis, _, _) in blks
        ]
    C_mats, R_diag_q, R_off_q, min_sl, used_clip = GC4._adaptive_round_cct_r(
        cone["M_delta_q"], c_q, entries, G_vals, diag_shift, scale_c,
        [1e-6, 5e-7, 2e-7, 1e-7, 5e-8, 2e-8, 1e-9],
    )
    round_sec = time.time() - t_r0
    r_den = r_q.denominator
    all_dens = [scale_c * scale_c]
    for rd in R_diag_q:
        all_dens.extend(v.denominator for v in rd)
    for ro in R_off_q:
        all_dens.extend(v.denominator for (_, _, v) in ro)
    common_d = 1
    for d0 in all_dens:
        common_d = math.lcm(common_d, d0)
    g_rp = math.gcd(common_d, r_den * p_den)
    lhs_scale = common_d // g_rp
    tot_scale = lhs_scale * r_den * p_den
    c_scale = tot_scale // (scale_c * scale_c)
    assert c_scale * scale_c * scale_c == tot_scale

    res.update({
        "lhs_scale": lhs_scale, "tot_scale": tot_scale, "c_scale": c_scale,
        "common_d_bits": common_d.bit_length(), "blk_meta": blk_meta,
        "C_mats": C_mats, "R_diag_q": R_diag_q, "R_off_q": R_off_q,
        "min_slack": min_sl, "used_clip": used_clip, "round_sec": round_sec,
    })
    return res


def emit_anchor_def_lean(res: dict, def_name: str) -> str:
    """Emit a pure-Init `PolySOSCertKron` or `SqrtSOSCertKron` Lean definition matching
    `PolySOSEval` / `SqrtIdealSOSEval` verbatim!"""
    kind, deg, r_q = res["kind"], res["deg"], res["r_q"]
    r_den, p_den = r_q.denominator, res["p_den"]
    lhs_scale, tot_scale, c_scale = res["lhs_scale"], res["tot_scale"], res["c_scale"]
    p_terms, blk_meta = res["p_terms"], res["blk_meta"]
    s1 = deg + 1
    out: list[str] = []
    rhs_maj = 0
    for bidx, (name, mult_list, basis, is_inv) in enumerate(blk_meta):
        m = len(basis)
        perm = sorted(
            range(m),
            key=lambda i: basis[i][0] + s1 * (basis[i][1] + s1 * (basis[i][2] + s1 * basis[i][3])),
        )
        inv_perm = {old: new for new, old in enumerate(perm)}
        bas_p = [basis[i] for i in perm]
        C_int = res["C_mats"][bidx]
        c_cols = [[int(C_int[old, col]) for old in perm] for col in range(C_int.shape[1])]
        r_diag_i = [int(res["R_diag_q"][bidx][old] * tot_scale) for old in perm]
        r_off_i = []
        for (i, j, v) in res["R_off_q"][bidx]:
            ni, nj = inv_perm[i], inv_perm[j]
            if ni > nj:
                ni, nj = nj, ni
            r_off_i.append((ni, nj, int(v * tot_scale)))

        if kind == "poly":
            g_l1 = 3 ** len(mult_list)
            c_l1 = c_scale * sum(sum(abs(x) for x in col) ** 2 for col in c_cols)
            r_l1 = sum(abs(x) for x in r_diag_i) + 2 * sum(abs(v) for (_, _, v) in r_off_i)
            rhs_maj += 2 * g_l1 * (c_l1 + r_l1)
            cols_expr = GC4.emit_chunked_cols(out, f"{def_name}_b{bidx}", c_cols, chunk=8)
            out.append(f"private def {def_name}_b{bidx} : PolySOSBlockKron := {{")
        else:
            g_l1 = 4 ** max(1, len(mult_list))
            c_l1 = 9 * c_scale * sum(sum(abs(x) for x in col) ** 2 for col in c_cols)
            r_l1 = 9 * (sum(abs(x) for x in r_diag_i) + 2 * sum(abs(v) for (_, _, v) in r_off_i))
            rhs_maj += 18 * g_l1 * (c_l1 + r_l1)
            cols_expr = GC4.emit_chunked_cols(out, f"{def_name}_b{bidx}", c_cols, chunk=8)
            out.append(f"private def {def_name}_b{bidx} : SqrtSOSBlockKron := {{")

        out.append(f"  mult := [{', '.join(mult_list)}], basis := {bas_p},")
        out.append(f"  inv := {str(is_inv).lower()}, cScale := {c_scale}, cCols := {cols_expr},")
        out.append(f"  rScale := 1, rDiag := {r_diag_i}, rOff := {r_off_i} }}")

    if kind == "poly":
        lhs_maj = sum(2 * lhs_scale * r_den * abs(c) * (1 << (i + j)) for (i, j, c) in p_terms)
        bits = (lhs_maj + rhs_maj).bit_length() + 2
        ty = "PolySOSCertKron"
    else:
        lhs_maj = sum(5 * 2 * lhs_scale * r_den * abs(c) * (1 << (i + j)) for (i, j, c) in p_terms)
        bits = (lhs_maj + rhs_maj).bit_length() + 4
        ty = "SqrtSOSCertKron"

    blks_s = ", ".join(f"{def_name}_b{bidx}" for bidx in range(len(blk_meta)))
    out.append(f"def {def_name} : {ty} := {{")
    out.append(f"  deg := {deg}, bits := {bits}, rNum := {r_q.numerator}, rDen := {r_den},")
    out.append(f"  pDen := {p_den}, lhsScale := {lhs_scale}, pTerms := {p_terms},")
    out.append(f"  blocks := [{blks_s}] }}")
    return "\n".join(out)


# ===========================================================================
# 6. End-to-End Live Lean `decide +kernel` Benchmark Across All 5 Channels
# ===========================================================================

def run_live_lean_benchmark(scratch_dir: Path):
    """Synthesize + flint.fmpq_mat round 3 representative interior anchors
    (low-r Sqrt8, mid-r Poly10+Sqrt8, high-r Poly10) and benchmark LIVE Lean 4
    `decide +kernel` verification across ALL 5 channels (b, 1-b, u, v, f-poly2D, f-sliced)!"""
    scratch_dir.mkdir(parents=True, exist_ok=True)
    cache_p = scratch_dir / "f1_live_lean_anchors.pkl"

    anchors = {}
    specs = [
        ("low_s8",   Q(93, 200),   "sqrt", 8,  [(0.35, 0.85, 2.0), (0.65, 0.95, 5.0), (0.65, 0.99, 8.0)], [(0.30, 0.95, 5.0), (0.30, 0.97, 8.0)]),
        ("mid_p10",  Q(5073, 8000),"poly", 10, [(0.336, 0.85, 3.0), (0.666, 0.95, 5.0), (0.666, 0.98, 8.0)], [(0.330, 0.95, 5.0), (0.330, 0.97, 8.0)]),
        ("high_p10", Q(189, 250),  "poly", 10, [(0.30, 0.85, 3.0), (0.70, 0.95, 5.0), (0.70, 0.99, 8.0)], [(0.40, 0.95, 5.0), (0.40, 0.99, 8.0)]),
    ]
    for i_s, (key, r_q, kind, deg, t1d, tf) in enumerate(specs, 1):
        p_k = scratch_dir / f"f1_anc_{key}.pkl"
        if p_k.exists():
            anchors[key] = pickle.loads(p_k.read_bytes())
            print(f"[{i_s}/3] Loaded cached {key} ({kind}{deg} at {r_q})", flush=True)
        else:
            print(f"[{i_s}/3] Synthesizing + rounding {key} ({kind}{deg} at {r_q} = {float(r_q):.6f})...", flush=True)
            anchors[key] = synthesize_exact_interior_atom(r_q, kind, deg, t1d, tf, round_exact=True)
            p_k.write_bytes(pickle.dumps(anchors[key]))
            a = anchors[key]
            print(f"  {key}: sdp={a['sdp_sec']:.1f}s, round={a['round_sec']:.2f}s, common_d={a['common_d_bits']}b, slack={a['min_slack']:.2e}", flush=True)

    # Build ALL 5 channel certificates on Leaf #174553's box B = [335/1024, 85/256] for mid_p10,
    # AND mixed Sqrt8 sliced f-channel on low_s8!
    bl, bh = Q(335, 1024), Q(85, 256)
    r_mid = Q(5073, 8000)
    r_low = Q(93, 200)
    r_hi = Q(189, 250)

    t_b0 = time.time()
    c_b = build_u1d_env_cert([anchors["mid_p10"]], [], bh, Q(1, 5))
    c_1mb = build_u1d_env_cert([anchors["mid_p10"]], [], 1 - bl, Q(17, 20))
    c_u = build_u1d_env_cert([anchors["mid_p10"]], [], (1 - bl) / 2, Q(17, 20))
    c_v = build_u1d_env_cert([anchors["mid_p10"]], [], (1 + bh) / 2, Q(19, 20))
    # Exact 2D poly2D f-channel on mid_p10 (tau=17/20, flat .leaf 2D boxes) + sliced P10 (tau=19/20)!
    wa_m, wb_m = (1 - r_mid) / 4, (1 + r_mid) / 4
    br1_sl_p = build_branch_sliced_cert([anchors["mid_p10"]], [], bl, bh, wa_m, wb_m, Q(19, 20), n_beta_slices=1)
    br2_sl_p = build_branch_sliced_cert([anchors["mid_p10"]], [], bl, bh, wb_m, wa_m, Q(19, 20), n_beta_slices=1)
    u_f_sl_p = br1_sl_p["uBound"] + br2_sl_p["uBound"]
    br1_2d = build_branch_2d_poly_cert([anchors["mid_p10"]], bl, bh, wa_m, wb_m, Q(17, 20), u_den=10**4, max_depth=0)
    br2_2d = build_branch_2d_poly_cert([anchors["mid_p10"]], bl, bh, wb_m, wa_m, Q(17, 20), u_den=10**4, max_depth=0)
    u_f_2d = br1_2d["uBound"] + br2_2d["uBound"]
    # Universal sliced f-channel on low_s8 (Sqrt8)!
    wa_l, wb_l = (1 - r_low) / 4, (1 + r_low) / 4
    br1_sl = build_branch_sliced_cert([], [anchors["low_s8"]], bl, bh, wa_l, wb_l, Q(19, 20), n_beta_slices=1)
    br2_sl = build_branch_sliced_cert([], [anchors["low_s8"]], bl, bh, wb_l, wa_l, Q(19, 20), n_beta_slices=1)
    u_f_sl = br1_sl["uBound"] + br2_sl["uBound"]
    # Single-func u-channel on low_s8 (Sqrt8) and high_p10 (Poly10)
    c_u_low = build_u1d_env_cert([], [anchors["low_s8"]], (1 - bl) / 2, Q(17, 20))
    c_v_hi = build_u1d_env_cert([anchors["high_p10"]], [], (1 + bh) / 2, Q(99, 100))
    cert_build_sec = time.time() - t_b0
    print(f"Built all 8 exact integer SOSChannelEval certificates in {cert_build_sec:.2f}s!", flush=True)

    # Emit sharded live Lean `decide +kernel` files (matching production Claim4 sharding!)
    env = os.environ.copy()
    env["PATH"] = f"{Path.home() / '.elan' / 'bin'}:{env.get('PATH', '')}"
    env["LEAN_NUM_THREADS"] = "2"

    timings: dict[str, dict] = {}

    def run_lean_file(tag: str, fname: str, content: str):
        lp = scratch_dir / fname
        lp.write_text(content)
        t0 = time.time()
        pr = subprocess.run(
            ["lake", "env", "lean", str(lp)],
            cwd=str(ROOT), env=env, capture_output=True, text=True,
        )
        dt = time.time() - t0
        kb = round(len(content) / 1024.0, 1)
        print(f"  [Lean decide+kernel] {tag:18s}: rc={pr.returncode}, {dt:6.2f}s, {kb:6.1f} KB", flush=True)
        for ln in pr.stdout.splitlines():
            if "type checking took" in ln or "error:" in ln:
                print(f"    {ln}", flush=True)
        assert pr.returncode == 0, f"Lean check FAILED for {tag}:\n{pr.stdout}\n{pr.stderr}"
        timings[tag] = {"sec": round(dt, 2), "kb": kb, "stdout": pr.stdout}

    # 1) Live 4D anchor kernel verification (sharded 1 anchor per file!)
    for key, def_nm, chk_fn, hb in [
        ("low_s8",   "ancLowS8",   "checkSqrtSOSCertKron", "set_option maxHeartbeats 600000 in\n"),
        ("mid_p10",  "ancMidP10",  "checkPolySOSCertKron", ""),
        ("high_p10", "ancHighP10", "checkPolySOSCertKron", ""),
    ]:
        imp = "import YuQ9.Ell.PolySOSEval" if anchors[key]["kind"] == "poly" else "import YuQ9.Ell.SqrtIdealSOSEval"
        opn = "open YuQ9.Ell.PolySOSEval" if anchors[key]["kind"] == "poly" else "open YuQ9.Ell.PolySOSEval YuQ9.Ell.SqrtIdealSOSEval"
        code = (
            f"{imp}\n{opn}\n\n{emit_anchor_def_lean(anchors[key], def_nm)}\n\n"
            f"{hb}set_option profiler true in\n"
            f"theorem check_{key} : {chk_fn} {def_nm} = true := by decide +kernel\n"
        )
        run_lean_file(f"anchor_{key}", f"f1_bench_{key}.lean", code)

    # 2) Live 5-channel `SOSChannelEval` kernel verification (using exact pTerms of the certified anchors!)
    def pterms_stub(res: dict, def_nm: str) -> str:
        ty = "PolySOSCertKron" if res["kind"] == "poly" else "SqrtSOSCertKron"
        return (
            f"def {def_nm} : {ty} := {{ deg := {res['deg']}, bits := 1, rNum := {res['r_q'].numerator}, "
            f"rDen := {res['r_q'].denominator}, pDen := {res['p_den']}, lhsScale := 1, "
            f"pTerms := {res['p_terms']}, blocks := [] }}"
        )

    chan_hdr = "\n".join([
        "import YuQ9.Ell.SOSChannelEval",
        "open YuQ9.Ell.PolySOSEval YuQ9.Ell.SqrtIdealSOSEval YuQ9.Ell.SOSChannelEval",
        pterms_stub(anchors["low_s8"], "ancLowS8"),
        pterms_stub(anchors["mid_p10"], "ancMidP10"),
        pterms_stub(anchors["high_p10"], "ancHighP10"),
    ])
    chan_cases = [
        ("chB_P10",       f"private def cc : ChannelCert := {fmt_channel_cert_lean('b', c_b)}\nset_option profiler true in\ntheorem ok : checkChannelCert [ancMidP10] [] {fmt_qval(r_mid)} {fmt_qval(bl)} {fmt_qval(bh)} {fmt_qval(Q(1,5))} {fmt_qval(c_b['uBound'])} cc = true := by decide +kernel\n"),
        ("chOneSubB_P10", f"private def cc : ChannelCert := {fmt_channel_cert_lean('1-b', c_1mb)}\nset_option profiler true in\ntheorem ok : checkChannelCert [ancMidP10] [] {fmt_qval(r_mid)} {fmt_qval(bl)} {fmt_qval(bh)} {fmt_qval(Q(17,20))} {fmt_qval(c_1mb['uBound'])} cc = true := by decide +kernel\n"),
        ("chU_P10",       f"private def cc : ChannelCert := {fmt_channel_cert_lean('u', c_u)}\nset_option profiler true in\ntheorem ok : checkChannelCert [ancMidP10] [] {fmt_qval(r_mid)} {fmt_qval(bl)} {fmt_qval(bh)} {fmt_qval(Q(17,20))} {fmt_qval(c_u['uBound'])} cc = true := by decide +kernel\n"),
        ("chV_P10",       f"private def cc : ChannelCert := {fmt_channel_cert_lean('v', c_v)}\nset_option profiler true in\ntheorem ok : checkChannelCert [ancMidP10] [] {fmt_qval(r_mid)} {fmt_qval(bl)} {fmt_qval(bh)} {fmt_qval(Q(19,20))} {fmt_qval(c_v['uBound'])} cc = true := by decide +kernel\n"),
        ("chF_sliced_P10",f"private def cc : ChannelCert := {fmt_channel_cert_lean('f', {'f_kind': 'sep', 'br1': br1_sl_p, 'br2': br2_sl_p, 'uBound': u_f_sl_p})}\nset_option profiler true in\ntheorem ok : checkChannelCert [ancMidP10] [] {fmt_qval(r_mid)} {fmt_qval(bl)} {fmt_qval(bh)} {fmt_qval(Q(19,20))} {fmt_qval(u_f_sl_p)} cc = true := by decide +kernel\n"),
        ("chF_poly2D_P10",f"private def cc : ChannelCert := {fmt_channel_cert_lean('f', {'f_kind': 'sep', 'br1': br1_2d, 'br2': br2_2d, 'uBound': u_f_2d})}\nset_option profiler true in\ntheorem ok : checkChannelCert [ancMidP10] [] {fmt_qval(r_mid)} {fmt_qval(bl)} {fmt_qval(bh)} {fmt_qval(Q(17,20))} {fmt_qval(u_f_2d)} cc = true := by decide +kernel\n"),
        ("chF_sliced_S8", f"private def cc : ChannelCert := {fmt_channel_cert_lean('f', {'f_kind': 'sep', 'br1': br1_sl, 'br2': br2_sl, 'uBound': u_f_sl})}\nset_option profiler true in\ntheorem ok : checkChannelCert [] [ancLowS8] {fmt_qval(r_low)} {fmt_qval(bl)} {fmt_qval(bh)} {fmt_qval(Q(19,20))} {fmt_qval(u_f_sl)} cc = true := by decide +kernel\n"),
        ("chU_S8",        f"private def cc : ChannelCert := {fmt_channel_cert_lean('u', c_u_low)}\nset_option profiler true in\ntheorem ok : checkChannelCert [] [ancLowS8] {fmt_qval(r_low)} {fmt_qval(bl)} {fmt_qval(bh)} {fmt_qval(Q(17,20))} {fmt_qval(c_u_low['uBound'])} cc = true := by decide +kernel\n"),
        ("chV_hiP10",     f"private def cc : ChannelCert := {fmt_channel_cert_lean('v', c_v_hi)}\nset_option profiler true in\ntheorem ok : checkChannelCert [ancHighP10] [] {fmt_qval(r_hi)} {fmt_qval(bl)} {fmt_qval(bh)} {fmt_qval(Q(99,100))} {fmt_qval(c_v_hi['uBound'])} cc = true := by decide +kernel\n"),
    ]
    for cname, cbody in chan_cases:
        run_lean_file(cname, f"f1_bench_{cname}.lean", chan_hdr + "\n" + cbody)

    (scratch_dir / "f1_live_lean_timings.json").write_text(json.dumps(timings, indent=2))
    print(f"Saved exact live Lean timings to {scratch_dir / 'f1_live_lean_timings.json'}!", flush=True)
    return timings


def main():
    ap = argparse.ArgumentParser(description="Track F1 Interior 4D SOS Anchor & Channel Certificate Generator")
    ap.add_argument("--lean-bench", action="store_true", help="Run end-to-end 3-anchor + 5-channel live Lean decide+kernel benchmark")
    ap.add_argument("--scratch-dir", type=Path, default=Path("/tmp/yu_q9_f1_bench"), help="Scratch directory for benchmark artifacts")
    args = ap.parse_args()
    if args.lean_bench:
        run_live_lean_benchmark(args.scratch_dir)
    else:
        ap.print_help()


if __name__ == "__main__":
    main()
