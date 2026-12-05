#!/usr/bin/env python3
# Copyright 2026 Google LLC
# Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
"""Complete reproducible generator for Track C7 (Claim 4 Scalar Bands [3/20, 1/4] & [42/100, 99/100]).

Generates pure-Init Lean 4 data modules evaluated by `decide +kernel`:
  - `YuQ9/Exterior/Claim4ScalarDataLow.lean`       ([3/20, 1/4], 10 pure-poly boxes)
  - `YuQ9/Exterior/Claim4ScalarDataHighPure.lean`  ([17/25, 99/100], 45 pure-poly boxes)
  - `YuQ9/Exterior/Claim4ScalarDataA0..AN.lean`    (exact 4D Kronecker PolySOS / SqrtIdealSOS anchors + 1D U1D certs)
  - `YuQ9/Exterior/Claim4ScalarDataHighLor.lean`   ([21/50, 17/25], Lorenz-cut Claim4BoxCert band)

All mathematical constructions use exact `fractions.Fraction`, `flint.fmpq_mat` exact linear solves,
and exact integer 1D de Casteljau Bernstein `BTree` certification matching `PolySOSEval`,
`SqrtIdealSOSEval`, and `Claim4ScalarEval` verbatim.
"""
from __future__ import annotations

import argparse
import concurrent.futures
import json
import math
import os
import pickle
import sys
import time
from fractions import Fraction as Q
from pathlib import Path

import cvxpy as cp
import numpy as np
import scipy.linalg as la
import scipy.sparse as sp
from flint import fmpq, fmpq_mat
from scipy.optimize import linprog

ROOT = Path(__file__).resolve().parent.parent
GEN_DIR = ROOT / "generators"
EXT_DIR = ROOT / "YuQ9" / "Exterior"
CERTS_JSON = ROOT / "refs" / "q9_audit_bundle" / "exterior_q9_certs.json"
CACHE_DIR = Path(__file__).resolve().parent.parent / "scratch" / "claim4_anchors_cache"

sys.path.insert(0, str(GEN_DIR))
import anchor4d_legendre_sos as LEG
import anchor4d_sqrt_sos as SQ


# ---------------------------------------------------------------------------
# 1. Exact 1D Integer Polynomial & de Casteljau Bernstein BTree Engine
# ---------------------------------------------------------------------------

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


def build_btree(b: list[int], max_depth: int = 24) -> str | None:
    if all(x >= 0 for x in b):
        return ".leaf"
    if max_depth == 0:
        return None
    L = build_btree(dc_left(b), max_depth - 1)
    if L is None:
        return None
    R = build_btree(dc_right(b), max_depth - 1)
    if R is None:
        return None
    return f"(.split {L} {R})"


def f9_float(u):
    u2 = u * u
    return 36 * u2 + 126 * u2 * u2 + 84 * (u2 ** 3) + 9 * (u2 ** 4)


def f9_q(t: Q) -> Q:
    t2 = t * t
    return t2 * (36 + t2 * (126 + t2 * (84 + 9 * t2)))


def r2_one_sub_r_max_q(rl: Q, rh: Q) -> Q:
    m0 = max(rl * rl * (1 - rl), rh * rh * (1 - rh))
    if rl <= Q(2, 3) <= rh:
        return max(m0, Q(4, 27))
    return m0


def fmt_qrat(q: Q) -> str:
    return f"⟨{q.numerator}, {q.denominator}⟩"


# ---------------------------------------------------------------------------
# 2. Exact Claim 4 LP Solver & Exact Box Certificate Builder
# ---------------------------------------------------------------------------

def solve_claim4_lp(rl: float, rh: float, taus: list[float], u_bounds: list[float]):
    W = 0.4
    E2 = W * rh**2 + (1 - W) * rh**4
    r2m = max(rl**2 * (1 - rl), rh**2 * (1 - rh), (4 / 27 if rl <= 2 / 3 <= rh else 0.0))
    Ediff = W * r2m
    pts = [np.linspace(0, 1, 2001)]
    for t in taus:
        k = 2 * t - 1
        if 0 <= k <= 1:
            pts.append(np.array([k]))
    u_grid = np.unique(np.concatenate(pts))
    c = np.array([1.0, E2, Ediff] + list(u_bounds))
    A = np.zeros((len(u_grid), 3 + len(taus)))
    A[:, 0] = -1.0
    A[:, 1] = -(u_grid**2)
    A[:, 2] = -(u_grid**2 - rh**2 * u_grid)
    for j, t in enumerate(taus):
        A[:, 3 + j] = -0.5 * np.maximum(0.5 * (1 + u_grid) - t, 0.0)
    b = -f9_float(u_grid)
    bounds = [(None, None), (0, None), (0, None)] + [(0, None)] * len(taus)
    res = linprog(c, A_ub=A, b_ub=b, bounds=bounds, method="highs")
    assert res.success, f"LP failed on [{rl}, {rh}]: {res.message}"
    return float(res.fun - f9_float(rl)), res.x


def eval_claim4_expect_gap_q(
    rl: Q, rh: Q, nu: Q, cU2: Q, cDiff: Q, cU4: Q, cU6: Q, lorenz: list[tuple[Q, Q, Q]]
) -> Q:
    rh2 = rh * rh
    rh4 = rh2 * rh2
    s2 = Q(2, 5) * rh2 + Q(3, 5) * rh4
    diff_rhs = cDiff * Q(2, 5) * r2_one_sub_r_max_q(rl, rh)
    s2_4 = Q(6, 5) * rh2 + Q(27, 5) * rh4
    u4_rhs = cU4 * s2_4 * s2_4
    s2_6 = Q(2, 1) * rh2 + Q(15, 1) * rh4
    u6_rhs = cU6 * (s2_6 ** 3)
    lor_rhs = sum((w * ub for (_, w, ub) in lorenz), Q(0))
    return nu + cU2 * s2 + diff_rhs + u4_rhs + u6_rhs + lor_rhs - f9_q(rl)


def build_box_segs_q(
    rh: Q, nu: Q, cU2: Q, cDiff: Q, cU4: Q, cU6: Q, lorenz: list[tuple[Q, Q, Q]], max_depth: int = 22
) -> list[tuple[int, int, int, str]] | None:
    """Build exact SegCert list matching Claim4ScalarEval.checkSeg verbatim."""
    knots = sorted({2 * tau - 1 for (tau, _, _) in lorenz})
    pts = [Q(0)] + [k for k in knots if Q(0) < k < Q(1)] + [Q(1)]
    segs = []
    for idx in range(len(pts) - 1):
        ua, ub = pts[idx], pts[idx + 1]
        seg_den = math.lcm(ua.denominator, ub.denominator)
        ua_num = int(ua * seg_den)
        ub_num = int(ub * seg_den)
        lor0, lor1 = Q(0), Q(0)
        for (tau, w, _) in lorenz:
            knot = 2 * tau - 1
            if knot <= ua:
                lor0 += w * Q(1, 4) * (1 - 2 * tau)
                lor1 += w * Q(1, 4)
            else:
                assert ub <= knot, f"Knot {knot} strictly inside ({ua}, {ub})"
        p0 = nu + lor0
        p1 = lor1 - cDiff * rh * rh
        p2 = cU2 + cDiff - 36
        p4 = cU4 - 126
        p6 = cU6 - 84
        p8 = Q(-9)
        qs = [p0, p1, p2, p4, p6, p8]
        D = 1
        for q in qs:
            D = math.lcm(D, q.denominator)
        poly = [
            int(p0 * D), int(p1 * D), int(p2 * D), 0,
            int(p4 * D), 0, int(p6 * D), 0, int(p8 * D),
        ]
        sub = poly_sub_affine(ua_num, ub_num - ua_num, seg_den, poly)
        bern = mon_to_bern(sub)
        tree = build_btree(bern, max_depth=max_depth)
        if tree is None:
            return None
        segs.append((ua_num, ub_num, seg_den, tree))
    return segs


def make_box_from_lp(
    rl: Q, rh: Q, lorenz_spec: list[tuple[Q, Q]], round_den: int = 10000
) -> dict:
    """Solve Claim 4 LP on [rl, rh] with Lorenz cuts [(tau_q, uBound_q), ...], round to exact QRat,
    bump nu slightly if needed so BTree certifies easily with gap < 0!"""
    taus_q = [t for (t, _) in lorenz_spec]
    ubs_q = [u for (_, u) in lorenz_spec]
    gap_f, x = solve_claim4_lp(float(rl), float(rh), [float(t) for t in taus_q], [float(u) for u in ubs_q])
    assert gap_f < -1e-4, f"LP gap not negative on [{rl}, {rh}]: {gap_f:+.4f}"

    def r_q(val: float, nonneg: bool = True) -> Q:
        n = int(round(val * round_den))
        if nonneg and n < 0:
            n = 0
        return Q(n, round_den)

    nu = r_q(float(x[0]), nonneg=False)
    cU2 = r_q(float(x[1]), nonneg=True)
    cDiff = r_q(float(x[2]), nonneg=True)
    lorenz = []
    for j, (tau_q, ub_q) in enumerate(lorenz_spec):
        wj = r_q(float(x[3 + j]), nonneg=True)
        if wj > 0:
            lorenz.append((tau_q, wj, ub_q))

    # Try small nu bumps so the rounded polynomial is strictly positive on [0, 1] with tiny BTree
    for bump_num in [1, 2, 5, 10, 20, 50, 100, 250, 500, 1000]:
        nu_try = nu + Q(bump_num, round_den)
        gap_q = eval_claim4_expect_gap_q(rl, rh, nu_try, cU2, cDiff, Q(0), Q(0), lorenz)
        if gap_q >= 0:
            continue
        segs = build_box_segs_q(rh, nu_try, cU2, cDiff, Q(0), Q(0), lorenz, max_depth=16)
        if segs is not None:
            return {
                "rLo": rl, "rHi": rh, "nu": nu_try, "cU2": cU2, "cDiff": cDiff,
                "cU4": Q(0), "cU6": Q(0), "lorenz": lorenz, "segs": segs,
                "gap": float(gap_q),
            }
    raise RuntimeError(f"Failed to build exact BTree box on [{rl}, {rh}] (LP gap={gap_f:+.4f})")


def fmt_box_lean(bx: dict) -> str:
    lor_str = ", ".join(
        f"⟨{fmt_qrat(t)}, {fmt_qrat(w)}, {fmt_qrat(ub)}⟩" for (t, w, ub) in bx["lorenz"]
    )
    seg_str = ", ".join(
        f"⟨{ua}, {ub}, {den}, {tr}⟩" for (ua, ub, den, tr) in bx["segs"]
    )
    return (
        "{\n"
        f"  rLo := {fmt_qrat(bx['rLo'])}\n"
        f"  rHi := {fmt_qrat(bx['rHi'])}\n"
        f"  nu := {fmt_qrat(bx['nu'])}\n"
        f"  cU2 := {fmt_qrat(bx['cU2'])}\n"
        f"  cDiff := {fmt_qrat(bx['cDiff'])}\n"
        f"  cU4 := {fmt_qrat(bx['cU4'])}\n"
        f"  cU6 := {fmt_qrat(bx['cU6'])}\n"
        f"  lorenz := [{lor_str}]\n"
        f"  segs := [{seg_str}]\n"
        "}"
    )


# ---------------------------------------------------------------------------
# 3. Part A: Pure-Polynomial Bands (Low [3/20, 1/4] & HighPure [17/25, 99/100])
# ---------------------------------------------------------------------------

def generate_pure_bands():
    data = json.loads(CERTS_JSON.read_text())

    # 3a. Low band [3/20, 1/4] (10 exact boxes from exterior_q9_certs.json)
    low_boxes = []
    for i, b in enumerate(data["small_w1_low_boxes"]):
        rl, rh = Q(b["R"][0]), Q(b["R"][1])
        nu, cU2, cDiff = Q(b["nu"]), Q(b["c_u2"]), Q(b["c_diff"])
        cU4 = Q(0)
        cU6 = Q(0)
        for pw in b["powers"]:
            if pw["m"] == 4:
                cU4 = Q(pw["w"])
            elif pw["m"] == 6:
                cU6 = Q(pw["w"])
        gap_q = eval_claim4_expect_gap_q(rl, rh, nu, cU2, cDiff, cU4, cU6, [])
        assert gap_q < 0, f"Low box {i} gap >= 0: {float(gap_q)}"
        segs = build_box_segs_q(rh, nu, cU2, cDiff, cU4, cU6, [], max_depth=22)
        assert segs is not None, f"Low box {i} BTree failed!"
        low_boxes.append({
            "rLo": rl, "rHi": rh, "nu": nu, "cU2": cU2, "cDiff": cDiff,
            "cU4": cU4, "cU6": cU6, "lorenz": [], "segs": segs, "gap": float(gap_q),
        })

    out_low = [
        "import YuQ9.Exterior.Claim4ScalarEval",
        "",
        "namespace YuQ9.Exterior.Claim4ScalarDataLow",
        "",
        "open YuQ9.Ell.PolySOSEval YuQ9.Exterior.Claim4ScalarEval",
        "",
    ]
    for i, bx in enumerate(low_boxes):
        out_low.append(f"private def lowBx{i} : Claim4BoxCert := {fmt_box_lean(bx)}\n")
    out_low.append(
        "def lowBandBoxes : List Claim4BoxCert :=\n  ["
        + ", ".join(f"lowBx{i}" for i in range(len(low_boxes)))
        + "]\n"
    )
    out_low.append(
        "theorem lowBand_ok : checkClaim4Band ⟨3, 20⟩ ⟨1, 4⟩ lowBandBoxes = true := by decide +kernel\n"
    )
    out_low.append("end YuQ9.Exterior.Claim4ScalarDataLow\n")
    p_low = EXT_DIR / "Claim4ScalarDataLow.lean"
    p_low.write_text("\n".join(out_low))
    print(f"Wrote {p_low} ({len(low_boxes)} boxes, max gap={max(b['gap'] for b in low_boxes):+.4f})")

    # 3b. High pure-poly band [17/25, 99/100]
    # [17/25, 7/10]: step 1/250 (0.004) -> 5 boxes
    # [7/10, 1293/1600]: step ~0.008 -> 14 boxes
    # [1293/1600, 99/100]: exact 26 boxes H26..H51 from exterior_q9_certs.json
    grid_extra = [Q(17, 25) + k * Q(1, 250) for k in range(6)]  # 0.680 .. 0.700
    cur = Q(7, 10)
    target = Q(1293, 1600)
    while cur + Q(1, 125) < target - Q(1, 500):
        cur = cur + Q(1, 125)
        grid_extra.append(cur)
    grid_extra.append(target)

    high_pure = []
    for k in range(len(grid_extra) - 1):
        rl, rh = grid_extra[k], grid_extra[k + 1]
        bx = make_box_from_lp(rl, rh, [], round_den=10000)
        high_pure.append(bx)

    for i in range(26, len(data["small_w1_high_boxes"])):
        b = data["small_w1_high_boxes"][i]
        assert len(b["lorenz"]) == 0
        rl, rh = Q(b["R"][0]), Q(b["R"][1])
        nu, cU2, cDiff = Q(b["nu"]), Q(b["c_u2"]), Q(b["c_diff"])
        gap_q = eval_claim4_expect_gap_q(rl, rh, nu, cU2, cDiff, Q(0), Q(0), [])
        assert gap_q < 0, f"High pure box H{i} gap >= 0"
        segs = build_box_segs_q(rh, nu, cU2, cDiff, Q(0), Q(0), [], max_depth=22)
        assert segs is not None, f"High pure box H{i} BTree failed!"
        high_pure.append({
            "rLo": rl, "rHi": rh, "nu": nu, "cU2": cU2, "cDiff": cDiff,
            "cU4": Q(0), "cU6": Q(0), "lorenz": [], "segs": segs, "gap": float(gap_q),
        })

    out_hp = [
        "import YuQ9.Exterior.Claim4ScalarEval",
        "",
        "namespace YuQ9.Exterior.Claim4ScalarDataHighPure",
        "",
        "open YuQ9.Ell.PolySOSEval YuQ9.Exterior.Claim4ScalarEval",
        "",
    ]
    for i, bx in enumerate(high_pure):
        out_hp.append(f"private def hpBx{i} : Claim4BoxCert := {fmt_box_lean(bx)}\n")
    out_hp.append(
        "def highPureBoxes : List Claim4BoxCert :=\n  ["
        + ", ".join(f"hpBx{i}" for i in range(len(high_pure)))
        + "]\n"
    )
    out_hp.append(
        "theorem highPure_ok : checkClaim4Band ⟨17, 25⟩ ⟨99, 100⟩ highPureBoxes = true := by decide +kernel\n"
    )
    out_hp.append("end YuQ9.Exterior.Claim4ScalarDataHighPure\n")
    p_hp = EXT_DIR / "Claim4ScalarDataHighPure.lean"
    p_hp.write_text("\n".join(out_hp))
    print(f"Wrote {p_hp} ({len(high_pure)} boxes, max gap={max(b['gap'] for b in high_pure):+.4f})")


# ---------------------------------------------------------------------------
# 4. Exact 4D SOS Cone Builders (`PolySOS` and `SqrtIdealSOS`)
# ---------------------------------------------------------------------------

POLY_BLOCK_LIN4 = {
    "s0_0": [],
    "s0_1": [],
    "wx": [".xpH", ".xmH"],
    "uxp_0": [".xpH", ".xpNH"],
    "uxp_1": [".xpH", ".xpNH"],
    "uxm_0": [".xmH", ".xmNH"],
    "uxm_1": [".xmH", ".xmNH"],
    "wy": [".ypK", ".ymK"],
    "uyp_0": [".ypK", ".ypNK"],
    "uyp_1": [".ypK", ".ypNK"],
    "uym_0": [".ymK", ".ymNK"],
    "uym_1": [".ymK", ".ymNK"],
}


def poly_basis_hk(d_max: int) -> list[tuple[int, int, int, int]]:
    out = []
    for tot in range(1, d_max + 1):
        for iH in range(tot + 1):
            for iK in range(tot - iH + 1):
                if iH + iK == 0:
                    continue
                rem = tot - iH - iK
                for ix in range(rem + 1):
                    out.append((ix, rem - ix, iH, iK))
    return out


def build_exact_poly_cone(r_q: Q, deg: int) -> dict:
    D = deg // 2
    p_mons = [(i, j) for tot in range(deg + 1) for i in range(tot + 1) for j in [tot - i]]
    all_mons = sorted({
        (ix, iy, iH, iK)
        for ix in range(deg + 1)
        for iy in range(deg + 1 - ix)
        for iH in range(deg + 1 - ix - iy)
        for iK in range(deg + 1 - ix - iy - iH)
        if ((iH + iK) % 2 == 0) and (iH + iK >= 2)
    })
    mon_idx = {m: k for k, m in enumerate(all_mons)}
    n_eq, n_p = len(all_mons), len(p_mons)

    M_delta_q = [[Q(0)] * n_p for _ in range(n_eq)]
    for col, (i, j) in enumerate(p_mons):
        for p in range(i + 1):
            for q in range(j + 1):
                if p == 0 and q == 0:
                    continue
                if p % 2 == 0 and q % 2 == 0:
                    w = Q(math.comb(i, p) * math.comb(j, q))
                elif p % 2 == 1 and q % 2 == 1:
                    w = r_q * math.comb(i, p) * math.comb(j, q)
                else:
                    continue
                M_delta_q[mon_idx[(i - p, j - q, p, q)]][col] = w

    def mul_int_poly(a: dict, b: dict) -> dict:
        out = {}
        for m1, c1 in a.items():
            for m2, c2 in b.items():
                k = (m1[0] + m2[0], m1[1] + m2[1], m1[2] + m2[2], m1[3] + m2[3])
                out[k] = out.get(k, 0) + c1 * c2
        return {k: v for k, v in out.items() if v != 0}

    L1 = {(0, 0, 0, 0): 1, (1, 0, 0, 0): 1, (0, 0, 1, 0): 1}
    L2 = {(0, 0, 0, 0): 1, (1, 0, 0, 0): -1, (0, 0, 1, 0): -1}
    L3 = {(0, 0, 0, 0): 1, (1, 0, 0, 0): 1, (0, 0, 1, 0): -1}
    L4 = {(0, 0, 0, 0): 1, (1, 0, 0, 0): -1, (0, 0, 1, 0): 1}
    L5 = {(0, 0, 0, 0): 1, (0, 1, 0, 0): 1, (0, 0, 0, 1): 1}
    L6 = {(0, 0, 0, 0): 1, (0, 1, 0, 0): -1, (0, 0, 0, 1): -1}
    L7 = {(0, 0, 0, 0): 1, (0, 1, 0, 0): 1, (0, 0, 0, 1): -1}
    L8 = {(0, 0, 0, 0): 1, (0, 1, 0, 0): -1, (0, 0, 0, 1): 1}

    b0 = poly_basis_hk(D)
    b1 = poly_basis_hk(D - 1)
    mults = []
    for phk in (0, 1):
        blk = [e for e in b0 if ((e[2] + e[3]) & 1) == phk]
        if blk:
            mults.append((f"s0_{phk}", {(0, 0, 0, 0): 1}, blk))
    mults.append(("wx", mul_int_poly(L1, L2), b1))
    for phk in (0, 1):
        blk = [e for e in b1 if ((e[2] + e[3]) & 1) == phk]
        if blk:
            mults.append((f"uxp_{phk}", mul_int_poly(L1, L3), blk))
            mults.append((f"uxm_{phk}", mul_int_poly(L2, L4), blk))
    mults.append(("wy", mul_int_poly(L5, L6), b1))
    for phk in (0, 1):
        blk = [e for e in b1 if ((e[2] + e[3]) & 1) == phk]
        if blk:
            mults.append((f"uyp_{phk}", mul_int_poly(L5, L7), blk))
            mults.append((f"uym_{phk}", mul_int_poly(L6, L8), blk))

    A_blocks = []
    for name, m_poly, basis in mults:
        m = len(basis)
        rows, cols, vals = [], [], []
        for i1, e1 in enumerate(basis):
            for i2, e2 in enumerate(basis):
                col = i1 * m + i2
                bx, by, bH, bK = e1[0] + e2[0], e1[1] + e2[1], e1[2] + e2[2], e1[3] + e2[3]
                for (mx, my, mH, mK), mc in m_poly.items():
                    if ((bH + mH + bK + mK) & 1) == 0:
                        k = mon_idx.get((bx + mx, by + my, bH + mH, bK + mK))
                        if k is not None:
                            rows.append(k)
                            cols.append(col)
                            vals.append(mc)
        A_blocks.append((name, basis, m, sp.csc_matrix((vals, (rows, cols)), shape=(n_eq, m * m), dtype=np.float64)))

    M_delta_f = np.array([[float(v) for v in row] for row in M_delta_q], dtype=np.float64)
    corners_xy = [(-1.0, -1.0), (-1.0, 1.0), (1.0, -1.0), (1.0, 1.0)]
    C_corners = np.array([[(cx**i) * (cy**j) for (i, j) in p_mons] for (cx, cy) in corners_xy])
    return {
        "r_q": r_q, "deg": deg, "p_mons": p_mons, "all_mons": all_mons,
        "M_delta_q": M_delta_q, "M_delta_f": M_delta_f,
        "A_blocks": A_blocks, "C_corners": C_corners,
    }


def _reduce_w_mon(su: int, du: int, sv: int, dv: int, wu: int, wv: int) -> dict:
    cur = {(su, du, sv, dv, wu, wv): 1}
    while any(m[4] >= 2 for m in cur):
        nxt = {}
        for (a, b, c, d, e, f), val in cur.items():
            if e >= 2:
                k1 = (a, b + 2, c, d, e - 2, f)
                k2 = (a + 1, b, c, d, e - 1, f)
                nxt[k1] = nxt.get(k1, 0) + val
                nxt[k2] = nxt.get(k2, 0) - 2 * val
            else:
                nxt[(a, b, c, d, e, f)] = nxt.get((a, b, c, d, e, f), 0) + val
        cur = {k: v for k, v in nxt.items() if v != 0}
    while any(m[5] >= 2 for m in cur):
        nxt = {}
        for (a, b, c, d, e, f), val in cur.items():
            if f >= 2:
                k1 = (a, b, c, d + 2, e, f - 2)
                k2 = (a, b, c + 1, d, e, f - 1)
                nxt[k1] = nxt.get(k1, 0) + val
                nxt[k2] = nxt.get(k2, 0) - 2 * val
            else:
                nxt[(a, b, c, d, e, f)] = nxt.get((a, b, c, d, e, f), 0) + val
        cur = {k: v for k, v in nxt.items() if v != 0}
    return cur


def _w_poly_mul(p: dict, q: dict) -> dict:
    out = {}
    for m1, c1 in p.items():
        for m2, c2 in q.items():
            red = _reduce_w_mon(m1[0] + m2[0], m1[1] + m2[1], m1[2] + m2[2],
                                m1[3] + m2[3], m1[4] + m2[4], m1[5] + m2[5])
            for mk, mv in red.items():
                out[mk] = out.get(mk, 0) + c1 * c2 * mv
    return {k: v for k, v in out.items() if v != 0}


def _w_poly_pow(p: dict, n: int) -> dict:
    res = {(0, 0, 0, 0, 0, 0): 1}
    for _ in range(n):
        res = _w_poly_mul(res, p)
    return res


def _w_poly_add(acc: dict, p: dict, scale: Q) -> dict:
    for m, c in p.items():
        nv = acc.get(m, Q(0)) + scale * c
        if nv == 0:
            acc.pop(m, None)
        else:
            acc[m] = nv
    return acc


def _w_basis(d_max: int, vanish_only: bool) -> list[tuple[int, int, int, int, int, int]]:
    out = []
    for tot in range(d_max + 1):
        for wu in (0, 1):
            for wv in (0, 1):
                if wu + wv > tot:
                    continue
                rem = tot - wu - wv
                for su in range(rem + 1):
                    for du in range(rem - su + 1):
                        for sv in range(rem - su - du + 1):
                            dv = rem - su - du - sv
                            if vanish_only and (du == 0 and dv == 0 and wu == 0 and wv == 0):
                                continue
                            out.append((su, du, sv, dv, wu, wv))
    return out


def build_exact_sqrt_cone(r_q: Q, deg: int = 8) -> dict:
    """Exact 38-block W-cone with invariant vanishing wu/wv quadratic multipliers."""
    assert deg % 2 == 0
    p_mons = [(i, j) for tot in range(deg + 1) for i in range(tot + 1) for j in [tot - i]]
    n_p = len(p_mons)

    all_van = sorted(m for m in _w_basis(deg, True) if (m[1] + m[3]) % 2 == 0)
    mon_idx = {m: k for k, m in enumerate(all_van)}
    n_eq = len(all_van)

    up_pows = [_w_poly_pow({(1, 0, 0, 0, 0, 0): 1, (0, 1, 0, 0, 0, 0): 1}, i) for i in range(deg + 1)]
    um_pows = [_w_poly_pow({(1, 0, 0, 0, 0, 0): 1, (0, 1, 0, 0, 0, 0): -1}, i) for i in range(deg + 1)]
    vp_pows = [_w_poly_pow({(0, 0, 1, 0, 0, 0): 1, (0, 0, 0, 1, 0, 0): 1}, j) for j in range(deg + 1)]
    vm_pows = [_w_poly_pow({(0, 0, 1, 0, 0, 0): 1, (0, 0, 0, 1, 0, 0): -1}, j) for j in range(deg + 1)]
    u_pows = [_w_poly_pow({(1, 0, 0, 0, 0, 0): 1, (0, 0, 0, 0, 1, 0): 1}, i) for i in range(deg + 1)]
    v_pows = [_w_poly_pow({(0, 0, 1, 0, 0, 0): 1, (0, 0, 0, 0, 0, 1): 1}, j) for j in range(deg + 1)]

    w_same = (Q(1) + r_q) / 4
    w_diff = (Q(1) - r_q) / 4
    M_delta_q = [[Q(0)] * n_p for _ in range(n_eq)]
    for col, (i, j) in enumerate(p_mons):
        acc = {}
        acc = _w_poly_add(acc, _w_poly_mul(up_pows[i], vp_pows[j]), w_same)
        acc = _w_poly_add(acc, _w_poly_mul(um_pows[i], vm_pows[j]), w_same)
        acc = _w_poly_add(acc, _w_poly_mul(up_pows[i], vm_pows[j]), w_diff)
        acc = _w_poly_add(acc, _w_poly_mul(um_pows[i], vp_pows[j]), w_diff)
        acc = _w_poly_add(acc, _w_poly_mul(u_pows[i], v_pows[j]), Q(-1))
        for m, val in acc.items():
            M_delta_q[mon_idx[m]][col] = val
    M_delta_f = np.array([[float(v) for v in row] for row in M_delta_q], dtype=np.float64)

    g_wu = {(0, 0, 0, 0, 1, 0): 1}
    g_wv = {(0, 0, 0, 0, 0, 1): 1}
    g_up = {(1, 0, 0, 0, 0, 0): 1, (0, 1, 0, 0, 0, 0): 1}
    g_1mup = {(0, 0, 0, 0, 0, 0): 1, (1, 0, 0, 0, 0, 0): -1, (0, 1, 0, 0, 0, 0): -1}
    g_vp = {(0, 0, 1, 0, 0, 0): 1, (0, 0, 0, 1, 0, 0): 1}
    g_1mvp = {(0, 0, 0, 0, 0, 0): 1, (0, 0, 1, 0, 0, 0): -1, (0, 0, 0, 1, 0, 0): -1}
    g_u = {(1, 0, 0, 0, 0, 0): 1, (0, 0, 0, 0, 1, 0): 1}
    g_1mu = {(0, 0, 0, 0, 0, 0): 1, (1, 0, 0, 0, 0, 0): -1, (0, 0, 0, 0, 1, 0): -1}
    g_v = {(0, 0, 1, 0, 0, 0): 1, (0, 0, 0, 0, 0, 1): 1}
    g_1mv = {(0, 0, 0, 0, 0, 0): 1, (0, 0, 1, 0, 0, 0): -1, (0, 0, 0, 0, 0, 1): -1}
    g_upm = {(2, 0, 0, 0, 0, 0): 1, (0, 2, 0, 0, 0, 0): -1}
    g_1upm = {(0, 0, 0, 0, 0, 0): 1, (1, 0, 0, 0, 0, 0): -2, (2, 0, 0, 0, 0, 0): 1, (0, 2, 0, 0, 0, 0): -1}
    g_vpm = {(0, 0, 2, 0, 0, 0): 1, (0, 0, 0, 2, 0, 0): -1}
    g_1vpm = {(0, 0, 0, 0, 0, 0): 1, (0, 0, 1, 0, 0, 0): -2, (0, 0, 2, 0, 0, 0): 1, (0, 0, 0, 2, 0, 0): -1}

    blks = []

    def add_b(name, lin_names, mp, md, vb, sp_par):
        d_rem = (deg - md) // 2
        if d_rem < 0:
            return
        b = _w_basis(d_rem, vanish_only=vb)
        sbs = (
            [(f"{name}_0", [e for e in b if ((e[1] + e[3]) & 1) == 0]),
             (f"{name}_1", [e for e in b if ((e[1] + e[3]) & 1) == 1])]
            if sp_par else [(name, b)]
        )
        for bn, blk in sbs:
            if not blk:
                continue
            m = len(blk)
            rs, cs, vs = [], [], []
            for i1, e1 in enumerate(blk):
                for i2, e2 in enumerate(blk):
                    prod = _reduce_w_mon(
                        e1[0] + e2[0], e1[1] + e2[1], e1[2] + e2[2],
                        e1[3] + e2[3], e1[4] + e2[4], e1[5] + e2[5],
                    )
                    if mp is not None:
                        prod = _w_poly_mul(prod, mp)
                    for km, kv in prod.items():
                        if ((km[1] + km[3]) & 1) == 0:
                            rs.append(mon_idx[km])
                            cs.append(i1 * m + i2)
                            vs.append(float(kv))
            blks.append((bn, lin_names, blk, m, sp.csc_matrix((vs, (rs, cs)), shape=(n_eq, m * m))))

    # Core 38-block invariant vanishing cone
    add_b("s0", [], None, 0, True, True)
    add_b("wu", ["wu"], g_wu, 1, False, True)
    add_b("wv", ["wv"], g_wv, 1, False, True)
    add_b("up", ["up"], g_up, 1, True, False)
    add_b("1mup", ["omuP"], g_1mup, 1, True, False)
    add_b("vp", ["vp"], g_vp, 1, True, False)
    add_b("1mvp", ["omvP"], g_1mvp, 1, True, False)
    add_b("wu_wv", ["wu", "wv"], _w_poly_mul(g_wu, g_wv), 2, False, True)
    add_b("up1m", ["up", "omuP"], _w_poly_mul(g_up, g_1mup), 2, True, False)
    add_b("vp1m", ["vp", "omvP"], _w_poly_mul(g_vp, g_1mvp), 2, True, False)
    add_b("upm", ["up", "um"], g_upm, 2, True, True)
    add_b("1upm", ["omuP", "omuM"], g_1upm, 2, True, True)
    add_b("vpm", ["vp", "vm"], g_vpm, 2, True, True)
    add_b("1vpm", ["omvP", "omvM"], g_1vpm, 2, True, True)
    for nm, ln, g in [("u", "u", g_u), ("1mu", "omu", g_1mu), ("v", "v", g_v), ("1mv", "omv", g_1mv)]:
        add_b(f"wu_{nm}", ["wu", ln], _w_poly_mul(g_wu, g), 2, False, True)
        add_b(f"wv_{nm}", ["wv", ln], _w_poly_mul(g_wv, g), 2, False, True)

    corners_uv = [(0.0, 0.0), (0.0, 1.0), (1.0, 0.0), (1.0, 1.0)]
    C_corners = np.array([[(cu**i) * (cv**j) for (i, j) in p_mons] for (cu, cv) in corners_uv])
    return {
        "r_q": r_q, "deg": deg, "p_mons": p_mons, "all_van": all_van,
        "M_delta_q": M_delta_q, "M_delta_f": M_delta_f,
        "A_blocks": blks, "C_corners": C_corners,
    }


# ---------------------------------------------------------------------------
# 5. Sparse Unit-Pivot Exact `C C^T + R` Rounding (common_d ~ 55 bits!)
# ---------------------------------------------------------------------------

def pick_sparse_balanced_pivots(A_sym_i: np.ndarray, sym_meta: list) -> tuple[list[int], list[int]]:
    n_eq, n_sym = A_sym_i.shape
    P = (1 << 61) - 1
    nnz_arr = np.count_nonzero(A_sym_i, axis=0)
    l1_arr = np.sum(np.abs(A_sym_i), axis=0)

    single_by_row: dict[int, list[int]] = {}
    multi_cols: list[int] = []
    for c in range(n_sym):
        k = int(nnz_arr[c])
        if k == 0:
            continue
        elif k == 1:
            r = int(np.nonzero(A_sym_i[:, c])[0][0])
            single_by_row.setdefault(r, []).append(c)
        else:
            multi_cols.append(c)

    basis: dict[int, dict[int, int]] = {}
    col_sel: list[int] = []
    row_sel: list[int] = []
    row_load: dict[tuple[int, int], int] = {}

    for r in sorted(single_by_row.keys(), key=lambda rr: len(single_by_row[rr])):
        cands = single_by_row[r]

        def score_c(c):
            bidx, i, j = sym_meta[c]
            v = abs(int(A_sym_i[r, c]))
            if i == j:
                return (0, v, row_load.get((bidx, i), 0), c)
            return (
                1,
                max(row_load.get((bidx, i), 0), row_load.get((bidx, j), 0)),
                row_load.get((bidx, i), 0) + row_load.get((bidx, j), 0),
                v,
                c,
            )

        best_c = min(cands, key=score_c)
        bidx, i, j = sym_meta[best_c]
        row_load[(bidx, i)] = row_load.get((bidx, i), 0) + 1
        if j != i:
            row_load[(bidx, j)] = row_load.get((bidx, j), 0) + 1
        basis[r] = {r: 1}
        col_sel.append(best_c)
        row_sel.append(r)

    if len(col_sel) < n_eq:
        multi_cols.sort(
            key=lambda c: (int(nnz_arr[c]), int(l1_arr[c]), 0 if sym_meta[c][1] == sym_meta[c][2] else 1, c)
        )
        for c in multi_cols:
            col = A_sym_i[:, c]
            nz = np.nonzero(col)[0]
            vec: dict[int, int] = {}
            for r in nz:
                v = int(col[r]) % P
                if v:
                    vec[int(r)] = v
            while vec:
                hit = None
                for r in vec:
                    if r in basis:
                        hit = r
                        break
                if hit is None:
                    break
                factor = vec[hit]
                bvec = basis[hit]
                for r2, bv in bvec.items():
                    nv = (vec.get(r2, 0) - factor * bv) % P
                    if nv:
                        vec[r2] = nv
                    elif r2 in vec:
                        del vec[r2]
            if vec:
                piv_r = min(vec.keys())
                inv = pow(vec[piv_r], P - 2, P)
                basis[piv_r] = {r: (v * inv) % P for r, v in vec.items()}
                col_sel.append(c)
                row_sel.append(piv_r)
                if len(col_sel) == n_eq:
                    break

    return row_sel, col_sel


def round_fast_cct_r(
    M_delta_q, c_q, block_entries, G_vals, diag_shift: Q, scale_c: int, eig_clip: float = 1e-9
):
    n_eq = len(M_delta_q)
    n_p = len(c_q)
    rhs_eq_q = [sum(M_delta_q[r][c] * c_q[c] for c in range(n_p)) for r in range(n_eq)]
    rhs_eq_f = np.array([float(v) for v in rhs_eq_q])

    sym_cols, sym_meta, g_f, block_slices = [], [], [], []
    off = 0
    for bidx, (name, m, A_sp) in enumerate(block_entries):
        A_d = A_sp.toarray()
        Gv = 0.5 * (G_vals[bidx] + G_vals[bidx].T)
        cnt = 0
        for i in range(m):
            for j in range(i, m):
                col = A_d[:, i * m + j] if i == j else (A_d[:, i * m + j] + A_d[:, j * m + i])
                sym_cols.append(np.rint(col).astype(np.int64))
                sym_meta.append((bidx, i, j))
                g_f.append(Gv[i, j])
                cnt += 1
        block_slices.append((off, cnt))
        off += cnt
    A_sym_i = np.stack(sym_cols, axis=1)
    A_sym_f = A_sym_i.astype(np.float64)
    g_f = np.array(g_f)

    res0 = rhs_eq_f - A_sym_f @ g_f
    dg, *_ = np.linalg.lstsq(A_sym_f, res0, rcond=None)
    g_proj = g_f + dg

    C_int_mats = []
    g_base_q = []
    for bidx, (name, m, _) in enumerate(block_entries):
        st, _ = block_slices[bidx]
        Gmat = np.zeros((m, m))
        idx = st
        for i in range(m):
            for j in range(i, m):
                Gmat[i, j] = Gmat[j, i] = g_proj[idx]
                idx += 1
        Gsh = Gmat - float(diag_shift) * np.eye(m)
        w2, V2m = la.eigh(Gsh)
        keep = w2 > eig_clip
        if np.any(keep):
            C_f = V2m[:, keep] * np.sqrt(w2[keep])[None, :]
            _, R_qr = la.qr(C_f.T, mode="economic")
            C_tri = R_qr.T
            C_int = np.rint(C_tri * scale_c).astype(np.int64)
            nz_cols = [c for c in range(C_int.shape[1]) if np.any(C_int[:, c] != 0)]
            C_int = C_int[:, nz_cols]
        else:
            C_int = np.zeros((m, 0), dtype=np.int64)
        C_int_mats.append(C_int)
        CCT = (
            C_int.astype(object) @ C_int.T.astype(object)
            if C_int.shape[1] > 0
            else np.zeros((m, m), dtype=object)
        )
        sc2 = scale_c * scale_c
        for i in range(m):
            for j in range(i, m):
                val = Q(int(CCT[i, j]), sc2)
                if i == j:
                    val += diag_shift
                g_base_q.append(val)

    rem_q = list(rhs_eq_q)
    for col_idx, val_q in enumerate(g_base_q):
        if val_q == 0:
            continue
        col_i = A_sym_i[:, col_idx]
        for r in np.nonzero(col_i)[0]:
            rem_q[r] -= int(col_i[r]) * val_q

    row_sel, col_sel = pick_sparse_balanced_pivots(A_sym_i, sym_meta)
    rank = len(col_sel)
    assert rank == n_eq, f"Rank deficiency {rank} < {n_eq}"

    A_sub = fmpq_mat(rank, rank, [fmpq(int(A_sym_i[r, c])) for r in row_sel for c in col_sel])
    b_sub = fmpq_mat(rank, 1, [fmpq(rem_q[r].numerator, rem_q[r].denominator) for r in row_sel])
    x_sub = A_sub.solve(b_sub)

    R_diag_q = [[diag_shift] * m for (_, m, _) in block_entries]
    R_off_q = [[] for _ in block_entries]
    delta_full = {}
    for k_i, col_idx in enumerate(col_sel):
        xf = x_sub[k_i, 0]
        xq = Q(int(xf.p), int(xf.q))
        if xq == 0:
            continue
        delta_full[col_idx] = xq
        bidx, i, j = sym_meta[col_idx]
        if i == j:
            R_diag_q[bidx][i] += xq
        else:
            R_off_q[bidx].append((i, j, xq))

    for r in range(n_eq):
        tot = rem_q[r]
        for col_idx, xq in delta_full.items():
            a_rc = int(A_sym_i[r, col_idx])
            if a_rc != 0:
                tot -= a_rc * xq
        assert tot == 0, f"EXACT RESIDUAL NONZERO AT ROW {r}: {tot}"

    min_slack = math.inf
    for bidx, (name, m, _) in enumerate(block_entries):
        row_abs = [Q(0)] * m
        for (i, j, v) in R_off_q[bidx]:
            row_abs[i] += abs(v)
            row_abs[j] += abs(v)
        for i in range(m):
            sl = R_diag_q[bidx][i] - row_abs[i]
            min_slack = min(min_slack, float(sl))
            assert sl >= 0, f"Block {name} row {i} NOT diag dom! diag={float(R_diag_q[bidx][i]):.3e} off={float(row_abs[i]):.3e}"
    return C_int_mats, R_diag_q, R_off_q, min_slack


# ---------------------------------------------------------------------------
# 6. Exact 1D Legendre-Dual U1D Certificate Builders (`PolyU1DCert`, `SqrtU1DCert`)
# ---------------------------------------------------------------------------

def build_poly_u1d_cert(p_terms: list[tuple[int, int, int]], p_den: int, deg: int, tau_q: Q, u_est: float) -> dict:
    mu_num, mu_den = 1, 2
    x0_num = mu_den - 2 * mu_num  # = 0 for mu = 1/2
    py = [0] * (deg + 1)
    for (i, j, c) in p_terms:
        py[j] += c * (x0_num ** i) * (mu_den ** (deg - i))
    pa = poly_sub_affine(-1, 2, 1, py)
    mu_pow = mu_den ** deg
    u_den = 10**6
    base_num = math.ceil(u_est * u_den)
    for bump in [2, 5, 10, 25, 50, 100, 250]:
        u_num = base_num + bump
        q0 = mu_pow * p_den * tau_q.denominator * u_num
        q1 = -(mu_pow * p_den * (tau_q.denominator - tau_q.numerator) * u_den)
        q_poly = poly_add(poly_scale(tau_q.denominator * u_den, pa), [q0, q1])
        tree = build_btree(mon_to_bern(q_poly), max_depth=18)
        if tree is not None:
            return {
                "muNum": mu_num, "muDen": mu_den,
                "tauNum": tau_q.numerator, "tauDen": tau_q.denominator,
                "uNum": u_num, "uDen": u_den, "deg": deg, "tree": tree,
                "uQ": Q(u_num, u_den),
            }
    raise RuntimeError(f"PolyU1D failed for tau={tau_q}, u_est={u_est}")


def build_sqrt_u1d_cert(p_terms: list[tuple[int, int, int]], p_den: int, deg: int, tau_q: Q, u_est: float) -> dict:
    mu_num, mu_den = 1, 2
    c_den = 10**8
    c_lo = math.isqrt((c_den * c_den) // 2)
    c_hi = c_lo + 1
    assert c_lo * c_lo * mu_den <= (mu_den - mu_num) * c_den * c_den <= c_hi * c_hi * mu_den
    pv = [0] * (deg + 1)
    for (i, j, c) in p_terms:
        base = c_lo if c >= 0 else c_hi
        pv[j] += c * (base ** i) * (c_den ** (deg - i))
    c_pow = c_den ** deg
    u_den = 10**6
    base_num = math.ceil(u_est * u_den)
    for bump in [2, 5, 10, 25, 50, 100, 250]:
        u_num = base_num + bump
        q0 = c_pow * p_den * tau_q.denominator * u_num
        q2 = -(c_pow * p_den * (tau_q.denominator - tau_q.numerator) * u_den)
        q_poly = poly_add(poly_scale(tau_q.denominator * u_den, pv), [q0, 0, q2])
        tree = build_btree(mon_to_bern(q_poly), max_depth=18)
        if tree is not None:
            return {
                "muNum": mu_num, "muDen": mu_den,
                "cLoNum": c_lo, "cHiNum": c_hi, "cDen": c_den,
                "tauNum": tau_q.numerator, "tauDen": tau_q.denominator,
                "uNum": u_num, "uDen": u_den, "deg": deg, "tree": tree,
                "uQ": Q(u_num, u_den),
            }
    raise RuntimeError(f"SqrtU1D failed for tau={tau_q}, u_est={u_est}")


# ---------------------------------------------------------------------------
# 7. Solve & Cache One Anchor (`poly8`, `poly10`, or `sqrt8`)
# ---------------------------------------------------------------------------

# Default anchor schedule covering [21/50, 17/25] = [0.420, 0.680] with wide safety margin!
# Each tuple: (aid, kind, deg, r_q, taus, wts, lam_tr, cover_lo_q, box_step_q)
ANCHOR_SCHEDULE = [
    ("A0",  "poly", 8,  Q(17, 25),   [Q(17, 20), Q(9, 10), Q(19, 20)], [500.0, 1000.0, 1800.0], 0.02,  Q(129, 200), Q(1, 200)),  # [0.645, 0.680]
    ("A1",  "poly", 8,  Q(129, 200), [Q(17, 20), Q(9, 10), Q(19, 20)], [500.0, 1000.0, 1800.0], 0.02,  Q(124, 200), Q(1, 200)),  # [0.620, 0.645]
    ("A2",  "poly", 8,  Q(124, 200), [Q(17, 20), Q(9, 10), Q(19, 20)], [500.0, 1000.0, 1800.0], 0.02,  Q(121, 200), Q(1, 200)),  # [0.605, 0.620]
    ("A3",  "poly", 10, Q(121, 200), [Q(17, 20), Q(9, 10), Q(19, 20)], [500.0, 1000.0, 1800.0], 0.02,  Q(117, 200), Q(1, 200)),  # [0.585, 0.605]
    ("A4",  "poly", 10, Q(117, 200), [Q(17, 20), Q(9, 10), Q(19, 20)], [500.0, 1000.0, 1800.0], 0.02,  Q(114, 200), Q(1, 200)),  # [0.570, 0.585]
    ("A5",  "poly", 10, Q(114, 200), [Q(17, 20), Q(9, 10), Q(19, 20)], [500.0, 1000.0, 1800.0], 0.02,  Q(111, 200), Q(1, 200)),  # [0.555, 0.570]
    ("A6",  "sqrt", 8,  Q(111, 200), [Q(17, 20), Q(9, 10), Q(19, 20)], [650.0, 850.0, 1500.0],  0.012, Q(108, 200), Q(1, 200)),  # [0.540, 0.555]
    ("A7",  "sqrt", 8,  Q(108, 200), [Q(17, 20), Q(9, 10), Q(19, 20)], [670.0, 830.0, 1460.0],  0.015, Q(105, 200), Q(1, 400)),  # [0.525, 0.540]
    ("A8",  "sqrt", 8,  Q(105, 200), [Q(17, 20), Q(9, 10), Q(19, 20)], [690.0, 815.0, 1420.0],  0.012, Q(102, 200), Q(1, 200)),  # [0.510, 0.525]
    ("A9",  "sqrt", 8,  Q(102, 200), [Q(17, 20), Q(9, 10), Q(19, 20)], [710.0, 800.0, 1380.0],  0.012, Q(99, 200),  Q(1, 200)),  # [0.495, 0.510]
    ("A10", "sqrt", 8,  Q(99, 200),  [Q(17, 20), Q(9, 10), Q(19, 20)], [725.0, 790.0, 1330.0],  0.012, Q(96, 200),  Q(1, 400)),  # [0.480, 0.495]
    ("A11", "sqrt", 8,  Q(96, 200),  [Q(17, 20), Q(9, 10), Q(19, 20)], [740.0, 780.0, 1280.0],  0.012, Q(93, 200),  Q(1, 400)),  # [0.465, 0.480]
    ("A12", "sqrt", 8,  Q(93, 200),  [Q(17, 20), Q(9, 10), Q(19, 20)], [755.0, 773.0, 1230.0],  0.012, Q(90, 200),  Q(1, 400)),  # [0.450, 0.465]
    ("A13", "sqrt", 8,  Q(90, 200),  [Q(17, 20), Q(9, 10), Q(19, 20)], [765.0, 768.0, 1190.0],  0.012, Q(87, 200),  Q(1, 200)),  # [0.435, 0.450]
    ("A14", "sqrt", 8,  Q(87, 200),  [Q(17, 20), Q(9, 10), Q(19, 20)], [770.0, 766.0, 1175.0],  0.012, Q(21, 50),   Q(1, 200)),  # [0.420, 0.435]
]


def _adaptive_round_cct_r(M_delta_q, c_q, entries, G_vals, diag_shift: Q, scale_c: int, clips: list[float]):
    last_err = None
    for clip in clips:
        try:
            C_mats, R_diag_q, R_off_q, min_sl = round_fast_cct_r(
                M_delta_q, c_q, entries, G_vals, diag_shift, scale_c, eig_clip=clip
            )
            return C_mats, R_diag_q, R_off_q, min_sl, clip
        except AssertionError as e:
            last_err = e
    raise last_err


def solve_one_anchor(spec) -> dict:
    aid, kind, deg, r_q, taus, wts, lam_tr, cover_lo_q, step_q = spec
    CACHE_DIR.mkdir(parents=True, exist_ok=True)
    cache_p = CACHE_DIR / f"{aid}_{kind}{deg}_{r_q.numerator}_{r_q.denominator}.pkl"
    if cache_p.exists():
        res = pickle.loads(cache_p.read_bytes())
        # Keep cover_lo_q / step_q synced with schedule even on cache hit
        res["cover_lo_q"] = cover_lo_q
        res["step_q"] = step_q
        print(f"[{aid}] Loaded from cache {cache_p.name} (cols={sum(C.shape[1] for C in res['C_mats'])})", flush=True)
        return res

    t0 = time.time()
    print(f"[{aid}] Solving {kind}{deg} at r={r_q} ({float(r_q):.4f}), lam_tr={lam_tr}...", flush=True)
    if kind == "poly":
        cone = build_exact_poly_cone(r_q, deg=deg)
        blks = cone["A_blocks"]
        n_p = len(cone["p_mons"])
        eps_pd = 2e-6 if deg == 8 else 5e-6
        shift = sum(A @ np.eye(m).reshape(-1) for _, _, m, A in blks) * eps_pd
        c_p = cp.Variable(n_p)
        uvs = [cp.Variable() for _ in taus]
        Gs = [cp.Variable((m, m), PSD=True) for _, _, m, _ in blks]
        cons = [
            cone["M_delta_f"] @ c_p == sum(A @ cp.vec(G, order="C") for (_, _, _, A), G in zip(blks, Gs)) + shift,
            cone["C_corners"] @ c_p <= np.array([-2e-6, -2e-6, -2e-6, 1.0 - 2e-6]),
        ]
        for tau, uv in zip(taus, uvs):
            cons += LEG.build_1d_sos_alpha_constraint(c_p, uv, cone["p_mons"], deg, 0.5, float(tau))
        obj = sum(w * u for w, u in zip(wts, uvs)) + lam_tr * sum(cp.trace(G) for G in Gs)
        prob = cp.Problem(cp.Minimize(obj), cons)
        prob.solve(solver=cp.CLARABEL, tol_gap_abs=1e-8, tol_gap_rel=1e-8, tol_feas=1e-8)
        assert prob.status in ("optimal", "optimal_inaccurate"), f"[{aid}] SDP failed: {prob.status}"
        u_vals = [float(u.value) for u in uvs]

        p_den = 10**8
        c_int = [int(round(float(v) * p_den)) for v in c_p.value]
        for cx, cy, lim in [(-1, -1, 0), (-1, 1, 0), (1, -1, 0), (1, 1, p_den)]:
            val = sum(c_int[k] * (cx**i) * (cy**j) for k, (i, j) in enumerate(cone["p_mons"]))
            assert val <= lim, f"[{aid}] corner ({cx},{cy}) violated: {val} > {lim}"
        c_q = [Q(v, p_den) for v in c_int]
        G_vals = [G.value + eps_pd * np.eye(m) for (_, _, m, _), G in zip(blks, Gs)]
        entries = [(nm, m, A) for (nm, _, m, A) in blks]
        scale_c = 10**7
        diag_shift = Q(2, 10**6) if deg == 8 else Q(5, 10**6)
        C_mats, R_diag_q, R_off_q, min_sl, used_clip = _adaptive_round_cct_r(
            cone["M_delta_q"], c_q, entries, G_vals, diag_shift, scale_c,
            [1e-6, 5e-7, 2e-7, 1e-7, 5e-8, 1e-9],
        )
        p_terms = [(i, j, c_int[k]) for k, (i, j) in enumerate(cone["p_mons"]) if c_int[k] != 0]
        u1ds = [build_poly_u1d_cert(p_terms, p_den, deg, tau, uv) for tau, uv in zip(taus, u_vals)]
        blk_meta = [(nm, POLY_BLOCK_LIN4[nm], basis, nm not in ("wx", "wy")) for (nm, basis, _, _) in blks]
    else:
        cone = build_exact_sqrt_cone(r_q, deg=deg)
        blks = cone["A_blocks"]
        n_p = len(cone["p_mons"])
        eps_pd = 2.5e-6
        shift = sum(A @ np.eye(m).reshape(-1) for _, _, _, m, A in blks) * eps_pd
        c_p = cp.Variable(n_p)
        uvs = [cp.Variable() for _ in taus]
        Gs = [cp.Variable((m, m), PSD=True) for _, _, _, m, _ in blks]
        cons = [
            cone["M_delta_f"] @ c_p == sum(A @ cp.vec(G, order="C") for (_, _, _, _, A), G in zip(blks, Gs)) + shift,
            cone["C_corners"] @ c_p <= np.array([-2e-6, -2e-6, -2e-6, 1.0 - 2e-6]),
        ]
        for tau, uv in zip(taus, uvs):
            cons += SQ.build_1d_sos_v_constraint(c_p, uv, cone["p_mons"], deg, 0.5, float(tau))
        obj = sum(w * u for w, u in zip(wts, uvs)) + lam_tr * sum(cp.trace(G) for G in Gs)
        prob = cp.Problem(cp.Minimize(obj), cons)
        prob.solve(solver=cp.CLARABEL, tol_gap_abs=1e-9, tol_gap_rel=1e-9, tol_feas=1e-9)
        assert prob.status in ("optimal", "optimal_inaccurate"), f"[{aid}] SDP failed: {prob.status}"
        u_vals = [float(u.value) for u in uvs]

        p_den = 10**8
        c_int = [int(round(float(v) * p_den)) for v in c_p.value]
        for cu, cv, lim in [(0, 0, 0), (0, 1, 0), (1, 0, 0), (1, 1, p_den)]:
            val = sum(c_int[k] * (cu**i) * (cv**j) for k, (i, j) in enumerate(cone["p_mons"]))
            assert val <= lim, f"[{aid}] corner ({cu},{cv}) violated: {val} > {lim}"
        c_q = [Q(v, p_den) for v in c_int]
        G_vals = [G.value + eps_pd * np.eye(m) for (_, _, _, m, _), G in zip(blks, Gs)]
        entries = [(nm, m, A) for (nm, _, _, m, A) in blks]
        scale_c = 10**8
        diag_shift = Q(25, 10**7)
        C_mats, R_diag_q, R_off_q, min_sl, used_clip = _adaptive_round_cct_r(
            cone["M_delta_q"], c_q, entries, G_vals, diag_shift, scale_c,
            [1e-6, 5e-7, 2e-7, 1e-7, 5e-8, 2e-8, 1e-9],
        )
        p_terms = [(i, j, c_int[k]) for k, (i, j) in enumerate(cone["p_mons"]) if c_int[k] != 0]
        u1ds = [build_sqrt_u1d_cert(p_terms, p_den, deg, tau, uv) for tau, uv in zip(taus, u_vals)]
        blk_meta = [
            (nm, [f".{ln}" for ln in lns], basis, nm not in ("up", "1mup", "vp", "1mvp", "up1m", "vp1m"))
            for (nm, lns, basis, _, _) in blks
        ]

    # Compute exact integer scales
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

    res = {
        "aid": aid, "kind": kind, "deg": deg, "r_q": r_q,
        "taus": taus, "cover_lo_q": cover_lo_q, "step_q": step_q,
        "p_den": p_den, "lhs_scale": lhs_scale, "tot_scale": tot_scale,
        "c_scale": c_scale, "common_d_bits": common_d.bit_length(),
        "p_terms": p_terms, "blk_meta": blk_meta,
        "C_mats": C_mats, "R_diag_q": R_diag_q, "R_off_q": R_off_q,
        "u1ds": u1ds, "min_slack": min_sl,
    }
    cache_p.write_bytes(pickle.dumps(res))
    u_str = [float(u["uQ"]) for u in u1ds]
    g_lo, _ = solve_claim4_lp(float(cover_lo_q), float(cover_lo_q + step_q), [float(t) for t in taus], u_str)
    g_hi, _ = solve_claim4_lp(float(r_q - step_q), float(r_q), [float(t) for t in taus], u_str)
    tot_cols = sum(C.shape[1] for C in C_mats)
    print(
        f"[{aid}] DONE in {time.time()-t0:.1f}s! cols={tot_cols} (clip={used_clip:.0e}), "
        f"common_d={common_d.bit_length()}b, slack={min_sl:.2e}, "
        f"g_lo={g_lo:+.4f}, g_hi={g_hi:+.4f}, U={[round(x, 6) for x in u_str]}",
        flush=True,
    )
    return res


# ---------------------------------------------------------------------------
# 8. Emit Pure-Init Anchor Files + HighLor Band File
# ---------------------------------------------------------------------------

def emit_chunked_cols(out: list[str], prefix: str, c_cols: list[list[int]], chunk: int = 8) -> str:
    if len(c_cols) <= chunk:
        return repr(c_cols)
    names = []
    for k in range(0, len(c_cols), chunk):
        nm = f"{prefix}_c{k // chunk}"
        out.append(f"private def {nm} : List (List Int) := {c_cols[k:k+chunk]}")
        names.append(nm)
    return " ++ ".join(names)


def emit_anchor_lean(res: dict) -> Path:
    aid = res["aid"]
    kind = res["kind"]
    deg = res["deg"]
    r_q = res["r_q"]
    r_den = r_q.denominator
    p_den = res["p_den"]
    lhs_scale = res["lhs_scale"]
    tot_scale = res["tot_scale"]
    c_scale = res["c_scale"]
    p_terms = res["p_terms"]
    blk_meta = res["blk_meta"]
    s1 = deg + 1

    mod = f"Claim4ScalarData{aid}"
    if kind == "poly":
        out = [
            "import YuQ9.Ell.PolySOSEval",
            "",
            f"namespace YuQ9.Exterior.{mod}",
            "",
            "open YuQ9.Ell.PolySOSEval",
            "",
        ]
    else:
        out = [
            "import YuQ9.Ell.SqrtIdealSOSEval",
            "",
            f"namespace YuQ9.Exterior.{mod}",
            "",
            "open YuQ9.Ell.PolySOSEval YuQ9.Ell.SqrtIdealSOSEval",
            "",
        ]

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
            cols_expr = emit_chunked_cols(out, f"b{bidx}", c_cols, chunk=8)
            out.append(f"private def blk{bidx} : PolySOSBlockKron := {{")
        else:
            g_l1 = 4 ** max(1, len(mult_list))
            c_l1 = 9 * c_scale * sum(sum(abs(x) for x in col) ** 2 for col in c_cols)
            r_l1 = 9 * (sum(abs(x) for x in r_diag_i) + 2 * sum(abs(v) for (_, _, v) in r_off_i))
            rhs_maj += 18 * g_l1 * (c_l1 + r_l1)
            cols_expr = emit_chunked_cols(out, f"b{bidx}", c_cols, chunk=8)
            out.append(f"private def blk{bidx} : SqrtSOSBlockKron := {{")

        out.append(f"  mult := [{', '.join(mult_list)}]")
        out.append(f"  basis := {bas_p}")
        out.append(f"  inv := {str(is_inv).lower()}")
        out.append(f"  cScale := {c_scale}")
        out.append(f"  cCols := {cols_expr}")
        out.append(f"  rScale := 1")
        out.append(f"  rDiag := {r_diag_i}")
        out.append(f"  rOff := {r_off_i}")
        out.append("}\n")

    if kind == "poly":
        lhs_maj = sum(2 * lhs_scale * r_den * abs(c) * (1 << (i + j)) for (i, j, c) in p_terms)
        bits = (lhs_maj + rhs_maj).bit_length() + 2
        out.append("def cert : PolySOSCertKron := {")
    else:
        lhs_maj = sum(5 * 2 * lhs_scale * r_den * abs(c) * (1 << (i + j)) for (i, j, c) in p_terms)
        bits = (lhs_maj + rhs_maj).bit_length() + 4
        out.append("def cert : SqrtSOSCertKron := {")

    out.append(f"  deg := {deg}")
    out.append(f"  bits := {bits}")
    out.append(f"  rNum := {r_q.numerator}")
    out.append(f"  rDen := {r_den}")
    out.append(f"  pDen := {p_den}")
    out.append(f"  lhsScale := {lhs_scale}")
    out.append(f"  pTerms := {p_terms}")
    out.append(f"  blocks := [{', '.join(f'blk{k}' for k in range(len(blk_meta)))}]")
    out.append("}\n")

    if kind == "poly":
        out.append("theorem cert_ok : checkPolySOSCertKron cert = true := by decide +kernel\n")
        for idx, u in enumerate(res["u1ds"]):
            out.append(f"def u1d_{idx} : PolyU1DCert := {{")
            out.append(f"  muNum := {u['muNum']}, muDen := {u['muDen']},")
            out.append(f"  tauNum := {u['tauNum']}, tauDen := {u['tauDen']},")
            out.append(f"  uNum := {u['uNum']}, uDen := {u['uDen']},")
            out.append(f"  deg := {u['deg']}, tree := {u['tree']}")
            out.append("}")
            out.append(f"theorem u1d_{idx}_ok : checkPolyU1DKron cert u1d_{idx} = true := by decide +kernel\n")
    else:
        out.append("set_option maxHeartbeats 600000 in")
        out.append("theorem cert_ok : checkSqrtSOSCertKron cert = true := by decide +kernel\n")
        for idx, u in enumerate(res["u1ds"]):
            out.append(f"def u1d_{idx} : SqrtU1DCert := {{")
            out.append(f"  muNum := {u['muNum']}, muDen := {u['muDen']},")
            out.append(f"  cLoNum := {u['cLoNum']}, cHiNum := {u['cHiNum']}, cDen := {u['cDen']},")
            out.append(f"  tauNum := {u['tauNum']}, tauDen := {u['tauDen']},")
            out.append(f"  uNum := {u['uNum']}, uDen := {u['uDen']},")
            out.append(f"  deg := {u['deg']}, tree := {u['tree']}")
            out.append("}")
            out.append(f"theorem u1d_{idx}_ok : checkSqrtU1DKron cert u1d_{idx} = true := by decide +kernel\n")

    out.append(f"end YuQ9.Exterior.{mod}\n")
    p = EXT_DIR / f"{mod}.lean"
    p.write_text("\n".join(out))
    print(f"Emitted {p.name} ({p.stat().st_size // 1024} KB, bits={bits})")
    return p


def emit_high_lor_band(anchor_results: list[dict]):
    """Build contiguous Claim4BoxCert cover of [21/50, 17/25] using the certified anchors!"""
    # Order anchors from lowest r to highest r so boxes are contiguous ascending!
    ordered = sorted(anchor_results, key=lambda r: r["cover_lo_q"])
    # Check exact contiguity: ordered[0].cover_lo_q == 21/50, ordered[-1].r_q == 17/25
    assert ordered[0]["cover_lo_q"] == Q(21, 50)
    assert ordered[-1]["r_q"] == Q(17, 25)
    for k in range(len(ordered) - 1):
        assert ordered[k]["r_q"] == ordered[k + 1]["cover_lo_q"], (
            f"Anchor gap: {ordered[k]['aid']} ends at {ordered[k]['r_q']} != "
            f"{ordered[k+1]['aid']} starts at {ordered[k+1]['cover_lo_q']}"
        )

    lor_boxes = []
    box_meta = []  # (bx_idx, aid, kind, [(tau_idx, tau_q, u_q), ...])
    for res in ordered:
        aid = res["aid"]
        kind = res["kind"]
        lo = res["cover_lo_q"]
        hi = res["r_q"]
        step = res["step_q"]
        # Build sub-interval grid from lo to hi
        pts = [lo]
        cur = lo
        while cur + step < hi:
            cur = cur + step
            pts.append(cur)
        pts.append(hi)
        lorenz_spec = [(res["taus"][j], res["u1ds"][j]["uQ"]) for j in range(len(res["taus"]))]
        tau_to_u1d_idx = {res["taus"][j]: j for j in range(len(res["taus"]))}
        for k in range(len(pts) - 1):
            rl, rh = pts[k], pts[k + 1]
            bx = make_box_from_lp(rl, rh, lorenz_spec, round_den=10000)
            used_cuts = [(tau_to_u1d_idx[t], t, ub) for (t, _, ub) in bx["lorenz"]]
            box_meta.append((len(lor_boxes), aid, kind, used_cuts))
            lor_boxes.append(bx)
        print(
            f"  [{aid}] covered [{lo}, {hi}] in {len(pts)-1} boxes, "
            f"worst gap={max(b['gap'] for b in lor_boxes[-(len(pts)-1):]):+.4f}",
            flush=True,
        )

    out = [
        "import YuQ9.Exterior.Claim4ScalarEval",
        "",
        "namespace YuQ9.Exterior.Claim4ScalarDataHighLor",
        "",
        "open YuQ9.Ell.PolySOSEval YuQ9.Exterior.Claim4ScalarEval",
        "",
    ]
    for i, bx in enumerate(lor_boxes):
        out.append(f"def lorBx{i} : Claim4BoxCert := {fmt_box_lean(bx)}\n")
    out.append(
        "def highLorBoxes : List Claim4BoxCert :=\n  ["
        + ", ".join(f"lorBx{i}" for i in range(len(lor_boxes)))
        + "]\n"
    )
    out.append(
        "theorem highLor_ok : checkClaim4Band ⟨21, 50⟩ ⟨17, 25⟩ highLorBoxes = true := by decide +kernel\n"
    )
    out.append("end YuQ9.Exterior.Claim4ScalarDataHighLor\n")
    p = EXT_DIR / "Claim4ScalarDataHighLor.lean"
    p.write_text("\n".join(out))
    print(f"Wrote {p} ({len(lor_boxes)} boxes, worst gap={max(b['gap'] for b in lor_boxes):+.4f})")

    # Save box_meta JSON for Claim4Scalar.lean wiring!
    meta_json = [
        {
            "idx": idx, "aid": aid, "kind": kind,
            "cuts": [{"u1d_idx": ui, "tau": str(t), "u": str(u)} for (ui, t, u) in cuts],
        }
        for (idx, aid, kind, cuts) in box_meta
    ]
    (CACHE_DIR / "high_lor_meta.json").write_text(json.dumps(meta_json, indent=2))
    return p


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--pure", action="store_true")
    ap.add_argument("--solve-anchors", action="store_true")
    ap.add_argument("--emit-lor", action="store_true")
    ap.add_argument("--workers", type=int, default=4)
    ap.add_argument("--all", action="store_true")
    args = ap.parse_args()

    if args.pure or args.all:
        generate_pure_bands()

    if args.solve_anchors or args.emit_lor or args.all:
        os.environ.setdefault("OMP_NUM_THREADS", "4")
        os.environ.setdefault("OPENBLAS_NUM_THREADS", "4")
        results = []
        if args.workers > 1 and (args.solve_anchors or args.all):
            # Dispatch heavier Sqrt8 anchors first so all 5 run simultaneously in Wave 1!
            dispatch_order = sorted(ANCHOR_SCHEDULE, key=lambda s: (0 if s[1] == "sqrt" else 1, -s[2]))
            with concurrent.futures.ProcessPoolExecutor(max_workers=args.workers) as ex:
                by_aid = {r["aid"]: r for r in ex.map(solve_one_anchor, dispatch_order)}
            results = [by_aid[s[0]] for s in ANCHOR_SCHEDULE]
        else:
            for spec in ANCHOR_SCHEDULE:
                results.append(solve_one_anchor(spec))
        if args.emit_lor or args.all:
            for res in results:
                emit_anchor_lean(res)
            emit_high_lor_band(results)


if __name__ == "__main__":
    main()
