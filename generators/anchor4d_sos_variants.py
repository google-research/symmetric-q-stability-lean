# Copyright 2026 Google LLC
# Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
"""Track B2: Testing Breakthrough Path 2B Variants via Direct 4D SOS SDP.

Tests three major improvements over single complement-symmetric polynomial:
  1. **Pointwise Asymmetric Polynomial Envelope**:
     For arbitrary degree-d polynomials P(x, y) (NO complement symmetry, NO swap symmetry!)
     satisfying P(u, v) <= u*v on {0, 1}^2 and EXACT 4D SOS Delta_r P(x, y; H, K) >= 0
     on {|x|+|H| <= 1, |y|+|K| <= 1}, compute:
       Phi_env_d(a0, b0) = max { P(a0, b0) : P in C_d }
     at representative points (a0, b0) spanning [0, 1]^2!
     Since Delta_r(max_k P_k) >= 0 in 5 lines of Lean, this measures the EXACT ceiling
     of finite-max polynomial subsolutions (ZERO Gaussian/Plackett/SB!).
  2. **AsymMaxPoly** (1 single asymmetric poly P_+(s, d^2) + complement mirror P_-):
     max(P_+(a, b), P_-(a, b), 0, a+b-1) creates an EXACT |s| kink along a + b = 1
     from a SINGLE smooth 4D SOS certificate!
  3. **KinkPoly (4-Cell Piecewise-Polynomial SOS)**:
     Psi(a, b) = c * P(a, b) + (1 - c) * max(0, a + b - 1)
     where P(a, b) = s/2 + Q(s^2, d^2) and c in [0, 1] are optimized JOINTLY subject to
     EXACT 4D SOS on the 4 exact linear polytope cells of M_0 on the fundamental domain
     {a + b <= 1, h >= 0, |k| = l >= 0} (both sign_k = -1 and +1)!
"""

from __future__ import annotations

import json
import math
import time
from fractions import Fraction as Q
from pathlib import Path

import cvxpy as cp
import numpy as np
import scipy.sparse as sp

import prototype_poly_anchor as P2B

ROOT = Path(__file__).resolve().parent.parent
BUNDLE = ROOT / "refs/q9_audit_bundle"


def lin4(c0, cx, cy, cH, cK):
    d = {}
    if c0: d[(0, 0, 0, 0)] = float(c0)
    if cx: d[(1, 0, 0, 0)] = float(cx)
    if cy: d[(0, 1, 0, 0)] = float(cy)
    if cH: d[(0, 0, 1, 0)] = float(cH)
    if cK: d[(0, 0, 0, 1)] = float(cK)
    return d


def basis_hk(d_max: int):
    """Monomials x^ix y^iy H^iH K^iK of total deg <= d_max with iH + iK >= 1."""
    return [
        (ix, iy, iH, iK)
        for tot in range(1, d_max + 1)
        for ix in range(tot + 1)
        for iy in range(tot + 1 - ix)
        for iH in range(tot + 1 - ix - iy)
        for iK in [tot - ix - iy - iH]
        if iH + iK >= 1
    ]


def basis_all(d_max: int):
    return [
        (ix, iy, iH, iK)
        for tot in range(d_max + 1)
        for ix in range(tot + 1)
        for iy in range(tot + 1 - ix)
        for iH in range(tot + 1 - ix - iy)
        for iK in [tot - ix - iy - iH]
    ]


# ---------------------------------------------------------------------------
# 1. Arbitrary (asymmetric) polynomial 4D SOS cone C_{2D}
# ---------------------------------------------------------------------------

def build_asym_poly_sos_cone(r: float, deg: int, symmetric_swap: bool = False, use_cross: bool = True):
    """Build reusable SDP matrices for arbitrary polynomial P(x, y) of total degree `deg` (even)
    satisfying Delta_r P(x, y; H, K) >= 0 on {|x|+|H| <= 1, |y|+|K| <= 1} via 4D SOS!
    Notice:
      - Delta_r P is ALWAYS even in (H, K) and vanishes at H = K = 0!
      - Every monomial in Delta_r P has iH + iK >= 2 and (iH + iK) even!
      - If symmetric_swap=True, we restrict P(x, y) = P(y, x) (which is exact for AsymMaxPoly!).
    """
    D = deg // 2
    # Basis for P(x, y): all (ix, iy) with ix + iy <= deg (or swap-symmetrized pairs)
    if symmetric_swap:
        p_mons = [(i, j) for tot in range(deg + 1) for i in range(tot + 1) for j in [tot - i] if i <= j]
        # Basis polynomial: x^i y^j if i == j else x^i y^j + x^j y^i
    else:
        p_mons = [(i, j) for tot in range(deg + 1) for i in range(tot + 1) for j in [tot - i]]

    x_pp = lin4(0, 1, 0, 1, 0)
    x_mm = lin4(0, 1, 0, -1, 0)
    y_pp = lin4(0, 0, 1, 0, 1)
    y_mm = lin4(0, 0, 1, 0, -1)
    x_0 = lin4(0, 1, 0, 0, 0)
    y_0 = lin4(0, 0, 1, 0, 0)

    xpp_p = [P2B.poly_pow_dict(x_pp, i) for i in range(deg + 1)]
    xmm_p = [P2B.poly_pow_dict(x_mm, i) for i in range(deg + 1)]
    ypp_p = [P2B.poly_pow_dict(y_pp, j) for j in range(deg + 1)]
    ymm_p = [P2B.poly_pow_dict(y_mm, j) for j in range(deg + 1)]
    x0_p = [P2B.poly_pow_dict(x_0, i) for i in range(deg + 1)]
    y0_p = [P2B.poly_pow_dict(y_0, j) for j in range(deg + 1)]

    w1 = (1.0 + r) / 4.0
    w0 = (1.0 - r) / 4.0

    def delta_of_mon(i, j):
        t = {}
        t = P2B.poly_add_dict(t, P2B.poly_mul_dict(xpp_p[i], ypp_p[j]), w1)
        t = P2B.poly_add_dict(t, P2B.poly_mul_dict(xmm_p[i], ymm_p[j]), w1)
        t = P2B.poly_add_dict(t, P2B.poly_mul_dict(xpp_p[i], ymm_p[j]), w0)
        t = P2B.poly_add_dict(t, P2B.poly_mul_dict(xmm_p[i], ypp_p[j]), w0)
        t = P2B.poly_add_dict(t, P2B.poly_mul_dict(x0_p[i], y0_p[j]), -1.0)
        return t

    delta_polys = []
    # Corners: (a,b) in {(0,0)->(-1,-1), (0,1)->(-1,1), (1,0)->(1,-1), (1,1)->(1,1)}
    corners_xy = [(-1.0, -1.0), (-1.0, 1.0), (1.0, -1.0), (1.0, 1.0)]
    C_corners = np.zeros((4, len(p_mons)), dtype=np.float64)
    for idx, (i, j) in enumerate(p_mons):
        dp = delta_of_mon(i, j)
        if symmetric_swap and i != j:
            dp = P2B.poly_add_dict(dp, delta_of_mon(j, i), 1.0)
        delta_polys.append(dp)
        for ci, (cx, cy) in enumerate(corners_xy):
            v = (cx ** i) * (cy ** j)
            if symmetric_swap and i != j:
                v += (cx ** j) * (cy ** i)
            C_corners[ci, idx] = v

    # Target monomials in (x, y, H, K): iH + iK >= 2, (iH + iK) even, total deg <= deg
    # (Also if symmetric_swap, canonicalize under swap (x,y,H,K)<->(y,x,K,H)!)
    def canon(e):
        if not symmetric_swap:
            return e
        e2 = (e[1], e[0], e[3], e[2])
        return e if e <= e2 else e2

    all_mons = sorted({
        canon((ix, iy, iH, iK))
        for ix in range(deg + 1)
        for iy in range(deg + 1 - ix)
        for iH in range(deg + 1 - ix - iy)
        for iK in range(deg + 1 - ix - iy - iH)
        if ((iH + iK) % 2 == 0) and (iH + iK >= 2)
    })
    mon_idx = {m: k for k, m in enumerate(all_mons)}
    n_eq = len(all_mons)

    M_delta = np.zeros((n_eq, len(p_mons)), dtype=np.float64)
    for j, dp in enumerate(delta_polys):
        for e, v in dp.items():
            ec = canon(e)
            if e == ec:
                M_delta[mon_idx[ec], j] = v

    # Domain multipliers: ALWAYS averaged over (H, K) -> (-H, -K) (and swap if symmetric_swap)!
    L1 = lin4(1, 1, 0, 1, 0)    # 1+x+H
    L2 = lin4(1, -1, 0, -1, 0)  # 1-x-H
    L3 = lin4(1, 1, 0, -1, 0)   # 1+x-H
    L4 = lin4(1, -1, 0, 1, 0)   # 1-x+H
    L5 = lin4(1, 0, 1, 0, 1)    # 1+y+K
    L6 = lin4(1, 0, -1, 0, -1)  # 1-y-K
    L7 = lin4(1, 0, 1, 0, -1)   # 1+y-K
    L8 = lin4(1, 0, -1, 0, 1)   # 1-y+K

    mults = []
    # (0) m0 = 1, split by (iH+iK) parity (since averaged over (H,K)->(-H,-K)!)
    b0 = basis_hk(D)
    for phk in (0, 1):
        blk = [e for e in b0 if ((e[2] + e[3]) & 1) == phk]
        if blk:
            mults.append((f"s0_{phk}", {(0, 0, 0, 0): 1.0}, blk))

    if D >= 2:
        b1 = basis_hk(D - 1)
        # w_x = 1 - (x+H)^2 (avg over HK -> gives w_x and 1-(x-H)^2)
        mults.append(("wx", P2B.poly_mul_dict(L1, L2), b1))
        # u_xp = (1+x)^2 - H^2 (HK-even -> split!)
        # u_xm = (1-x)^2 - H^2 (HK-even -> split!)
        for phk in (0, 1):
            blk = [e for e in b1 if ((e[2] + e[3]) & 1) == phk]
            if blk:
                mults.append((f"uxp_{phk}", P2B.poly_mul_dict(L1, L3), blk))
                mults.append((f"uxm_{phk}", P2B.poly_mul_dict(L2, L4), blk))
        if not symmetric_swap:
            mults.append(("wy", P2B.poly_mul_dict(L5, L6), b1))
            for phk in (0, 1):
                blk = [e for e in b1 if ((e[2] + e[3]) & 1) == phk]
                if blk:
                    mults.append((f"uyp_{phk}", P2B.poly_mul_dict(L5, L7), blk))
                    mults.append((f"uym_{phk}", P2B.poly_mul_dict(L6, L8), blk))
        if use_cross:
            # Cross-products (L1..L4) x (L5..L8) modulo HK -> -HK (and swap if symmetric_swap):
            # L1*L5, L1*L6, L1*L7, L1*L8, L2*L5, L2*L6, L2*L7, L2*L8
            cross_list = [
                ("L15", L1, L5), ("L16", L1, L6), ("L17", L1, L7), ("L18", L1, L8),
                ("L25", L2, L5), ("L26", L2, L6), ("L27", L2, L7), ("L28", L2, L8),
            ]
            if symmetric_swap:
                # Under swap + HK->-HK: L15~L15, L26~L26, L17~L17, L28~L28, L16~L25, L18~L27 (6 orbits!)
                cross_list = [
                    ("L15", L1, L5), ("L26", L2, L6), ("L17", L1, L7),
                    ("L28", L2, L8), ("L16", L1, L6), ("L18", L1, L8),
                ]
            for cname, La, Lb in cross_list:
                mults.append((cname, P2B.poly_mul_dict(La, Lb), b1))

    # Build sparse matrices A_blocks
    A_blocks = []
    for name, m_poly, basis in mults:
        m = len(basis)
        rows, cols, vals = [], [], []
        m_items = list(m_poly.items())
        for i1, e1 in enumerate(basis):
            for i2, e2 in enumerate(basis):
                col = i1 * m + i2
                sx, sy, sH, sK = e1[0] + e2[0], e1[1] + e2[1], e1[2] + e2[2], e1[3] + e2[3]
                for (mx, my, mH, mK), mv in m_items:
                    tx, ty, tH, tK = sx + mx, sy + my, sH + mH, sK + mK
                    if (tH + tK) & 1:
                        continue
                    e_tot = (tx, ty, tH, tK)
                    ec = canon(e_tot)
                    k = mon_idx.get(ec)
                    if k is None:
                        continue
                    fac = 1.0 if (not symmetric_swap or (tx == ty and tH == tK)) else 0.5
                    rows.append(k)
                    cols.append(col)
                    vals.append(mv * fac)
        A_blocks.append((name, m, sp.csc_matrix((vals, (rows, cols)), shape=(n_eq, m * m))))

    return {
        "r": r, "deg": deg, "symmetric_swap": symmetric_swap,
        "p_mons": p_mons, "M_delta": M_delta, "C_corners": C_corners,
        "A_blocks": A_blocks, "n_eq": n_eq,
    }


def eval_asym_design(a: np.ndarray, b: np.ndarray, p_mons: list[tuple[int, int]], symmetric_swap: bool) -> np.ndarray:
    x = 2.0 * a - 1.0
    y = 2.0 * b - 1.0
    cols = []
    for i, j in p_mons:
        v = (x ** i) * (y ** j)
        if symmetric_swap and i != j:
            v = v + (x ** j) * (y ** i)
        cols.append(v)
    return np.stack(cols, axis=-1)


def solve_pointwise_envelope(cone: dict, pts_ab: list[tuple[float, float]]):
    """For each (a0, b0), maximize P(a0, b0) over P in cone with P(0,0)<=0, P(0,1)<=0, P(1,0)<=0, P(1,1)<=1."""
    n_p = len(cone["p_mons"])
    M_delta = cone["M_delta"]
    C_corners = cone["C_corners"]
    A_blocks = cone["A_blocks"]
    rhs_corners = np.array([0.0, 0.0, 0.0, 1.0])

    # Build parametrized SDP so cvxpy compiles ONCE? Even simpler, just change objective!
    c_p = cp.Variable(n_p)
    G_vars = [cp.Variable((m, m), PSD=True) for _, m, _ in A_blocks]
    sos_lhs = sum(A_sp @ cp.vec(G, order="C") for (_, _, A_sp), G in zip(A_blocks, G_vars))
    cons = [
        M_delta @ c_p == sos_lhs,
        C_corners @ c_p <= rhs_corners,
    ]
    w_param = cp.Parameter(n_p)
    prob = cp.Problem(cp.Maximize(w_param @ c_p), cons)

    results = []
    for a0, b0 in pts_ab:
        row = eval_asym_design(np.array([a0]), np.array([b0]), cone["p_mons"], cone["symmetric_swap"])[0]
        w_param.value = row
        t0 = time.time()
        prob.solve(solver=cp.CLARABEL, tol_gap_abs=1e-9, tol_gap_rel=1e-9, tol_feas=1e-9)
        dt = time.time() - t0
        val = float(row @ c_p.value) if c_p.value is not None else math.nan
        results.append((a0, b0, val, c_p.value.copy() if c_p.value is not None else None, dt, prob.status))
    return results


def solve_asym_max_poly(cone: dict, a_fit: np.ndarray, b_fit: np.ndarray, target_fit: np.ndarray):
    """Synthesize ONE swap-symmetric asymmetric poly P_+(a, b) such that
       max(P_+(a, b), P_-(a, b), 0, a+b-1) approximates target_fit on the ENTIRE triangle!
       Trick: we fit P_+ ONLY on the half-triangle {a + b >= 1} (where s >= 0)!
       Wait: by complement symmetry, target(1-a, 1-b) = target(a, b) + 1 - a - b,
       so fitting P_+(a, b) >= target(a, b) - t on {a + b >= 1} AUTOMATICALLY gives
       P_-(a, b) >= target(a, b) - t on {a + b <= 1}!!
       AND P_+ is COMPLETELY FREE to fall below target on {a + b < 1}!!
    """
    n_p = len(cone["p_mons"])
    M_delta = cone["M_delta"]
    C_corners = cone["C_corners"]
    A_blocks = cone["A_blocks"]
    rhs_corners = np.array([0.0, 0.0, 0.0, 1.0])

    # Fit on the complement of the fundamental triangle: a + b >= 1!
    # Map each (a, b) in {a+b <= 1} to (1-a, 1-b) in {a+b >= 1} with target + 1 - a - b!
    a_hi = 1.0 - a_fit
    b_hi = 1.0 - b_fit
    t_hi = target_fit + (1.0 - a_fit - b_fit)
    A_fit = eval_asym_design(a_hi, b_hi, cone["p_mons"], cone["symmetric_swap"])

    c_p = cp.Variable(n_p)
    t_gap = cp.Variable()
    G_vars = [cp.Variable((m, m), PSD=True) for _, m, _ in A_blocks]
    sos_lhs = sum(A_sp @ cp.vec(G, order="C") for (_, _, A_sp), G in zip(A_blocks, G_vars))
    cons = [
        M_delta @ c_p == sos_lhs,
        C_corners @ c_p <= rhs_corners,
        t_hi - A_fit @ c_p <= t_gap,
    ]
    t0 = time.time()
    prob = cp.Problem(cp.Minimize(t_gap), cons)
    prob.solve(solver=cp.CLARABEL, tol_gap_abs=1e-9, tol_gap_rel=1e-9, tol_feas=1e-9)
    dt = time.time() - t0
    if c_p.value is None:
        return None, dt, prob.status, math.inf
    return c_p.value.copy(), dt, prob.status, float(t_gap.value)


# ---------------------------------------------------------------------------
# 2. KinkPoly: 4-Cell Exact Piecewise-Polynomial SOS for c*P(a,b) + (1-c)*M_0(a,b)
# ---------------------------------------------------------------------------

def solve_kink_poly_4cell(r: float, deg_half: int, a_fit: np.ndarray, b_fit: np.ndarray, target_fit: np.ndarray):
    """Synthesize Psi(a, b) = c * P(a, b) + (1 - c) * max(0, a + b - 1) where
       P(a, b) = (a+b-1)/2 + Q(s^2, d^2)  [or directly Psi(a,b) = c*s/2 + Q_tilde(s^2, d^2) + (1-c)*M_0]
       Wait: notice Psi = (1/2)*s + [c*Q(s^2, d^2)] + ((1-c)/2)*|s|!!
       Let q_tilde = c * Q (polynomial of degree 2*deg_half in s^2, d^2) and alpha = (1 - c) >= 0!
       Then:
         - At (0,0) and (1,1): s = +-1, d = 0 -> Psi(1,1) = 1/2 + q_tilde(1,0) + alpha/2 <= 1  <=>  q_tilde(1,0) + alpha/2 <= 1/2
         - At (0,1) and (1,0): s = 0, d = +-1 -> Psi(0,1) = q_tilde(0,1) <= 0
         - On the fundamental domain {a + b <= 1, h >= 0, l >= 0} (so s <= 0, H >= 0, L >= 0 where L = |K|):
           For EACH sign_k in {-1, +1} (with w_opp, w_sam):
             Delta_r Psi = Delta_r q_tilde + alpha * [w_sam * M_0(u_+, v_+) + w_opp * M_0(u_+, v_-) + w_opp * M_0(u_-, v_+)]
           splits into 4 EXACT LINEAR POLYTOPES (actually 3 for sign_k=-1/+1 since u_++v_- and u_-+v_+ are symmetric under swap?
           Keep all 4 cells explicitly for 100% rigor!):
             Cell 0: x+H+y+L <= 0                   (all 3 M_0 = 0)
             Cell 1: x+H+y+L >= 0, x+H+y-L <= 0, x-H+y+L <= 0  (only M_0(u_+, v_+))
             Cell 2: x+H+y-L >= 0                   (M_0(u_+, v_+) and M_0(u_+, v_-); auto x+H+y+L>=0, x-H+y+L<=0 since x+y<=0)
             Cell 3: x-H+y+L >= 0                   (M_0(u_+, v_+) and M_0(u_-, v_+))
           NOTE: In Cell 0, 1, 2, 3 we work in (x, y, H, L) with H >= 0, L >= 0, x + y <= 0,
                 1+x-H >= 0, 1-x-H >= 0, 1+y-L >= 0, 1-y-L >= 0!
           AND note that in Cell 1, 2, 3, the point (H, L) = (0, 0) is ONLY on the boundary x+y = 0,
           so general basis_all(D) is used on Cells 1, 2, 3 (and basis_hk(D) on Cell 0)!
    """
    t0 = time.time()
    D = deg_half
    mons_q, delta_polys_pos, c10, c01 = P2B.expand_delta_r_basis(D, r)
    # Note: expand_delta_r_basis uses K directly; for sign_k = +1, K = +L; for sign_k = -1, K = -L!
    # Wait: flip sign of K in delta_polys_pos to get sign_k = -1!
    delta_polys_neg = []
    for dp in delta_polys_pos:
        delta_polys_neg.append({e: ((-v) if (e[3] & 1) else v) for e, v in dp.items()})
    n_q = len(mons_q)

    # All 4D monomials up to degree 2*D
    all_mons = basis_all(2 * D)
    mon_idx = {m: k for k, m in enumerate(all_mons)}
    n_eq = len(all_mons)

    # Linear inequalities on fundamental domain {x+y <= 0, H >= 0, L >= 0, |x|+H <= 1, |y|+L <= 1}:
    g_s = lin4(0, -1, -1, 0, 0)     # -(x + y) >= 0
    g_H = lin4(0, 0, 0, 1, 0)       # H >= 0
    g_L = lin4(0, 0, 0, 0, 1)       # L >= 0
    g_x1 = lin4(1, 1, 0, -1, 0)     # 1 + x - H >= 0
    g_x2 = lin4(1, -1, 0, -1, 0)    # 1 - x - H >= 0
    g_y1 = lin4(1, 0, 1, 0, -1)     # 1 + y - L >= 0
    g_y2 = lin4(1, 0, -1, 0, -1)    # 1 - y - L >= 0
    # Cell boundary planes:
    # u_+ + v_+ - 1 = (x + y + H + L) / 2
    # u_+ + v_- - 1 = (x + y + H - L) / 2
    # u_- + v_+ - 1 = (x + y - H + L) / 2
    p_pp = lin4(0, 0.5, 0.5, 0.5, 0.5)
    p_pm = lin4(0, 0.5, 0.5, 0.5, -0.5)
    p_mp = lin4(0, 0.5, 0.5, -0.5, 0.5)
    neg = lambda d: {k: -v for k, v in d.items()}

    base_ineqs = [g_s, g_H, g_L, g_x1, g_x2, g_y1, g_y2]

    # Build 4 cells (using symmetry x <-> y, H <-> L: Cell 2 and Cell 3 are EXACT mirror images!!
    # So we ONLY need Cells 0, 1, 2 for each sign_k = -1, +1 -> ONLY 6 cells total!!)
    cells = [
        ("C0", base_ineqs + [neg(p_pp)], []),
        ("C1", base_ineqs + [p_pp, neg(p_pm), neg(p_mp)], [("sam", p_pp)]),
        ("C2", base_ineqs + [p_pm], [("sam", p_pp), ("opp", p_pm)]),
    ]

    q_var = cp.Variable(n_q)
    alpha = cp.Variable(nonneg=True)  # alpha = 1 - c in [0, 1]
    cons = [
        alpha <= 1.0,
        c10 @ q_var + 0.5 * alpha <= 0.5,
        c01 @ q_var <= 0.0,
    ]

    b_full = basis_all(D)
    b_deg1 = basis_all(D - 1) if D >= 1 else []
    b_hk = basis_hk(D)
    b_hk1 = basis_hk(D - 1) if D >= 2 else []

    w1 = (1.0 + r) / 4.0
    w0 = (1.0 - r) / 4.0

    # Assemble M_delta matrices for sign_k = -1 and +1
    def make_M(dpolys):
        M = np.zeros((n_eq, n_q), dtype=np.float64)
        for j, dp in enumerate(dpolys):
            for e, v in dp.items():
                M[mon_idx[e], j] = v
        return M

    M_neg = make_M(delta_polys_neg)
    M_pos = make_M(delta_polys_pos)

    def add_cell_sos(tag: str, M_mat, w_opp_v: float, w_sam_v: float, ineqs: list[dict], m0_terms: list[tuple[str, dict]], is_c0: bool):
        # Build alpha coefficient vector
        m0_vec = np.zeros(n_eq, dtype=np.float64)
        for kind, poly in m0_terms:
            wt = w_sam_v if kind == "sam" else w_opp_v
            for e, v in poly.items():
                m0_vec[mon_idx[e]] += wt * v

        # Use Putinar linear multipliers g_i * sigma_i + pairwise quadratic multipliers g_i*g_j * sigma_ij (for key pairs!)
        # Keep basis compact: on C0, vanishes at H=L=0 so use b_hk! On C1/C2, use b_full!
        b0 = b_hk if is_c0 else b_full
        b1 = b_hk1 if is_c0 else b_deg1

        # Linear multipliers (Putinar) + key quadratic pairs only (fast!)
        mult_list = [(f"{tag}_s0", {(0, 0, 0, 0): 1.0}, b0)]
        for idx_i, gi in enumerate(ineqs):
            if b1:
                mult_list.append((f"{tag}_g{idx_i}", gi, b1))
        # Key quadratic pairs: H*L, (1+x-H)*(1-x-H), (1+y-L)*(1-y-L), (-x-y)*H, (-x-y)*L, and cell-plane * H/L
        if b1:
            key_pairs = [(1, 2), (3, 4), (5, 6), (0, 1), (0, 2)]
            for idx_extra in range(7, len(ineqs)):
                key_pairs.append((idx_extra, 1))
                key_pairs.append((idx_extra, 2))
            for i, j in key_pairs:
                mult_list.append((f"{tag}_g{i}_{j}", P2B.poly_mul_dict(ineqs[i], ineqs[j]), b1))

        # Wait: how many pairs? 8*7/2 = 28 pairs of size |b1|!
        # For D=2 (deg 4): |b1| = 5 (tiny!), |b0| = 15 -> super fast!
        # For D=3 (deg 6): |b1| = 15, |b0| = 35 -> 35 matrices of 15x15 per cell -> very fast!
        # For D=4 (deg 8): |b1| = 35 -> keep only degree-1 + select degree-2 pairs? Check D=2, 3 first!
        terms_sos = []
        for mname, m_poly, bas in mult_list:
            m = len(bas)
            G = cp.Variable((m, m), PSD=True)
            rows, cols, vals = [], [], []
            m_items = list(m_poly.items())
            for i1, e1 in enumerate(bas):
                for i2, e2 in enumerate(bas):
                    col = i1 * m + i2
                    sx, sy, sH, sK = e1[0] + e2[0], e1[1] + e2[1], e1[2] + e2[2], e1[3] + e2[3]
                    for (mx, my, mH, mK), mv in m_items:
                        e_tot = (sx + mx, sy + my, sH + mH, sK + mK)
                        k = mon_idx.get(e_tot)
                        if k is not None:
                            rows.append(k)
                            cols.append(col)
                            vals.append(mv)
            A_sp = sp.csc_matrix((vals, (rows, cols)), shape=(n_eq, m * m))
            terms_sos.append(A_sp @ cp.vec(G, order="C"))
        cons.append(M_mat @ q_var + m0_vec * alpha == sum(terms_sos))

    for cname, ineqs, m0_terms in cells:
        is_c0 = (cname == "C0")
        add_cell_sos(f"neg_{cname}", M_neg, w1, w0, ineqs, m0_terms, is_c0)
        add_cell_sos(f"pos_{cname}", M_pos, w0, w1, ineqs, m0_terms, is_c0)

    # Fit on fundamental triangle {a + b <= 1}, where M_0 = 0, so Psi(a, b) = (a+b-1)/2 + q_tilde(s^2, d^2) - (alpha/2)*s?
    # WAIT: CHECK FORMULA FOR Psi(a, b) ON {a + b <= 1}!!
    # Psi(a, b) = c * (s/2 + Q(s^2, d^2)) + (1 - c) * M_0(a, b)
    #           = (1 - alpha) * s / 2 + q_tilde(s^2, d^2) + alpha * max(0, s)
    #           = s/2 + q_tilde(s^2, d^2) + (alpha / 2) * |s|  !!
    # CHECK:
    #   For s >= 0: (1 - alpha)*s/2 + alpha*s = s/2 + alpha*s/2 = s/2 + (alpha/2)*|s|.
    #   For s <= 0: (1 - alpha)*s/2 + 0       = s/2 - alpha*s/2 = s/2 + (alpha/2)*|s|!!
    # YES!! On s <= 0 (where |s| = -s), Psi(a, b) = s/2 + q_tilde(s^2, d^2) - (alpha/2)*s!!
    s_f = a_fit + b_fit - 1.0  # <= 0
    d_f = a_fit - b_fit
    A_fit = P2B.eval_Q_design(s_f, d_f, mons_q)
    rhs_fit = target_fit - 0.5 * s_f

    t_gap = cp.Variable()
    cons.append(rhs_fit - (A_fit @ q_var + 0.5 * np.abs(s_f) * alpha) <= t_gap)
    prob = cp.Problem(cp.Minimize(t_gap), cons)
    t_b = time.time() - t0
    t_s0 = time.time()
    prob.solve(solver=cp.CLARABEL, tol_gap_abs=1e-9, tol_gap_rel=1e-9, tol_feas=1e-9)
    t_s = time.time() - t_s0
    if q_var.value is None:
        return None, None, mons_q, {"status": prob.status, "build": t_b, "solve": t_s}
    return q_var.value.copy(), float(alpha.value), mons_q, {
        "status": prob.status, "build": round(t_b, 2), "solve": round(t_s, 2),
        "opt_def": float(t_gap.value), "c": 1.0 - float(alpha.value),
    }


def main():
    test_pts = [
        (0.50, 0.50),
        (0.50, 0.70),
        (0.50, 0.90),
        (0.50, 0.97),
        (0.30, 0.70),
        (0.20, 0.80),
        (0.20, 0.90),
        (0.10, 0.90),
        (0.10, 0.95),
        (0.05, 0.97),
    ]

    # Fit grid on fundamental triangle
    g1c = np.concatenate([np.linspace(0.005, 0.05, 5), np.linspace(0.08, 0.5, 14)])
    g2c = np.concatenate([np.linspace(0.005, 0.05, 5), np.linspace(0.08, 0.92, 20), np.linspace(0.95, 0.995, 5)])
    aac, bbc = np.meshgrid(g1c, g2c, indexing="ij")
    tric = (bbc >= aac) & (bbc <= 1.0 - aac)
    a_c, b_c = aac[tric], bbc[tric]

    # Dense eval grid
    g1d = np.concatenate([np.linspace(1e-4, 0.02, 10), np.linspace(0.02, 0.5, 36)])
    g2d = np.concatenate([np.linspace(1e-4, 0.02, 10), np.linspace(0.02, 0.98, 50), np.linspace(0.98, 1.0 - 1e-4, 10)])
    aad, bbd = np.meshgrid(g1d, g2d, indexing="ij")
    trid = (bbd >= aad) & (bbd <= 1.0 - aad)
    a_d, b_d = aad[trid], bbd[trid]

    for name in ("r0465", "r0723", "r0820"):
        d = json.loads((BUNDLE / "anchors" / f"phi_ell_cert_{name}.json").read_text())
        sp_d = d["spec"]
        r_f = float(Q(sp_d["r"]))
        r_sb = float(Q(d["params"]["r_sb_hi"]))
        print("\n" + "=" * 95)
        print(f"ANCHOR {name} (r = {r_f:.4f}, dictator = {(1-r_f)/4:.6f})")
        print("=" * 95)

        # 1. Pointwise asymmetric polynomial envelope (deg 4 and deg 6!)
        print("\n[1] POINTWISE ASYMMETRIC POLYNOMIAL ENVELOPE max_{P in C_d} P(a, b) vs Phi_tilde_r:")
        cone4 = build_asym_poly_sos_cone(r_f, deg=4, symmetric_swap=False, use_cross=True)
        cone6 = build_asym_poly_sos_cone(r_f, deg=6, symmetric_swap=False, use_cross=True)
        res4 = solve_pointwise_envelope(cone4, test_pts)
        res6 = solve_pointwise_envelope(cone6, test_pts)
        print(f"  {'(a, b)':<12} {'Phi_ref':>10} {'Spec_d2':>10} {'Env_d4':>10} {'d4-ref':>10} {'Env_d6':>10} {'d6-ref':>10}")
        for (a0, b0), r4, r6 in zip(test_pts, res4, res6):
            pref = float(P2B.eval_anchor_phi_tilde(sp_d, r_sb, np.array([a0]), np.array([b0]))[3][0])
            spec2 = max(0.0, a0 + b0 - 1.0, a0 * b0 - r_f * math.sqrt(a0 * (1 - a0) * b0 * (1 - b0)))
            print(f"  ({a0:4.2f},{b0:4.2f}) {pref:10.6f} {spec2:10.6f} {r4[2]:10.6f} {r4[2]-pref:+10.2e} {r6[2]:10.6f} {r6[2]-pref:+10.2e}", flush=True)

        # 2. AsymMaxPoly: 1 single swap-sym asymmetric poly P_+ + complement mirror P_-
        print("\n[2] AsymMaxPoly: max(P_+, P_-, 0, a+b-1) [AND +Phi_SB] [SINGLE 4D SOS CERTIFICATE!]:")
        _, ph_me_c, psb_c, pt_c = P2B.eval_anchor_phi_tilde(sp_d, r_sb, a_c, b_c)
        _, ph_me_d, psb_d, pt_d = P2B.eval_anchor_phi_tilde(sp_d, r_sb, a_d, b_d)
        act_c = ph_me_c > psb_c
        for deg in (4, 6, 8):
            c_sym = build_asym_poly_sos_cone(r_f, deg=deg, symmetric_swap=True, use_cross=(deg <= 6))
            # (a) Pure polynomial (NO Phi_SB!)
            c_p, dt, st, opt_def = solve_asym_max_poly(c_sym, a_c, b_c, pt_c)
            if c_p is None:
                print(f"  deg={deg}: FAILED ({st})", flush=True)
                continue
            p_plus = eval_asym_design(a_d, b_d, c_sym["p_mons"], True) @ c_p
            p_minus = eval_asym_design(1.0 - a_d, 1.0 - b_d, c_sym["p_mons"], True) @ c_p + (a_d + b_d - 1.0)
            p_max = np.maximum.reduce([p_plus, p_minus, np.zeros_like(a_d), a_d + b_d - 1.0])
            p_max_sb = np.maximum(p_max, psb_d)
            max_def = float(np.max(pt_d - p_max))
            max_def_sb = float(np.max(pt_d - p_max_sb))
            # (b) Also fit specifically on Omega_act (for max(P_+, P_-, Phi_SB))!
            c_p_act, dt2, st2, _ = solve_asym_max_poly(c_sym, a_c[act_c], b_c[act_c], pt_c[act_c])
            def_act_sb = math.inf
            if c_p_act is not None:
                pp2 = eval_asym_design(a_d, b_d, c_sym["p_mons"], True) @ c_p_act
                pm2 = eval_asym_design(1.0 - a_d, 1.0 - b_d, c_sym["p_mons"], True) @ c_p_act + (a_d + b_d - 1.0)
                def_act_sb = float(np.max(pt_d - np.maximum.reduce([pp2, pm2, psb_d])))
            # (c) Boosted K=3 MaxKPoly (ZERO Phi_SB!): iteratively fit top-deficit points!
            p_env_k = p_max.copy()
            p_env_c = np.maximum.reduce([
                eval_asym_design(a_c, b_c, c_sym["p_mons"], True) @ c_p,
                eval_asym_design(1.0 - a_c, 1.0 - b_c, c_sym["p_mons"], True) @ c_p + (a_c + b_c - 1.0),
                np.zeros_like(a_c), a_c + b_c - 1.0,
            ])
            for k_boost in range(2):
                def_c = pt_c - p_env_c
                thresh = float(np.quantile(def_c, 0.70))
                sub = def_c >= thresh
                ck, _, _, _ = solve_asym_max_poly(c_sym, a_c[sub], b_c[sub], pt_c[sub])
                if ck is not None:
                    ppk_d = eval_asym_design(a_d, b_d, c_sym["p_mons"], True) @ ck
                    pmk_d = eval_asym_design(1.0 - a_d, 1.0 - b_d, c_sym["p_mons"], True) @ ck + (a_d + b_d - 1.0)
                    p_env_k = np.maximum.reduce([p_env_k, ppk_d, pmk_d])
                    ppk_c = eval_asym_design(a_c, b_c, c_sym["p_mons"], True) @ ck
                    pmk_c = eval_asym_design(1.0 - a_c, 1.0 - b_c, c_sym["p_mons"], True) @ ck + (a_c + b_c - 1.0)
                    p_env_c = np.maximum.reduce([p_env_c, ppk_c, pmk_c])
            max_def_k3 = float(np.max(pt_d - p_env_k))
            max_def_k3_sb = float(np.max(pt_d - np.maximum(p_env_k, psb_d)))
            print(f"  deg={deg} (n_p={len(c_sym['p_mons']):2d}, eq={c_sym['n_eq']:3d}, solve={dt:5.2f}s): "
                  f"K1={max_def:.3e} | K1+SB={max_def_sb:.3e} | act+SB={def_act_sb:.3e} | "
                  f"K3={max_def_k3:.3e} | K3+SB={max_def_k3_sb:.3e}", flush=True)

        # 3. KinkPoly: 4-cell piecewise polynomial SOS c*P(a,b) + (1-c)*M_0(a,b)
        print("\n[3] KinkPoly: c*P(a,b) + (1-c)*M_0(a,b) [6-CELL PIECEWISE-POLY 4D SOS!]:")
        for D in (2, 3):
            q_val, alpha_val, mons_q, kinfo = solve_kink_poly_4cell(r_f, D, a_c, b_c, pt_c)
            if q_val is None:
                print(f"  deg={2*D}: FAILED {kinfo}", flush=True)
                continue
            s_d = a_d + b_d - 1.0
            d_d = a_d - b_d
            psi_d = 0.5 * s_d + P2B.eval_Q_design(s_d, d_d, mons_q) @ q_val + 0.5 * alpha_val * np.abs(s_d)
            psi_d = np.maximum(psi_d, np.maximum(0.0, s_d))
            max_def = float(np.max(pt_d - psi_d))
            max_gain = float(np.max(psi_d - pt_d))
            alphas = np.linspace(0.0, 1.0, 1001)
            u_diff = -math.inf
            u_diff_half = -math.inf
            for mu in (0.05, 0.15, 0.30, 0.50, 0.70, 0.85, 0.95):
                aa = np.full_like(alphas, 1.0 - mu)
                _, _, _, pr = P2B.eval_anchor_phi_tilde(sp_d, r_sb, aa, alphas)
                ss = aa + alphas - 1.0
                dd = aa - alphas
                ps = 0.5 * ss + P2B.eval_Q_design(ss, dd, mons_q) @ q_val + 0.5 * alpha_val * np.abs(ss)
                ps = np.maximum(ps, np.maximum(0.0, ss))
                for tau in (0.55, 0.65, 0.75, 0.85, 0.90, 0.95, 0.98):
                    df = float(np.max((1.0 - tau) * alphas - ps) - np.max((1.0 - tau) * alphas - pr))
                    if df > u_diff: u_diff = df
                    if abs(mu - 0.5) < 1e-9 and df > u_diff_half: u_diff_half = df
            print(f"  deg={2*D} (c={kinfo['c']:.4f}, solve={kinfo['solve']:5.2f}s, {kinfo['status'][:7]}): "
                  f"max_def={max_def:+.3e} max_gain={max_gain:+.3e} | max(U-U_ref)={u_diff:+.3e} (mu=0.5:{u_diff_half:+.3e})", flush=True)


if __name__ == "__main__":
    main()
