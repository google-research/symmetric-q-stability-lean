# Copyright 2026 Google LLC
# Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
"""Track B2 Prototype: Path 2B (Polynomial / Rational Subsolution + Direct 4D SOS SDP).

Tests on representative anchors from refs/q9_audit_bundle/anchors/:
  1. Unconstrained approximation error of P_r(a,b) = (a+b-1)/2 + Q_r(s^2, d^2)
     (degrees 6, 8, 10, 12) and rational N(s^2, d^2)/D(s^2, d^2) against Phi_tilde_r.
  2. Direct 4D SOS SDP synthesis of globally certified P_r(a, b) = s/2 + Q_r(s^2, d^2)
     satisfying:
       - 4-corner bound: P_r(0,0) <= 0, P_r(0,1) <= 0, P_r(1,0) <= 0, P_r(1,1) <= 1
       - Global 2-point inequality: Delta_r P_r(a, b; h, k) >= 0 on ALL of [0, 1]^4
         certified by an EXACT 4D Schmuedgen/Putinar SOS identity in (x, y, H, K)!
  3. Evaluation of U_{P_r}(tau; mu) and U_{b,1,P_r}(tau; beta) vs reference Phi_tilde_r.
"""

from __future__ import annotations

import json
import math
import time
from fractions import Fraction as Q
from pathlib import Path

import cvxpy as cp
import numpy as np
from numpy.polynomial.legendre import leggauss
from scipy.special import ndtri

ROOT = Path(__file__).resolve().parent.parent
BUNDLE = ROOT / "refs/q9_audit_bundle"

# ---------------------------------------------------------------------------
# 1. Fast vectorized reference evaluator for Phi_tilde_r (accurate to ~1e-13)
# ---------------------------------------------------------------------------

_GL_NODES, _GL_WEIGHTS = leggauss(32)


def eval_lambda_gauss_neg_rho(a: np.ndarray, b: np.ndarray, rho: np.ndarray) -> np.ndarray:
    """Vectorized Lambda_{-rho}^{Gauss}(a, b) via 32-pt Gauss-Legendre Plackett quadrature."""
    a = np.asarray(a, dtype=np.float64)
    b = np.asarray(b, dtype=np.float64)
    rho = np.asarray(rho, dtype=np.float64)
    out = np.zeros(np.broadcast(a, b, rho).shape, dtype=np.float64)
    a_b, b_b, r_b = np.broadcast_arrays(a, b, rho)
    mask = (a_b > 0.0) & (b_b > 0.0) & (a_b < 1.0) & (b_b < 1.0)
    # Boundary values
    out = np.where((a_b >= 1.0), b_b, out)
    out = np.where((b_b >= 1.0), a_b, out)
    out = np.where((a_b <= 0.0) | (b_b <= 0.0), 0.0, out)
    if not np.any(mask):
        return out
    am = a_b[mask]
    bm = b_b[mask]
    rm = r_b[mask]
    x = ndtri(am)
    y = ndtri(bm)
    A = x * x + y * y
    B = 2.0 * x * y
    th_max = np.arcsin(rm)  # shape (N,)
    # Map [-1, 1] -> [0, th_max]
    th = 0.5 * th_max[:, None] * (_GL_NODES[None, :] + 1.0)  # (N, 32)
    s = np.sin(th)
    c2 = np.cos(th) ** 2
    integrand = np.exp(-(A[:, None] + B[:, None] * s) / (2.0 * c2))
    integral = 0.5 * th_max * (integrand @ _GL_WEIGHTS)
    out[mask] = am * bm - integral / (2.0 * math.pi)
    return out


def eval_anchor_phi_tilde(spec: dict, r_sb_hi: float, a: np.ndarray, b: np.ndarray):
    """Evaluate F(a, b), Phi_hat(a, b) - eps, Phi_SB(a, b), and Phi_tilde(a, b)."""
    c = float(Q(spec["c"]))
    r0 = float(Q(spec["r0"]))
    r1 = float(Q(spec["r1"]))
    au = float(Q(spec["au"]))
    av = float(Q(spec["av"]))
    d = float(Q(spec["d"]))
    eps = float(Q(spec["eps"]))

    a_b, b_b = np.broadcast_arrays(np.asarray(a, dtype=np.float64), np.asarray(b, dtype=np.float64))
    mask = (a_b > 0.0) & (b_b > 0.0) & (a_b < 1.0) & (b_b < 1.0)
    rho = np.full(a_b.shape, r0, dtype=np.float64)
    if np.any(mask):
        x = ndtri(a_b[mask])
        y = ndtri(b_b[mask])
        u = x + y
        v = x - y
        R = np.sqrt(au * u * u + av * v * v + d * d)
        rho[mask] = r0 + (r1 - r0) * np.exp(-(R - d))
    F = eval_lambda_gauss_neg_rho(a_b, b_b, rho)
    M0 = np.maximum(0.0, a_b + b_b - 1.0)
    phi_hat_m_eps = c * F + (1.0 - c) * M0 - eps
    phi_sb = eval_lambda_gauss_neg_rho(a_b, b_b, np.full_like(a_b, r_sb_hi))
    phi_tilde = np.maximum(phi_hat_m_eps, phi_sb)
    return F, phi_hat_m_eps, phi_sb, phi_tilde


# ---------------------------------------------------------------------------
# 2. Unconstrained polynomial & rational fitting of Q(s^2, d^2)
# ---------------------------------------------------------------------------

def q_monomials(deg_half: int):
    """List of (i, j) with i + j <= deg_half for Q(s^2, d^2) = sum c_{ij} (s^2)^i (d^2)^j."""
    return [(i, j) for tot in range(deg_half + 1) for i in range(tot + 1) for j in [tot - i]]


def eval_Q_design(s: np.ndarray, d: np.ndarray, mons: list[tuple[int, int]]) -> np.ndarray:
    s2 = s * s
    d2 = d * d
    cols = [(s2 ** i) * (d2 ** j) for i, j in mons]
    return np.stack(cols, axis=-1)


def fit_linf_poly(a: np.ndarray, b: np.ndarray, target: np.ndarray, deg_half: int, subtract_linear: bool = True):
    """Chebyshev (L_inf) fit of target ~ (s/2 if subtract_linear) + Q(s^2, d^2)."""
    s = a + b - 1.0
    d = a - b
    rhs = target - (0.5 * s if subtract_linear else 0.0)
    mons = q_monomials(deg_half)
    A = eval_Q_design(s, d, mons)
    c = cp.Variable(len(mons))
    t = cp.Variable()
    prob = cp.Problem(cp.Minimize(t), [A @ c - rhs <= t, rhs - A @ c <= t])
    prob.solve(solver=cp.CLARABEL)
    err = float(np.max(np.abs(A @ c.value - rhs)))
    return c.value, mons, err


def fit_linf_rational(a: np.ndarray, b: np.ndarray, target: np.ndarray, deg_n: int, deg_d: int):
    """Iteratively-weighted / bisection L_inf fit of target - s/2 ~ N(s^2, d^2) / D(s^2, d^2), D(0,0)=1."""
    s = a + b - 1.0
    d = a - b
    rhs = target - 0.5 * s
    mons_n = q_monomials(deg_n)
    mons_d = q_monomials(deg_d)[1:]  # exclude constant 1
    An = eval_Q_design(s, d, mons_n)
    Ad = eval_Q_design(s, d, mons_d)

    def feasible(eps_val: float):
        cn = cp.Variable(len(mons_n))
        cd = cp.Variable(len(mons_d))
        D_expr = 1.0 + Ad @ cd
        N_expr = An @ cn
        cons = [
            D_expr >= 0.05,
            N_expr - cp.multiply(rhs + eps_val, D_expr) <= 0,
            cp.multiply(rhs - eps_val, D_expr) - N_expr <= 0,
        ]
        prob = cp.Problem(cp.Minimize(0), cons)
        try:
            prob.solve(solver=cp.CLARABEL)
            if prob.status in (cp.OPTIMAL, cp.OPTIMAL_INACCURATE) and cn.value is not None:
                D_v = 1.0 + Ad @ cd.value
                N_v = An @ cn.value
                err = float(np.max(np.abs(N_v / D_v - rhs)))
                return True, cn.value, cd.value, err
        except Exception:
            pass
        return False, None, None, math.inf

    lo, hi = 0.0, 0.25
    best = (None, None, math.inf)
    for _ in range(22):
        mid = 0.5 * (lo + hi)
        ok, cn, cd, err = feasible(mid)
        if ok:
            hi = mid
            best = (cn, cd, err)
        else:
            lo = mid
    return best[0], best[1], mons_n, mons_d, best[2]


# ---------------------------------------------------------------------------
# 3. Direct 4D SOS SDP Synthesis for Delta_r P_r(a, b; h, k) >= 0 on [0, 1]^4
# ---------------------------------------------------------------------------

def poly_mul_dict(p1: dict, p2: dict) -> dict:
    out = {}
    for e1, v1 in p1.items():
        if v1 == 0:
            continue
        for e2, v2 in p2.items():
            if v2 == 0:
                continue
            e = (e1[0] + e2[0], e1[1] + e2[1], e1[2] + e2[2], e1[3] + e2[3])
            out[e] = out.get(e, 0.0) + v1 * v2
    return {k: v for k, v in out.items() if abs(v) > 1e-15}


def poly_add_dict(p1: dict, p2: dict, scale: float = 1.0) -> dict:
    out = dict(p1)
    for e, v in p2.items():
        out[e] = out.get(e, 0.0) + scale * v
    return {k: v for k, v in out.items() if abs(v) > 1e-15}


def poly_pow_dict(p: dict, n: int) -> dict:
    res = {(0, 0, 0, 0): 1.0}
    base = dict(p)
    while n > 0:
        if n & 1:
            res = poly_mul_dict(res, base)
        n >>= 1
        if n:
            base = poly_mul_dict(base, base)
    return res


def expand_delta_r_basis(deg_half: int, r: float):
    """Expand Delta_r( (s^2)^i * (d^2)^j ) in (x, y, H, K) coordinates where
    a = (1+x)/2, b = (1+y)/2, h = H/2, k = K/2, so s = (x+y)/2, d = (x-y)/2.
    Returns:
      mons_q: list of (i, j)
      delta_polys: list of dicts { (ix, iy, iH, iK): float }
      corner_10: list of values of basis (i, j) at (s^2=1, d^2=0) [corners (0,0),(1,1)]
      corner_01: list of values of basis (i, j) at (s^2=0, d^2=1) [corners (0,1),(1,0)]
    """
    mons_q = q_monomials(deg_half)
    # Build linear forms in (x, y, H, K)
    # s = (x+y)/2, d = (x-y)/2
    # (x+H, y+K): s_pp = (x+y+H+K)/2, d_pp = (x-y+H-K)/2
    # (x-H, y-K): s_mm = (x+y-H-K)/2, d_mm = (x-y-H+K)/2
    # (x+H, y-K): s_pm = (x+y+H-K)/2, d_pm = (x-y+H+K)/2
    # (x-H, y+K): s_mp = (x+y-H+K)/2, d_mp = (x-y-H-K)/2
    def lin(cx, cy, cH, cK):
        d = {}
        if cx: d[(1, 0, 0, 0)] = cx
        if cy: d[(0, 1, 0, 0)] = cy
        if cH: d[(0, 0, 1, 0)] = cH
        if cK: d[(0, 0, 0, 1)] = cK
        return d

    pts = [
        ((1.0 + r) / 4.0, lin(0.5, 0.5, 0.5, 0.5), lin(0.5, -0.5, 0.5, -0.5)),
        ((1.0 + r) / 4.0, lin(0.5, 0.5, -0.5, -0.5), lin(0.5, -0.5, -0.5, 0.5)),
        ((1.0 - r) / 4.0, lin(0.5, 0.5, 0.5, -0.5), lin(0.5, -0.5, 0.5, 0.5)),
        ((1.0 - r) / 4.0, lin(0.5, 0.5, -0.5, 0.5), lin(0.5, -0.5, -0.5, -0.5)),
        (-1.0,            lin(0.5, 0.5, 0.0, 0.0),  lin(0.5, -0.5, 0.0, 0.0)),
    ]
    pts_sq = [(w, poly_mul_dict(ps, ps), poly_mul_dict(pd, pd)) for w, ps, pd in pts]
    s2_pows = [[poly_pow_dict(s2, i) for i in range(deg_half + 1)] for _, s2, _ in pts_sq]
    d2_pows = [[poly_pow_dict(d2, j) for j in range(deg_half + 1)] for _, _, d2 in pts_sq]

    delta_polys = []
    corner_10 = []
    corner_01 = []
    for i, j in mons_q:
        acc = {}
        for idx_p, (w, _, _) in enumerate(pts_sq):
            term = poly_mul_dict(s2_pows[idx_p][i], d2_pows[idx_p][j])
            acc = poly_add_dict(acc, term, w)
        delta_polys.append(acc)
        corner_10.append(1.0 if j == 0 else 0.0)
        corner_01.append(1.0 if i == 0 else 0.0)
    return mons_q, delta_polys, np.array(corner_10), np.array(corner_01)


def _sym_orbit_poly(p: dict) -> list[dict]:
    """Generate the order-8 symmetry orbit of polynomial p under:
       (x, y, H, K) -> (y, x, K, H), (-x, -y, H, K), (x, y, -H, -K)."""
    def apply(poly, swap, neg_xy, neg_hk):
        out = {}
        for (ix, iy, iH, iK), v in poly.items():
            nx, ny, nH, nK = (iy, ix, iK, iH) if swap else (ix, iy, iH, iK)
            sgn = 1.0
            if neg_xy and ((nx + ny) & 1): sgn = -sgn
            if neg_hk and ((nH + nK) & 1): sgn = -sgn
            e = (nx, ny, nH, nK)
            out[e] = out.get(e, 0.0) + sgn * v
        return out

    return [apply(p, sw, nxy, nhk) for sw in (False, True) for nxy in (False, True) for nhk in (False, True)]


def _sym_canon_mon(e: tuple[int, int, int, int]) -> tuple[int, int, int, int]:
    """Canonical representative under swap (x,y,H,K) <-> (y,x,K,H) (parity already forces even xy and even HK)."""
    ix, iy, iH, iK = e
    e2 = (iy, ix, iK, iH)
    return e if e <= e2 else e2


def build_4d_sos_sdp(
    r: float,
    deg_half: int,
    a_fit: np.ndarray,
    b_fit: np.ndarray,
    target_fit: np.ndarray,
    *,
    use_cross_mults: bool = True,
    use_deg4_mults: bool = False,
    enforce_bdry_edge: bool = False,
    enforce_sep_conv: bool = False,
    weights_fit: np.ndarray | None = None,
):
    """Solve convex SDP:
         minimize  weighted max |P(a_k, b_k) - target_k|   (or maximize sum w_k P(a_k, b_k)!)
         subject to:
           P(a, b) = (a+b-1)/2 + Q(s^2, d^2), deg(P) = 2*deg_half
           Q(1, 0) <= 1/2,  Q(0, 1) <= 0   (exact 4-corner condition P(u,v) <= u*v on {0,1}^2)
           Delta_r P(x, y; H, K) = sigma_0 + sum_{orbit} avg_G( m_j * sigma_j )  (EXACT 4D SOS!)
    where all multipliers m_j >= 0 on the exact 4D polytope { |x|+|H| <= 1, |y|+|K| <= 1 }.
    """
    t0 = time.time()
    D = deg_half
    mons_q, delta_polys, c10, c01 = expand_delta_r_basis(D, r)
    n_q = len(mons_q)

    # All 4D monomials with even (ix+iy) and even (iH+iK) and iH+iK >= 2, total deg <= 2*D,
    # canonicalized under swap (x,y,H,K) <-> (y,x,K,H).
    # Note: because our SOS expression is averaged over the full order-8 group G,
    # any odd-(ix+iy) or odd-(iH+iK) monomial cancels identically, and swapped monomials
    # have identical coefficients!
    canon_mons = sorted({
        _sym_canon_mon((ix, iy, iH, iK))
        for ix in range(2 * D + 1)
        for iy in range(2 * D + 1 - ix)
        for iH in range(2 * D + 1 - ix - iy)
        for iK in range(2 * D + 1 - ix - iy - iH)
        if ((ix + iy) % 2 == 0) and ((iH + iK) % 2 == 0) and (iH + iK >= 2)
    })
    mon_idx = {m: k for k, m in enumerate(canon_mons)}
    n_eq = len(canon_mons)

    # Helper to build monomial basis of degree <= d_max with iH + iK >= 1
    def basis_hk(d_max: int):
        return [
            (ix, iy, iH, iK)
            for tot in range(1, d_max + 1)
            for ix in range(tot + 1)
            for iy in range(tot + 1 - ix)
            for iH in range(tot + 1 - ix - iy)
            for iK in [tot - ix - iy - iH]
            if iH + iK >= 1
        ]

    # Define domain multipliers (each >= 0 on |x|+|H| <= 1, |y|+|K| <= 1)
    # Linear faces: L1=1+x+H, L2=1-x-H, L3=1+x-H, L4=1-x+H, L5=1+y+K, L6=1-y-K, L7=1+y-K, L8=1-y+K
    def lin(c0, cx, cy, cH, cK):
        d = {}
        if c0: d[(0, 0, 0, 0)] = c0
        if cx: d[(1, 0, 0, 0)] = cx
        if cy: d[(0, 1, 0, 0)] = cy
        if cH: d[(0, 0, 1, 0)] = cH
        if cK: d[(0, 0, 0, 1)] = cK
        return d

    L1 = lin(1, 1, 0, 1, 0)   # 1+x+H
    L2 = lin(1, -1, 0, -1, 0) # 1-x-H
    L3 = lin(1, 1, 0, -1, 0)  # 1+x-H
    L4 = lin(1, -1, 0, 1, 0)  # 1-x+H
    L5 = lin(1, 0, 1, 0, 1)   # 1+y+K
    L6 = lin(1, 0, -1, 0, -1) # 1-y-K

    # Multiplier list: (name, poly_dict, max_basis_deg, split_by_parity)
    # Note: orbit-averaging over G (size 8) makes EVERY term G-invariant!
    # For m0 = 1 (G-invariant), sigma_0 splits into 4 exact parity blocks (pi_xy, pi_HK).
    # For m_u = L1*L3 = (1+x)^2 - H^2 (invariant under HK -> -HK), sigma splits into 2 HK-parity blocks.
    mults = []
    # (0) m0 = 1, parity-blocked into 4 blocks
    b0_all = basis_hk(D)
    for pxy in (0, 1):
        for phk in (0, 1):
            blk = [e for e in b0_all if ((e[0] + e[1]) & 1) == pxy and ((e[2] + e[3]) & 1) == phk]
            if blk:
                mults.append((f"s0_{pxy}{phk}", {(0, 0, 0, 0): 1.0}, blk))

    if D >= 2:
        b1 = basis_hk(D - 1)
        # m_w = L1*L2 = 1 - (x+H)^2 (invariant under (x,y,H,K) -> (-x,-y,-H,-K) => parity (pxy+phk) mod 2!)
        for ptot in (0, 1):
            blk = [e for e in b1 if ((e[0] + e[1] + e[2] + e[3]) & 1) == ptot]
            if blk:
                mults.append((f"w1_{ptot}", poly_mul_dict(L1, L2), blk))
        # m_u = L1*L3 = (1+x)^2 - H^2 (invariant under (H,K)->(-H,-K) => phk parity!)
        for phk in (0, 1):
            blk = [e for e in b1 if ((e[2] + e[3]) & 1) == phk]
            if blk:
                mults.append((f"u1_{phk}", poly_mul_dict(L1, L3), blk))
        if use_cross_mults:
            # Cross-variable degree-2 faces: L1*L5 = (1+x+H)(1+y+K) and L1*L6 = (1+x+H)(1-y-K)
            # Note: under G, L1*L5 and L1*L7 etc. cover ALL cross-variable linear products!
            # Wait: check orbits of {L1..L4} x {L5..L8}:
            # L1*L5 = (1+x+H)(1+y+K): under (-x,-y,H,K) -> L4*L8; under (x,y,-H,-K) -> L3*L7; under both -> L2*L6 (same sign of x*y and H*K)
            # L1*L6 = (1+x+H)(1-y-K): covers opposite sign of x*y and H*K!
            # L1*L7 = (1+x+H)(1+y-K): covers same sign x*y, opposite sign H*K!
            L7 = lin(1, 0, 1, 0, -1)
            mults.append(("c15", poly_mul_dict(L1, L5), b1))
            mults.append(("c16", poly_mul_dict(L1, L6), b1))
            mults.append(("c17", poly_mul_dict(L1, L7), b1))

    if use_deg4_mults and D >= 3:
        b2 = basis_hk(D - 2)
        # w1*w2 = ((1-x)^2-H^2)((1+x)^2-H^2) (G_xy, G_hk invariant -> 4 parity blocks!)
        w12 = poly_mul_dict(poly_mul_dict(L1, L2), poly_mul_dict(L3, L4))
        for pxy in (0, 1):
            for phk in (0, 1):
                blk = [e for e in b2 if ((e[0] + e[1]) & 1) == pxy and ((e[2] + e[3]) & 1) == phk]
                if blk:
                    mults.append((f"w12_{pxy}{phk}", w12, blk))
        # w1*w3 = (1-(x+H)^2)(1-(y+K)^2)
        w13 = poly_mul_dict(poly_mul_dict(L1, L2), poly_mul_dict(L5, L6))
        for ptot in (0, 1):
            blk = [e for e in b2 if ((e[0] + e[1] + e[2] + e[3]) & 1) == ptot]
            if blk:
                mults.append((f"w13_{ptot}", w13, blk))

    # Build sparse coefficient mapping from each PSD Gram matrix entry to canon_mons!
    # Under orbit averaging avg_G( m * (v^T G v) ):
    # For a single entry (a, b) with monomial product e_ab = e_a + e_b,
    # m * x^{e_ab} has terms e_tot = e_m + e_a + e_b.
    # Averaging over G:
    #   - Only terms with (ix+iy) even AND (iH+iK) even survive!
    #   - Each surviving term contributes equally to e_tot and swap(e_tot):
    #     if e_tot == swap(e_tot), weight in canon_mon is 1;
    #     if e_tot != swap(e_tot), averaging (e_tot + swap(e_tot))/2 puts 1/2 on each,
    #     so the coefficient of canon_mon (which represents the coefficient of ONE of the two identical monomials) is 1/2!
    G_vars = []
    # For each canon_mon k, accumulate sparse linear combination of G_vars entries
    import scipy.sparse as sp

    # Build flattened vector of all symmetric upper-triangle variables? No, cvxpy handles
    # linear combinations of PSD matrix variables cleanly via sparse matrix @ vec(G)!
    # Let's build one sparse matrix A_blk of shape (n_eq, m*m) per Gram block!
    A_blocks = []
    block_sizes = []
    for name, m_poly, basis in mults:
        m = len(basis)
        block_sizes.append((name, m))
        G = cp.Variable((m, m), PSD=True)
        G_vars.append(G)
        rows = []
        cols = []
        vals = []
        m_items = list(m_poly.items())
        for i1 in range(m):
            e1 = basis[i1]
            for i2 in range(m):
                e2 = basis[i2]
                col = i1 * m + i2  # matches cp.vec(G, order='C')
                sx, sy, sH, sK = e1[0] + e2[0], e1[1] + e2[1], e1[2] + e2[2], e1[3] + e2[3]
                for (mx, my, mH, mK), mv in m_items:
                    tx, ty, tH, tK = sx + mx, sy + my, sH + mH, sK + mK
                    if ((tx + ty) & 1) or ((tH + tK) & 1):
                        continue
                    e_tot = (tx, ty, tH, tK)
                    ec = _sym_canon_mon(e_tot)
                    k = mon_idx.get(ec)
                    if k is None:
                        continue
                    # Under swap averaging: if e_tot != swap(e_tot), avg puts 0.5 on ec and 0.5 on swap(ec)
                    fac = 1.0 if (tx == ty and tH == tK) else 0.5
                    rows.append(k)
                    cols.append(col)
                    vals.append(mv * fac)
        A_sp = sp.csc_matrix((vals, (rows, cols)), shape=(n_eq, m * m))
        A_blocks.append(A_sp)

    # LHS matrix for Delta_r P in terms of c_q (shape n_eq x n_q)
    M_delta = np.zeros((n_eq, n_q), dtype=np.float64)
    for j, dp in enumerate(delta_polys):
        for e, v in dp.items():
            ec = _sym_canon_mon(e)
            k = mon_idx[ec]
            # Wait: dp is ALREADY G-invariant, so dp[ec] == dp[swap(ec)]!
            # Only set once when e == ec!
            if e == ec:
                M_delta[k, j] = v

    c_q = cp.Variable(n_q)
    sos_lhs = sum(A_sp @ cp.vec(G, order="C") for A_sp, G in zip(A_blocks, G_vars))
    cons = [
        M_delta @ c_q == sos_lhs,
        c10 @ c_q <= 0.5,
        c01 @ c_q <= 0.0,
    ]

    # Fit objective: minimize max |P(a_fit, b_fit) - target_fit| (or one-sided: maximize P <= target?
    # WAIT: in Lorenz bounds, LARGER P is ALWAYS BETTER! If P >= Phi_tilde, that's EVEN BETTER than Phi_tilde!
    # Only P < Phi_tilde hurts! So minimize max_k (target_k - P(a_k, b_k))_+ !!)
    s_f = a_fit + b_fit - 1.0
    d_f = a_fit - b_fit
    A_fit = eval_Q_design(s_f, d_f, mons_q)
    rhs_fit = target_fit - 0.5 * s_f

    # Optional: enforce P(0, b) <= 0 on edge grid (nice for monotonicity/cleanliness)
    if enforce_bdry_edge:
        b_edge = np.linspace(0.0, 1.0, 41)
        s_e = b_edge - 1.0
        d_e = -b_edge
        A_edge = eval_Q_design(s_e, d_e, mons_q)
        cons.append(0.5 * s_e + A_edge @ c_q <= 0.0)

    # Optional: enforce separate convexity P_aa >= 0, supermodularity P_ab >= 0 on grid (test)
    if enforce_sep_conv:
        # Just grid-check or linear constraint on 2D grid (exact 2D SOS could also be added)
        pass

    t_gap = cp.Variable()
    if weights_fit is not None:
        cons.append(cp.multiply(weights_fit, rhs_fit - A_fit @ c_q) <= t_gap)
    else:
        cons.append(rhs_fit - A_fit @ c_q <= t_gap)
    # Also tiny L1/L2 regularization or just minimize t_gap (one-sided deficit below Phi_tilde!)
    prob = cp.Problem(cp.Minimize(t_gap), cons)
    t_build = time.time() - t0
    t_s0 = time.time()
    prob.solve(solver=cp.CLARABEL, tol_gap_abs=1e-10, tol_gap_rel=1e-10, tol_feas=1e-10)
    t_solve = time.time() - t_s0

    info = {
        "status": prob.status,
        "deg": 2 * D,
        "n_q": n_q,
        "n_eq": n_eq,
        "blocks": block_sizes,
        "build_sec": round(t_build, 2),
        "solve_sec": round(t_solve, 2),
        "opt_deficit": float(t_gap.value) if t_gap.value is not None else math.inf,
    }
    if c_q.value is None:
        return None, mons_q, info

    c_val = np.array(c_q.value, dtype=np.float64)
    # Verify exact polynomial residual and Gram eigenvalues!
    sos_vec = sum(A_sp @ G.value.reshape(-1) for A_sp, G in zip(A_blocks, G_vars))
    poly_res = float(np.max(np.abs(M_delta @ c_val - sos_vec)))
    min_eig = min(float(np.min(np.linalg.eigvalsh(0.5 * (G.value + G.value.T)))) for G in G_vars)
    info["poly_res"] = poly_res
    info["min_eig"] = min_eig
    info["P_00"] = float(-0.5 + c10 @ c_val)
    info["P_01"] = float(c01 @ c_val)
    info["P_half"] = float(c_val[0])
    info["dict_lim"] = (1.0 - r) / 4.0
    return c_val, mons_q, info


def eval_P(c_val: np.ndarray, mons_q: list[tuple[int, int]], a: np.ndarray, b: np.ndarray) -> np.ndarray:
    s = a + b - 1.0
    d = a - b
    return 0.5 * s + eval_Q_design(s, d, mons_q) @ c_val


def check_delta_r_grid(c_val: np.ndarray, mons_q: list[tuple[int, int]], r: float, n_rand: int = 200000) -> float:
    """Monte Carlo + boundary stress check of min Delta_r P(a, b; h, k) on [0, 1]^4."""
    rng = np.random.default_rng(42)
    # Uniform on [0, 1]^2, then h in [-min(a,1-a), min(a,1-a)], k in [-min(b,1-b), min(b,1-b)]
    a = rng.uniform(0.0, 1.0, n_rand)
    b = rng.uniform(0.0, 1.0, n_rand)
    h_max = np.minimum(a, 1.0 - a)
    k_max = np.minimum(b, 1.0 - b)
    # Mix interior and extreme (h, k)
    u1 = rng.uniform(-1.0, 1.0, n_rand)
    u2 = rng.uniform(-1.0, 1.0, n_rand)
    # Force 20% onto extreme corners h = +/- h_max, k = +/- k_max
    u1[: n_rand // 5] = np.sign(u1[: n_rand // 5])
    u2[: n_rand // 5] = np.sign(u2[: n_rand // 5])
    h = u1 * h_max
    k = u2 * k_max
    val = (
        0.25 * (1.0 + r) * (eval_P(c_val, mons_q, a + h, b + k) + eval_P(c_val, mons_q, a - h, b - k))
        + 0.25 * (1.0 - r) * (eval_P(c_val, mons_q, a + h, b - k) + eval_P(c_val, mons_q, a - h, b + k))
        - eval_P(c_val, mons_q, a, b)
    )
    return float(np.min(val))


def compare_U_curves(spec: dict, r_sb_hi: float, c_val: np.ndarray, mons_q: list[tuple[int, int]]):
    """Compare U_P(tau; mu) vs U_{Phi_tilde}(tau; mu) on a representative grid of (tau, mu)."""
    alphas = np.linspace(0.0, 1.0, 1001)
    mus = [0.05, 0.15, 0.30, 0.50, 0.70, 0.85, 0.95]
    taus = [0.55, 0.65, 0.75, 0.85, 0.90, 0.95, 0.98]
    max_diff = -math.inf
    max_diff_half = -math.inf
    worst_pt = None
    for mu in mus:
        a_arr = np.full_like(alphas, 1.0 - mu)
        _, _, _, phi_ref = eval_anchor_phi_tilde(spec, r_sb_hi, a_arr, alphas)
        p_raw = eval_P(c_val, mons_q, a_arr, alphas)
        # Note: max(P_r, 0, a+b-1) is ALSO globally valid!
        m0 = np.maximum(0.0, a_arr + alphas - 1.0)
        p_max = np.maximum(p_raw, m0)
        for tau in taus:
            u_ref = float(np.max((1.0 - tau) * alphas - phi_ref))
            u_p = float(np.max((1.0 - tau) * alphas - p_max))
            diff = u_p - u_ref
            if diff > max_diff:
                max_diff = diff
                worst_pt = (mu, tau, u_ref, u_p)
            if abs(mu - 0.50) < 1e-9 and diff > max_diff_half:
                max_diff_half = diff
    return max_diff, max_diff_half, worst_pt


def run_benchmark():
    test_names = ["r0465", "r0530", "r0620", "r0723", "r0800", "r0820"]

    # Dense 2D grid on fundamental triangle {0 <= a <= 1/2, a <= b <= 1-a} (by exact symmetry!)
    g1 = np.concatenate([np.linspace(1e-4, 0.02, 12), np.linspace(0.02, 0.5, 40)])
    g2 = np.concatenate([np.linspace(1e-4, 0.02, 12), np.linspace(0.02, 0.98, 60), np.linspace(0.98, 1.0 - 1e-4, 12)])
    aa, bb = np.meshgrid(g1, g2, indexing="ij")
    tri = (bb >= aa) & (bb <= 1.0 - aa)
    a_tri = aa[tri]
    b_tri = bb[tri]
    print(f"Fundamental triangle grid points: {len(a_tri)}", flush=True)

    print("\n" + "=" * 90)
    print("PART A: UNCONSTRAINED L_inf APPROXIMATION TO Phi_tilde_r (AND SMOOTH F_r) ON [0,1]^2")
    print("=" * 90)
    for name in test_names:
        d = json.loads((BUNDLE / "anchors" / f"phi_ell_cert_{name}.json").read_text())
        sp = d["spec"]
        r_f = float(Q(sp["r"]))
        r_sb = float(Q(d["params"]["r_sb_hi"]))
        a_cut = float(Q(d["params"]["a_cut"]))
        F, ph_me, psb, ptilde = eval_anchor_phi_tilde(sp, r_sb, a_tri, b_tri)
        act = ph_me > psb
        in_cut = (a_tri >= a_cut) & (b_tri <= 1.0 - a_cut)

        row_str = f"{name} (r={r_f:.4f}, act={np.sum(act):4d}/{len(a_tri)}):"
        for D in (3, 4, 5, 6):
            _, _, err_all = fit_linf_poly(a_tri, b_tri, ptilde, D)
            _, _, err_act = fit_linf_poly(a_tri[act], b_tri[act], ptilde[act], D)
            _, _, err_F = fit_linf_poly(a_tri[act], b_tri[act], F[act], D)
            row_str += f" | d{2*D}: all={err_all:.2e} act={err_act:.2e} F={err_F:.2e}"
        print(row_str, flush=True)
        # Also test rational (degN=6, degD=2) and (degN=8, degD=2) on active set
        _, _, _, _, rerr_62 = fit_linf_rational(a_tri[act], b_tri[act], ptilde[act], 3, 1)
        _, _, _, _, rerr_82 = fit_linf_rational(a_tri[act], b_tri[act], ptilde[act], 4, 1)
        _, _, _, _, rerr_all_62 = fit_linf_rational(a_tri, b_tri, ptilde, 3, 1)
        print(f"    Rational Q=N/D: act(6/2)={rerr_62:.2e}, act(8/2)={rerr_82:.2e}, all(6/2)={rerr_all_62:.2e}", flush=True)

    print("\n" + "=" * 90)
    print("PART B: DIRECT 4D SOS SDP SYNTHESIS OF GLOBALLY VALID P_r(a,b) (Path 2B-SinglePoly)")
    print("  Enforces EXACT 4D SOS Delta_r P_r >= 0 on ALL of [0,1]^4 + P_r(u,v) <= u*v on {0,1}^2")
    print("=" * 90)
    # Use a coarser fit grid (350 pts) for fast SDP solve
    g1c = np.concatenate([np.linspace(0.002, 0.05, 6), np.linspace(0.06, 0.5, 16)])
    g2c = np.concatenate([np.linspace(0.002, 0.05, 6), np.linspace(0.06, 0.94, 24), np.linspace(0.95, 0.998, 6)])
    aac, bbc = np.meshgrid(g1c, g2c, indexing="ij")
    tric = (bbc >= aac) & (bbc <= 1.0 - aac)
    a_c, b_c = aac[tric], bbc[tric]
    print(f"SDP fit grid points: {len(a_c)}", flush=True)

    for name in test_names:
        d = json.loads((BUNDLE / "anchors" / f"phi_ell_cert_{name}.json").read_text())
        sp = d["spec"]
        r_f = float(Q(sp["r"]))
        r_sb = float(Q(d["params"]["r_sb_hi"]))
        _, ph_me, psb, ptilde_c = eval_anchor_phi_tilde(sp, r_sb, a_c, b_c)
        print(f"\n--- Anchor {name} (r = {r_f:.4f}, dictator (1-r)/4 = {(1-r_f)/4:.6f}, Phi_tilde(1/2,1/2) = {float(eval_anchor_phi_tilde(sp, r_sb, np.array([0.5]), np.array([0.5]))[3][0]):.6f}) ---", flush=True)
        for D in (2, 3, 4, 5):
            c_val, mons_q, info = build_4d_sos_sdp(
                r_f, D, a_c, b_c, ptilde_c,
                use_cross_mults=True,
                use_deg4_mults=(D >= 4),
            )
            if c_val is None:
                print(f"  deg={2*D:2d}: FAILED status={info['status']} ({info['solve_sec']}s)", flush=True)
                continue
            min_dr = check_delta_r_grid(c_val, mons_q, r_f, n_rand=100000)
            # Check deficit on dense triangle grid against max(P_r, M0)
            _, _, _, ptilde_d = eval_anchor_phi_tilde(sp, r_sb, a_tri, b_tri)
            p_raw_d = eval_P(c_val, mons_q, a_tri, b_tri)
            m0_d = np.maximum(0.0, a_tri + b_tri - 1.0)
            p_max_d = np.maximum(p_raw_d, m0_d)
            max_def_d = float(np.max(ptilde_d - p_max_d))
            max_gain_d = float(np.max(p_max_d - ptilde_d))
            u_diff, u_diff_half, wpt = compare_U_curves(sp, r_sb, c_val, mons_q)
            print(
                f"  deg={2*D:2d} (n_q={info['n_q']:2d}, eq={info['n_eq']:3d}, solve={info['solve_sec']:5.2f}s): "
                f"status={info['status'][:7]} | P(1/2,1/2)={info['P_half']:.6f} | "
                f"max_def={max_def_d:+.3e} max_gain={max_gain_d:+.3e} | "
                f"max(U_P-U_ref)={u_diff:+.3e} (mu=0.5:{u_diff_half:+.3e}) | "
                f"res={info['poly_res']:.1e} eig={info['min_eig']:.1e} minDr={min_dr:.1e}",
                flush=True,
            )


if __name__ == "__main__":
    run_benchmark()
