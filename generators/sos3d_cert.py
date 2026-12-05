# Copyright 2026 Google LLC
# Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
"""Exact-rational affine (a, b) certification engines for YuQ9 3D positivity R&D:
  1. Full & Lazy Lorenz hinge-slicing in affine (a, b)
  2. Direct 3D barycentric-triangle x y-Bernstein BnB
  3. 2D + 1D Vertex-Secant Separation (2D barycentric Bernstein OR 2D Rational Simplex-SOS + 1D Bernstein/SOS)
  4. Direct 3D Newton-polytope Rational Putinar/SOS (for comparison)
  5. Exact Kronecker KPack bit-width & evaluation timing calibration
"""
from __future__ import annotations

import math
import time
from dataclasses import dataclass, field
from fractions import Fraction as Q
from math import comb, isqrt, lcm
from typing import Literal, Sequence

import cvxpy as cp
import numpy as np

from sos3d_geom import (
    BASE_TRIANGLE,
    Line,
    Point,
    Polygon,
    Triangle,
    bisect_triangle_longest_edge,
    eval_line,
    poly_area2,
    slice_domain_by_lines,
    split_triangle_by_line,
    triangulate_polygon,
)
from sos3d_poly import (
    LeafAffineState,
    Poly1D,
    Poly2D,
    add_linear_to_poly2d,
    add_poly1d,
    add_poly2d,
    build_3d_homog_tri_seg,
    get_y_segments_for_state,
    poly1d_to_homog_int,
    poly2d_to_homog_tri_int,
    poly2d_to_homog_tri_q,
    prove_1d_pos_homog,
    prove_2d_tri_pos_homog,
    prove_3d_tri_seg_pos_homog,
    split_3d_homog_edge,
    split_3d_homog_y,
    split_homog_1d,
    split_homog_tri_edge,
    tri_monomial_index,
    verify_tail_affine_jge1,
)


# ---------------------------------------------------------------------------
# Helpers: RHC linear tangent and Hinge folding/bounding on a triangle
# ---------------------------------------------------------------------------

def rhc_tangent_on_tri(
    rhcs: Sequence[tuple[Line, Q]],
    tri: Triangle,
    s_bits: int = 16,
) -> tuple[Poly2D, Q]:
    """Build exact sound linear lower bound on -sum w_j * sqrt(R_j(a, b)) over tri:
    Using sqrt(X) <= (X + s^2) / (2s) for any rational s > 0.
    Returns (linear_poly2d, max_approx_err_est)."""
    out: Poly2D = {}
    max_err = Q(0)
    s_den = 1 << s_bits
    for line, w in rhcs:
        vals = [eval_line(line, v) for v in tri]
        lo = min(vals)
        hi = max(vals)
        if hi <= 0:
            continue
        mid = (max(Q(0), lo) + hi) / 2
        if mid <= 0:
            mid = hi
        # Rational s >= sqrt(mid)
        num = mid.numerator * (s_den * s_den)
        m = isqrt(num // mid.denominator)
        if m * m * mid.denominator < num:
            m += 1
        s = Q(max(1, m), s_den)
        # -w * (R + s^2) / (2s) = (-w/(2s)) * R + (-w*s/2)
        c0, ca, cb = line
        fac = -w / (2 * s)
        out = add_linear_to_poly2d(out, (c0 + s * s, ca, cb), fac)
        # Rough upper error at endpoints
        err_hi = w * ((hi + s * s) / (2 * s) - Q(isqrt(hi.numerator * 10**8 // hi.denominator), 10**4))
        if err_hi > max_err:
            max_err = err_hi
    return out, max_err


def classify_hinges_on_tri(
    hinges: Sequence[tuple[Line, Q]],
    tri: Triangle,
) -> tuple[Poly2D, list[tuple[Line, Q, Q, Q]]]:
    """Classify Lorenz hinges on tri:
      - hi <= 0: drop (exact)
      - lo >= 0: fold into Poly2D (exact)
      - lo < 0 < hi: return in crossing list as (line, w, lo, hi).
    """
    folded: Poly2D = {}
    crossing: list[tuple[Line, Q, Q, Q]] = []
    for line, w in hinges:
        vals = [eval_line(line, v) for v in tri]
        lo, hi = min(vals), max(vals)
        if hi <= 0:
            continue
        if lo >= 0:
            folded = add_linear_to_poly2d(folded, line, w)
        else:
            crossing.append((line, w, lo, hi))
    return folded, crossing


def linearize_crossing_hinges(
    crossing: Sequence[tuple[Line, Q, Q, Q]],
    theta_bits: int = 8,
) -> Poly2D:
    """Exact sound linear minorant sum w_i * theta_i * L_i(a, b) <= sum w_i * max(0, L_i(a, b)),
    valid for ANY theta_i in [0, 1] (choosing theta_i = floor(2^b * hi / (hi - lo)) / 2^b)."""
    out: Poly2D = {}
    scale = 1 << theta_bits
    for line, w, lo, hi in crossing:
        # theta in [0, 1]
        ratio = hi / (hi - lo)
        num = (ratio.numerator * scale) // ratio.denominator
        num = max(0, min(scale, num))
        theta = Q(num, scale)
        if theta > 0:
            out = add_linear_to_poly2d(out, line, w * theta)
    return out


# ---------------------------------------------------------------------------
# 1. Exact Rational 2D Simplex-SOS (LDL^T + Nonneg Bernstein Remainder)
# ---------------------------------------------------------------------------

_SIMP_SOS_CACHE: dict[int, tuple] = {}


def _get_simplex_sos_basis(deg: int):
    """Precompute monomial bases and incidence maps for homogeneous degree-deg simplex SOS:
       H(u,v,w) = m_{d/2}^T Q_0 m_{d/2} + (uv m_{d/2-1}^T Q_uv m_{d/2-1} + cyc) + R(u,v,w)
    For even deg (e.g. 8, 6, 4, 2).
    """
    if deg in _SIMP_SOS_CACHE:
        return _SIMP_SOS_CACHE[deg]
    assert deg % 2 == 0 and deg >= 2
    half = deg // 2
    idxs_d = tri_monomial_index(deg)
    pos_d = {t: i for i, t in enumerate(idxs_d)}
    m0 = tri_monomial_index(half)          # size (half+1)(half+2)/2
    m2 = tri_monomial_index(half - 1)      # size half*(half+1)/2

    # Build exact sparse index lists for each output monomial k in 0..len(idxs_d)-1
    # term_maps[k] = (list of (r, c) in Q0, list in Quv, list in Qvw, list in Qwu)
    n_d = len(idxs_d)
    maps0: list[list[tuple[int, int]]] = [[] for _ in range(n_d)]
    for r, (i1, j1, k1) in enumerate(m0):
        for c, (i2, j2, k2) in enumerate(m0):
            maps0[pos_d[(i1 + i2, j1 + j2, k1 + k2)]].append((r, c))

    shifts = ((1, 1, 0), (0, 1, 1), (1, 0, 1))
    maps_s: list[list[list[tuple[int, int]]]] = [[[] for _ in range(n_d)] for _ in range(3)]
    for s_idx, (si, sj, sk) in enumerate(shifts):
        for r, (i1, j1, k1) in enumerate(m2):
            for c, (i2, j2, k2) in enumerate(m2):
                maps_s[s_idx][pos_d[(i1 + i2 + si, j1 + j2 + sj, k1 + k2 + sk)]].append((r, c))

    # Build numpy projection matrices for ultra-fast CVXPY matrix-vector constraints
    n0 = len(m0)
    n2 = len(m2)
    # Build coefficient matrices A0 (n_d x n0^2) and As[s] (n_d x n2^2)
    import scipy.sparse as sp
    rows, cols = [], []
    for k, pairs in enumerate(maps0):
        for r, c in pairs:
            rows.append(k)
            cols.append(r * n0 + c)
    A0 = sp.csc_matrix((np.ones(len(rows)), (rows, cols)), shape=(n_d, n0 * n0))
    As = []
    for s_idx in range(3):
        rs, cs = [], []
        for k, pairs in enumerate(maps_s[s_idx]):
            for r, c in pairs:
                rs.append(k)
                cs.append(r * n2 + c)
        As.append(sp.csc_matrix((np.ones(len(rs)), (rs, cs)), shape=(n_d, n2 * n2)))

    res = (idxs_d, m0, m2, maps0, maps_s, A0, As)
    _SIMP_SOS_CACHE[deg] = res
    return res


@dataclass
class ExactSOS2DCert:
    passed: bool
    deg: int
    n_squares: int = 0
    scale_bits: int = 0
    kpack_slot_bits: int = 0
    solve_ms: float = 0.0
    reason: str = ""


def _round_psd_factors(Q_mat: np.ndarray, bits: int, eig_tol: float = 1e-11) -> list[tuple[int, list[int]]]:
    """Eigendecompose symmetric Q_mat -> list of (d_int > 0, p_int_vec) such that
       Q_mat ≈ (1 / 2^(3*bits)) * sum d_int * p_int p_int^T.
    Wait: keep common denominator 2^(2*bits) for p_int^2 and 2^bits for d_int => total 2^(3*bits)."""
    Q_sym = 0.5 * (Q_mat + Q_mat.T)
    evals, evecs = np.linalg.eigh(Q_sym)
    scale_p = 1 << bits
    scale_d = 1 << bits
    factors: list[tuple[int, list[int]]] = []
    for lam, vec in zip(evals, evecs.T):
        if lam <= eig_tol:
            continue
        # Normalize vec so max|vec| = 1, fold norm^2 into lam
        mx = float(np.max(np.abs(vec)))
        if mx <= 0:
            continue
        v_norm = vec / mx
        lam_eff = float(lam) * (mx * mx)
        d_int = int(round(lam_eff * scale_d))
        if d_int <= 0:
            continue
        p_int = [int(round(float(x) * scale_p)) for x in v_norm]
        if any(p_int):
            factors.append((d_int, p_int))
    return factors


def prove_2d_tri_sos_exact(
    F_ab: Poly2D,
    tri: Triangle,
    deg: int = 8,
    try_bits: Sequence[int] = (14, 20, 28, 38),
) -> ExactSOS2DCert:
    """1-shot EXACT rational Simplex-SOS certifier for F_ab(a, b) >= 0 on triangle tri.
    Verifies exact integer identity:
       D_tot * H(u,v,w) = sum_r d_r * p_r(u,v,w)^2 + uv*... + vw*... + wu*... + R(u,v,w)
    with all d_r > 0 and all homogeneous monomial coefficients of R >= 0!
    """
    t0 = time.perf_counter()
    if deg % 2 == 1:
        deg += 1
    h_int, h_den = poly2d_to_homog_tri_int(F_ab, tri, deg)
    # Trivial 0-square fast path: Bernstein coefficients already all nonnegative!
    if min(h_int) >= 0:
        max_h = max(abs(x) for x in h_int)
        slot_b = max(8, (4 * max_h + 1).bit_length() + 1)
        return ExactSOS2DCert(
            passed=True, deg=deg, n_squares=0, scale_bits=0,
            kpack_slot_bits=slot_b, solve_ms=(time.perf_counter() - t0) * 1000.0,
            reason="bernstein_0sq",
        )
    # Check vertices first (exact falsification)
    idxs_d, m0, m2, maps0, maps_s, A0, As = _get_simplex_sos_basis(deg)
    pos_d = {t: i for i, t in enumerate(idxs_d)}
    if h_int[pos_d[(deg, 0, 0)]] < 0 or h_int[pos_d[(0, deg, 0)]] < 0 or h_int[pos_d[(0, 0, deg)]] < 0:
        return ExactSOS2DCert(
            passed=False, deg=deg, solve_ms=(time.perf_counter() - t0) * 1000.0,
            reason="negative_vertex",
        )

    # Scale h_int to float64 with max|h| = 1 for well-conditioned Clarabel SDP
    scale_h = max(abs(x) for x in h_int)
    h_flt = np.array([float(Q(x, scale_h)) for x in h_int], dtype=np.float64)
    # Weight remainder margin by multinomial coefficients so uniform slack matches true function value
    multinom = np.array([comb(deg, i) * comb(deg - i, j) for (i, j, k) in idxs_d], dtype=np.float64)

    n0, n2, n_d = len(m0), len(m2), len(idxs_d)
    Q0 = cp.Variable((n0, n0), PSD=True)
    Quv = cp.Variable((n2, n2), PSD=True)
    Qvw = cp.Variable((n2, n2), PSD=True)
    Qwu = cp.Variable((n2, n2), PSD=True)
    R = cp.Variable(n_d, nonneg=True)
    t_margin = cp.Variable()

    sos_vec = (
        A0 @ cp.vec(Q0, order="C")
        + As[0] @ cp.vec(Quv, order="C")
        + As[1] @ cp.vec(Qvw, order="C")
        + As[2] @ cp.vec(Qwu, order="C")
    )
    cons = [
        sos_vec + R == h_flt,
        R >= t_margin * multinom,
        t_margin <= 0.1,
    ]
    # Maximize margin t_margin while lightly regularizing Gram traces for low rank & small integers
    prob = cp.Problem(
        cp.Maximize(t_margin - 1e-6 * (cp.trace(Q0) + cp.trace(Quv) + cp.trace(Qvw) + cp.trace(Qwu))),
        cons,
    )
    try:
        prob.solve(solver=cp.CLARABEL, tol_gap_abs=1e-12, tol_gap_rel=1e-12, tol_feas=1e-12, max_iter=200)
    except Exception as exc:
        return ExactSOS2DCert(
            passed=False, deg=deg, solve_ms=(time.perf_counter() - t0) * 1000.0,
            reason=f"sdp_error:{exc}",
        )

    if prob.status not in (cp.OPTIMAL, cp.OPTIMAL_INACCURATE) or Q0.value is None:
        return ExactSOS2DCert(
            passed=False, deg=deg, solve_ms=(time.perf_counter() - t0) * 1000.0,
            reason=f"sdp_status:{prob.status}",
        )

    Qmats = (Q0.value, Quv.value, Qvw.value, Qwu.value)
    # Note: Qmats represent h_flt = h_int / scale_h!
    # So h_int = scale_h * (SOS(Qmats) + R)
    # Try rounding Qmats with increasing bit-widths until exact integer remainder >= 0!
    for bits in try_bits:
        f0 = _round_psd_factors(Qmats[0], bits)
        fs = [_round_psd_factors(Qmats[1 + s], bits) for s in range(3)]
        # Exact integer SOS value scaled by 2^(3*bits) (relative to h_flt),
        # so relative to h_int: D_scale = 2^(3*bits), and we compare (h_int << 3*bits) vs scale_h * sos_int
        shift = 3 * bits
        sos_int = [0] * n_d
        for d_i, p_i in f0:
            for k in range(n_d):
                acc = 0
                for r, c in maps0[k]:
                    acc += p_i[r] * p_i[c]
                if acc:
                    sos_int[k] += d_i * acc
        for s_idx in range(3):
            m_s = maps_s[s_idx]
            for d_i, p_i in fs[s_idx]:
                for k in range(n_d):
                    acc = 0
                    for r, c in m_s[k]:
                        acc += p_i[r] * p_i[c]
                    if acc:
                        sos_int[k] += d_i * acc

        # Exact integer remainder: rem[k] = (h_int[k] << shift) - scale_h * sos_int[k]
        # Wait: if min(rem) >= 0, we have a 100% EXACT integer SOS + nonneg remainder certificate!
        rem_int = [(h_int[k] << shift) - scale_h * sos_int[k] for k in range(n_d)]
        if min(rem_int) >= 0:
            n_sq = len(f0) + sum(len(x) for x in fs)
            # Compute majorant for KPack slot width B:
            # In Lean KPack, we evaluate (h_int << shift) - scale_h * SOS at (1, 2^B, 2^((d+1)*B))
            # Majorant is bounded by sum(|h_int|<<shift) + scale_h * sum(d_i * (sum|p_i|)^2)
            maj = sum(abs(x) << shift for x in h_int)
            for flist in (f0, *fs):
                for d_i, p_i in flist:
                    s_abs = sum(abs(x) for x in p_i)
                    maj += scale_h * d_i * s_abs * s_abs
            slot_b = max(8, (4 * maj + 1).bit_length() + 1)
            return ExactSOS2DCert(
                passed=True, deg=deg, n_squares=n_sq, scale_bits=bits,
                kpack_slot_bits=slot_b, solve_ms=(time.perf_counter() - t0) * 1000.0,
                reason="sos_exact",
            )

    return ExactSOS2DCert(
        passed=False, deg=deg, solve_ms=(time.perf_counter() - t0) * 1000.0,
        reason=f"rounding_failed(t={float(t_margin.value) if t_margin.value is not None else 'none':.2e})",
    )


# ---------------------------------------------------------------------------
# 2. Exact 1D Vertex Lower Bound Certification (for 2D + 1D Separation)
# ---------------------------------------------------------------------------

def _eval_poly1d_float(p: Poly1D, y: np.ndarray) -> np.ndarray:
    res = np.zeros_like(y, dtype=np.float64)
    for k, v in p.items():
        if v:
            res = res + float(v) * (y ** k)
    return res


def certify_vertex_1d_mu(
    st: LeafAffineState,
    y_segs: Sequence[tuple[Q, Q, Poly1D, Poly1D, Poly1D]],
    tail_info: tuple[Poly1D, Poly1D, Poly1D, Q, Q],
    pt: Point,
    max_nodes_per_seg: int = 128,
) -> tuple[bool, Q, int, int]:
    """Find and EXACTLY certify a tight rational upper bound mu >= sup_{y >= 0} (-a A(y) - b B(y) - C(y))
    at vertex pt = (a, b), i.e., certify:
       mu + a*A_seg(y) + b*B_seg(y) + C_seg(y) >= 0   on every y-segment [ya, yb]
       (and for smooth leaves, also mu + g_tail_j0(pt) >= 0).
    Returns (passed, mu, total_1d_nodes, max_1d_depth).
    """
    av, bv = pt
    A_tail, B_tail, C_tail, sum_erf_net, tail_err_q = tail_info

    # Build exact 1D polynomials g_seg(y) = av*A_seg(y) + bv*B_seg(y) + C_seg(y)
    g_segs: list[tuple[Q, Q, Poly1D]] = []
    min_val_est = float("inf")
    for ya, yb, A_s, B_s, C_s in y_segs:
        g_s = add_poly1d(add_poly1d(C_s, A_s, av), B_s, bv)
        g_segs.append((ya, yb, g_s))
        ys = np.linspace(float(ya), float(yb), 65)
        vals = _eval_poly1d_float(g_s, ys)
        mv = float(np.min(vals))
        if mv < min_val_est:
            min_val_est = mv

    # Smooth tail j=0 requirement at vertex pt
    tail_j0_min = Q(0)
    has_tail_j0 = st.has_smooth
    if has_tail_j0:
        K = st.K
        val_j0 = (
            av * (sum((v * (K ** k) for k, v in A_tail.items()), Q(0)) + sum_erf_net)
            + bv * sum((v * (K ** k) for k, v in B_tail.items()), Q(0))
            + sum((v * (K ** k) for k, v in C_tail.items()), Q(0))
            - st.c * sum_erf_net - tail_err_q
        )
        tail_j0_min = -val_j0
        if float(val_j0) < min_val_est:
            min_val_est = float(val_j0)

    # Estimate vertex slack F(pt) + min_val_est (so we keep mu strictly below F(pt)!)
    F_pt = st.eval_F_exact(av, bv)
    slack = F_pt + min_val_est
    # Choose initial safety lift eps > 0 (tiny fraction of slack, capped at 1e-4)
    if slack > 1e-3:
        eps_init = min(1e-4, slack * 0.05)
    elif slack > 0:
        eps_init = slack * 0.15
    else:
        eps_init = 1e-8

    # Try tightening/lifting mu until exact 1D Bernstein certifies ALL y-segments!
    for attempt in range(8):
        eps = eps_init * (2.0 ** attempt)
        # Don't let mu exceed F_pt - tiny if slack > 0
        target_mu_f = -min_val_est + eps
        # Quantize mu to clean dyadic rational (24 bits)
        scale = 1 << 24
        mu_q = Q(math.ceil(target_mu_f * scale), scale)
        if has_tail_j0 and mu_q < tail_j0_min:
            mu_q = tail_j0_min

        tot_nodes = 0
        max_dep = 0
        all_ok = True
        for ya, yb, g_s in g_segs:
            p_chk = dict(g_s)
            p_chk[0] = p_chk.get(0, Q(0)) + mu_q
            deg_s = max(p_chk.keys(), default=0)
            ok, nds, dp = prove_1d_pos_homog(p_chk, ya, yb, deg=deg_s, max_nodes=max_nodes_per_seg)
            tot_nodes += nds
            if dp > max_dep:
                max_dep = dp
            if not ok:
                all_ok = False
                break
        if all_ok:
            return True, mu_q, tot_nodes, max_dep

    # Fallback: try higher precision around exact minimum with larger max_nodes
    mu_q = Q(math.ceil((-min_val_est + max(1e-7, abs(slack) * 0.45)) * (1 << 30)), 1 << 30)
    if has_tail_j0 and mu_q < tail_j0_min:
        mu_q = tail_j0_min
    tot_nodes = 0
    max_dep = 0
    for ya, yb, g_s in g_segs:
        p_chk = dict(g_s)
        p_chk[0] = p_chk.get(0, Q(0)) + mu_q
        deg_s = max(p_chk.keys(), default=0)
        ok, nds, dp = prove_1d_pos_homog(p_chk, ya, yb, deg=deg_s, max_nodes=1024)
        tot_nodes += nds
        if dp > max_dep:
            max_dep = dp
        if not ok:
            return False, mu_q, tot_nodes, max_dep
    return True, mu_q, tot_nodes, max_dep


def _affine_secant_poly2d(tri: Triangle, mus: tuple[Q, Q, Q]) -> Poly2D:
    """Exact affine function ell(a, b) = c0 + ca*a + cb*b interpolating ell(v_i) = mus[i] on tri."""
    (a0, b0), (a1, b1), (a2, b2) = tri
    m0, m1, m2 = mus
    # Solve [1 a0 b0; 1 a1 b1; 1 a2 b2] [c0; ca; cb] = [m0; m1; m2]
    det = (a1 - a0) * (b2 - b0) - (a2 - a0) * (b1 - b0)
    assert det != 0
    da1, db1 = a1 - a0, b1 - b0
    da2, db2 = a2 - a0, b2 - b0
    dm1, dm2 = m1 - m0, m2 - m0
    ca = (dm1 * db2 - dm2 * db1) / det
    cb = (da1 * dm2 - da2 * dm1) / det
    c0 = m0 - ca * a0 - cb * b0
    out: Poly2D = {}
    if c0: out[(0, 0)] = c0
    if ca: out[(1, 0)] = ca
    if cb: out[(0, 1)] = cb
    return out


# ---------------------------------------------------------------------------
# 3. Full State Certifiers (Sep2D1D-Bern, Sep2D1D-SOS, Affine3D-Bern)
# ---------------------------------------------------------------------------

@dataclass
class StateCertResult:
    passed: bool
    method: str
    n_init_polys: int = 0
    n_init_tris: int = 0
    n_final_tris: int = 0
    n_2d_nodes: int = 0
    n_2d_sos_calls: int = 0
    n_2d_sos_squares_total: int = 0
    max_kpack_slot_bits: int = 0
    n_1d_verts: int = 0
    n_1d_nodes: int = 0
    n_3d_nodes: int = 0
    n_y_segs: int = 0
    max_depth: int = 0
    wall_ms: float = 0.0
    reason: str = ""


def certify_state_sep2d1d(
    st: LeafAffineState,
    slice_mode: Literal["full", "lazy"] = "lazy",
    solver_2d: Literal["bern", "sos"] = "bern",
    max_tris: int = 400,
    max_2d_bern_nodes_per_tri: int = 256,
) -> StateCertResult:
    """Certify LeafAffineState via exact 2D + 1D Vertex-Secant Separation!
    - 1D checks happen ONCE per distinct triangulation vertex (shared across adjacent triangles).
    - 2D checks happen ONCE per triangle (completely independent of y-segments / ep3 / exp_y / erf_lin!).
    - Tail j >= 1 is certified by 3-vertex affine check (0 BnB nodes!).
    """
    t0 = time.perf_counter()
    y_segs, tail_info = get_y_segments_for_state(st)
    ok_tail, _ = verify_tail_affine_jge1(tail_info[0], tail_info[1], tail_info[2], st.K)
    if not ok_tail:
        return StateCertResult(passed=False, method=f"sep2d1d_{slice_mode}_{solver_2d}", reason="tail_jge1_failed")

    deg_ab = max(st.deg_ab, 2)
    if deg_ab % 2 == 1:
        deg_ab += 1

    # Initial domain partition
    if slice_mode == "full":
        lines = [ln for ln, _ in st.hinges]
        init_polys = slice_domain_by_lines(lines, BASE_TRIANGLE)
        init_tris: list[Triangle] = []
        for p in init_polys:
            init_tris.extend(triangulate_polygon(p))
    else:
        init_polys = [BASE_TRIANGLE]
        init_tris = [BASE_TRIANGLE]

    # Vertex 1D cache: pt -> (mu_q, nodes_1d)
    vert_cache: dict[Point, Q] = {}
    tot_1d_nodes = 0

    def get_mu(pt: Point) -> Q | None:
        nonlocal tot_1d_nodes
        if pt in vert_cache:
            return vert_cache[pt]
        ok1, mu_q, nd1, _ = certify_vertex_1d_mu(st, y_segs, tail_info, pt)
        tot_1d_nodes += nd1
        if not ok1:
            return None
        vert_cache[pt] = mu_q
        return mu_q

    stack: list[tuple[Triangle, int]] = [(tri, 0) for tri in reversed(init_tris)]
    n_final_tris = 0
    n_2d_nodes = 0
    n_2d_sos_calls = 0
    n_2d_sos_sq = 0
    max_slot_bits = 0
    max_dep = 0

    while stack:
        tri, dep = stack.pop()
        if n_final_tris + len(stack) + 1 > max_tris:
            return StateCertResult(
                passed=False, method=f"sep2d1d_{slice_mode}_{solver_2d}",
                n_init_polys=len(init_polys), n_init_tris=len(init_tris),
                n_final_tris=n_final_tris, n_2d_nodes=n_2d_nodes,
                n_1d_verts=len(vert_cache), n_1d_nodes=tot_1d_nodes,
                n_y_segs=len(y_segs), wall_ms=(time.perf_counter() - t0) * 1000.0,
                reason="max_tris_exceeded",
            )
        if dep > max_dep:
            max_dep = dep

        # 1) Vertex 1D bounds (cached!)
        mus = []
        for v in tri:
            mv = get_mu(v)
            if mv is None:
                return StateCertResult(
                    passed=False, method=f"sep2d1d_{slice_mode}_{solver_2d}",
                    n_init_polys=len(init_polys), n_init_tris=len(init_tris),
                    n_1d_verts=len(vert_cache), n_1d_nodes=tot_1d_nodes,
                    n_y_segs=len(y_segs), wall_ms=(time.perf_counter() - t0) * 1000.0,
                    reason="vertex_1d_failed",
                )
            mus.append(mv)
        ell = _affine_secant_poly2d(tri, (mus[0], mus[1], mus[2]))

        # 2) Fold hinges & bound crossing hinges / RHC on tri
        folded_h, crossing_h = classify_hinges_on_tri(st.hinges, tri)
        F_eff = add_poly2d(st.F_ab, folded_h)
        F_eff = add_poly2d(F_eff, ell, Q(-1))
        if crossing_h:
            F_eff = add_poly2d(F_eff, linearize_crossing_hinges(crossing_h))
        if st.rhcs:
            rhc_lin, _ = rhc_tangent_on_tri(st.rhcs, tri, s_bits=16 if dep < 6 else 22)
            F_eff = add_poly2d(F_eff, rhc_lin)

        # 3) Try 1-shot 2D check on tri!
        if solver_2d == "bern":
            # First test 0-split 2D barycentric Bernstein directly!
            h_int, _ = poly2d_to_homog_tri_int(F_eff, tri, deg_ab)
            n_2d_nodes += 1
            if min(h_int) >= 0:
                n_final_tris += 1
                mx = max(abs(x) for x in h_int)
                sb = max(8, (4 * mx + 1).bit_length() + 1)
                if sb > max_slot_bits:
                    max_slot_bits = sb
                continue
            # If NO crossing hinges and NO RHC, we can either run local 2D Bernstein BnB
            # (with FIXED secant ell — zero new 1D vertex calls!) if vertices >= 0,
            # OR if F_eff goes negative inside tri (due to Phi curvature!), refine tri with new midpoint vertex!
            if not crossing_h and not st.rhcs:
                ok2, nd2, dp2, _ = prove_2d_tri_pos_homog(
                    F_eff, tri, deg=deg_ab, max_nodes=max_2d_bern_nodes_per_tri, max_depth=8
                )
                # Note: we already counted root node above, so add nd2 - 1
                n_2d_nodes += max(0, nd2 - 1)
                if ok2:
                    n_final_tris += 1
                    if dep + dp2 > max_dep:
                        max_dep = dep + dp2
                    continue
        else:
            # solver_2d == "sos"
            n_2d_sos_calls += 1
            sres = prove_2d_tri_sos_exact(F_eff, tri, deg=deg_ab)
            if sres.passed:
                n_final_tris += 1
                n_2d_nodes += 1
                n_2d_sos_sq += sres.n_squares
                if sres.kpack_slot_bits > max_slot_bits:
                    max_slot_bits = sres.kpack_slot_bits
                continue

        # 4) Failed 1-shot on tri: split along most-violated crossing hinge if any, else bisect longest edge!
        if crossing_h:
            # Pick crossing hinge with largest max approximation error w * hi * (-lo) / (hi - lo)
            best_h = max(crossing_h, key=lambda item: item[1] * item[3] * (-item[2]) / (item[3] - item[2]))
            sub_tris = split_triangle_by_line(tri, best_h[0])
            if len(sub_tris) > 1:
                for st_tri in reversed(sub_tris):
                    stack.append((st_tri, dep + 1))
                continue

        # Bisect longest edge (refines Phi secant, RHC tangent, and 2D Bernstein simultaneously!)
        if dep >= 16:
            return StateCertResult(
                passed=False, method=f"sep2d1d_{slice_mode}_{solver_2d}",
                n_init_polys=len(init_polys), n_init_tris=len(init_tris),
                n_final_tris=n_final_tris, n_2d_nodes=n_2d_nodes,
                n_2d_sos_calls=n_2d_sos_calls, n_2d_sos_squares_total=n_2d_sos_sq,
                n_1d_verts=len(vert_cache), n_1d_nodes=tot_1d_nodes,
                n_y_segs=len(y_segs), max_depth=max_dep,
                wall_ms=(time.perf_counter() - t0) * 1000.0,
                reason="max_depth_exceeded",
            )
        tL, tR = bisect_triangle_longest_edge(tri)
        stack.append((tR, dep + 1))
        stack.append((tL, dep + 1))

    return StateCertResult(
        passed=True,
        method=f"sep2d1d_{slice_mode}_{solver_2d}",
        n_init_polys=len(init_polys),
        n_init_tris=len(init_tris),
        n_final_tris=n_final_tris,
        n_2d_nodes=n_2d_nodes,
        n_2d_sos_calls=n_2d_sos_calls,
        n_2d_sos_squares_total=n_2d_sos_sq,
        max_kpack_slot_bits=max_slot_bits,
        n_1d_verts=len(vert_cache),
        n_1d_nodes=tot_1d_nodes,
        n_y_segs=len(y_segs),
        max_depth=max_dep,
        wall_ms=(time.perf_counter() - t0) * 1000.0,
        reason="OK",
    )


def certify_state_affine3d_bern(
    st: LeafAffineState,
    slice_mode: Literal["full", "lazy"] = "lazy",
    max_nodes_per_seg: int = 4000,
) -> StateCertResult:
    """Certify LeafAffineState via direct 3D affine barycentric-triangle x y-Bernstein BnB!"""
    t0 = time.perf_counter()
    y_segs, tail_info = get_y_segments_for_state(st)
    ok_tail, _ = verify_tail_affine_jge1(tail_info[0], tail_info[1], tail_info[2], st.K)
    if not ok_tail:
        return StateCertResult(passed=False, method=f"aff3d_{slice_mode}_bern", reason="tail_jge1_failed")

    deg_ab = max(st.deg_ab, 2)
    if slice_mode == "full":
        lines = [ln for ln, _ in st.hinges]
        init_polys = slice_domain_by_lines(lines, BASE_TRIANGLE)
        init_tris: list[Triangle] = []
        for p in init_polys:
            init_tris.extend(triangulate_polygon(p))
    else:
        init_polys = [BASE_TRIANGLE]
        init_tris = [BASE_TRIANGLE]

    tot_3d_nodes = 0
    max_dep = 0
    n_final_tris = 0

    # Also build tail0 as a degenerate 2D segment if has_smooth
    seg_tasks: list[tuple[Q, Q, Poly1D, Poly1D, Poly1D, bool]] = [
        (ya, yb, A_s, B_s, C_s, False) for (ya, yb, A_s, B_s, C_s) in y_segs
    ]
    if st.has_smooth:
        A_tail, B_tail, C_tail, sum_erf_net, tail_err_q = tail_info
        K = st.K
        a_j0 = sum((v * (K ** k) for k, v in A_tail.items()), Q(0)) + sum_erf_net
        b_j0 = sum((v * (K ** k) for k, v in B_tail.items()), Q(0))
        c_j0 = sum((v * (K ** k) for k, v in C_tail.items()), Q(0)) - st.c * sum_erf_net - tail_err_q
        seg_tasks.append((Q(0), Q(0), {0: a_j0}, {0: b_j0}, {0: c_j0}, True))

    for ya, yb, A_s, B_s, C_s, is_t0 in seg_tasks:
        deg_y = 0 if is_t0 else max(
            max(A_s.keys(), default=0), max(B_s.keys(), default=0), max(C_s.keys(), default=0)
        )
        stack: list[tuple[Triangle, Q, Q, int]] = [(tri, ya, yb, 0) for tri in reversed(init_tris)]
        seg_nodes = 0
        while stack:
            tri, cya, cyb, dep = stack.pop()
            seg_nodes += 1
            tot_3d_nodes += 1
            if dep > max_dep:
                max_dep = dep
            if seg_nodes > max_nodes_per_seg:
                return StateCertResult(
                    passed=False, method=f"aff3d_{slice_mode}_bern",
                    n_init_polys=len(init_polys), n_init_tris=len(init_tris),
                    n_3d_nodes=tot_3d_nodes, n_y_segs=len(y_segs), max_depth=max_dep,
                    wall_ms=(time.perf_counter() - t0) * 1000.0, reason="max_nodes_exceeded",
                )
            folded_h, crossing_h = classify_hinges_on_tri(st.hinges, tri)
            F_eff = add_poly2d(st.F_ab, folded_h)
            if crossing_h:
                F_eff = add_poly2d(F_eff, linearize_crossing_hinges(crossing_h))
            if st.rhcs:
                rhc_lin, _ = rhc_tangent_on_tri(st.rhcs, tri, s_bits=16 if dep < 6 else 22)
                F_eff = add_poly2d(F_eff, rhc_lin)

            if not crossing_h and not st.rhcs:
                # Hand directly to fast pure-integer 3D homogeneous BnB!
                ok3, nd3, dp3 = prove_3d_tri_seg_pos_homog(
                    F_eff, A_s, B_s, C_s, tri, cya, cyb,
                    deg_ab=deg_ab, deg_y=deg_y,
                    max_nodes=max(16, max_nodes_per_seg - seg_nodes + 1),
                    max_depth=16,
                )
                seg_nodes += max(0, nd3 - 1)
                tot_3d_nodes += max(0, nd3 - 1)
                if dep + dp3 > max_dep:
                    max_dep = dep + dp3
                if not ok3:
                    return StateCertResult(
                        passed=False, method=f"aff3d_{slice_mode}_bern",
                        n_init_polys=len(init_polys), n_init_tris=len(init_tris),
                        n_3d_nodes=tot_3d_nodes, n_y_segs=len(y_segs), max_depth=max_dep,
                        wall_ms=(time.perf_counter() - t0) * 1000.0, reason="3d_bern_failed",
                    )
                n_final_tris += 1
                continue

            # With crossing hinges or RHC: test root 3D homogeneous array directly
            H0, _ = build_3d_homog_tri_seg(F_eff, A_s, B_s, C_s, tri, cya, cyb, deg_ab, deg_y)
            if min(H0) >= 0:
                n_final_tris += 1
                continue

            if crossing_h:
                best_h = max(crossing_h, key=lambda item: item[1] * item[3] * (-item[2]) / (item[3] - item[2]))
                sub_tris = split_triangle_by_line(tri, best_h[0])
                if len(sub_tris) > 1:
                    for st_tri in reversed(sub_tris):
                        stack.append((st_tri, cya, cyb, dep + 1))
                    continue

            # Split y or longest edge
            v0, v1, v2 = tri
            max_d2 = max(
                (v0[0] - v1[0]) ** 2 + (v0[1] - v1[1]) ** 2,
                (v1[0] - v2[0]) ** 2 + (v1[1] - v2[1]) ** 2,
                (v2[0] - v0[0]) ** 2 + (v2[1] - v0[1]) ** 2,
            )
            dy_w = cyb - cya
            if deg_y > 0 and ((dy_w * dy_w > max_d2 * Q(4)) or (dep % 3 == 0 and dy_w > Q(1, 2))):
                ym = (cya + cyb) / 2
                stack.append((tri, ym, cyb, dep + 1))
                stack.append((tri, cya, ym, dep + 1))
            else:
                tL, tR = bisect_triangle_longest_edge(tri)
                stack.append((tR, cya, cyb, dep + 1))
                stack.append((tL, cya, cyb, dep + 1))

    return StateCertResult(
        passed=True,
        method=f"aff3d_{slice_mode}_bern",
        n_init_polys=len(init_polys),
        n_init_tris=len(init_tris),
        n_final_tris=n_final_tris,
        n_3d_nodes=tot_3d_nodes,
        n_y_segs=len(y_segs),
        max_depth=max_dep,
        wall_ms=(time.perf_counter() - t0) * 1000.0,
        reason="OK",
    )
