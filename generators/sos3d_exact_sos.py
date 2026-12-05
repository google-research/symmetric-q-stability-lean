# Copyright 2026 Google LLC
# Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
"""Exact-rational 3D Newton-polytope Putinar/SOS certifier, high-order low-beta Taylor,
and Point-Guided Lazy 3D Affine (a, b) certification engines for YuQ9.

Every certificate produced by this module is 100% EXACT over Q/Z:
  - 0-split 3D Bernstein leaves: all exact integer homogeneous barycentric-triangle x y-Bernstein coeffs >= 0.
  - 3D SOS leaves: exact rational squares (d_i > 0, p_i in Z^m) whose exact remainder
        R = P - sum d_i * mult * p_i^2
    has ALL exact rational 3D homogeneous barycentric-triangle x y-Bernstein coeffs >= 0.
  - Tail y >= K (j >= 1): exact 3-vertex affine check (0 BnB nodes!).
  - Smooth low_beta (exp_y / erf_lin): exact zero-float flint.arb Taylor-3 OR Taylor-(5,9) enclosures.
"""
from __future__ import annotations

import math
import sys
import time
from dataclasses import dataclass
from fractions import Fraction as Q
from math import comb, factorial, isqrt, lcm
from pathlib import Path
from typing import Literal, Sequence

import cvxpy as cp
import numpy as np
import scipy.sparse as sp
from scipy.optimize import linprog
from flint import arb, ctx

BUNDLE = Path(__file__).resolve().parent.parent / "refs" / "q9_audit_bundle"
for _p in (str(BUNDLE), str(BUNDLE / "base_modules")):
    if _p not in sys.path:
        sys.path.insert(0, _p)

import certify_phi_subsolution as M
import exact_q9 as EQ9

from sos3d_geom import (
    BASE_TRIANGLE,
    Line,
    Polygon,
    Triangle,
    bisect_triangle_longest_edge,
    clip_polygon_halfplane,
    eval_line,
    poly_area2,
    slice_domain_by_lines,
    split_triangle_by_line,
    triangulate_polygon,
    verify_triangulation,
)
from sos3d_poly import (
    LeafAffineState,
    Poly1D,
    Poly2D,
    add_linear_to_poly2d,
    add_poly1d,
    add_poly2d,
    build_3d_homog_tri_seg,
    expand_shifted_poly1d,
    extract_leaf_affine,
    get_y_segments_for_state,
    prove_3d_tri_seg_pos_homog,
    tri_monomial_index,
    verify_tail_affine_jge1,
)
from sos3d_cert import classify_hinges_on_tri, linearize_crossing_hinges, rhc_tangent_on_tri


# ---------------------------------------------------------------------------
# High-order zero-float flint.arb Taylor-(5, 9) for low_beta exp_y & erf_lin
# ---------------------------------------------------------------------------

def _exp_derivs_arb(g_a: arb, z: arb, order: int) -> list[arb]:
    """Exact Hermite recurrence for d^k/dz^k [exp(-g * z^2)], k = 0..order."""
    e0 = (-g_a * z * z).exp()
    ds = [e0]
    if order >= 1:
        ds.append(-arb(2) * g_a * z * e0)
    for k in range(2, order + 1):
        ds.append(-arb(2) * g_a * (z * ds[k - 1] + arb(k - 1) * ds[k - 2]))
    return ds


def _erf_derivs_arb(b_a: arb, z: arb, order: int) -> list[arb]:
    """Exact derivatives d^k/dz^k [erf(b * z)], k = 0..order."""
    bz = b_a * z
    ds = [bz.erf()]
    if order >= 1:
        sc = arb(2) * b_a / arb.pi().sqrt()
        ed = _exp_derivs_arb(b_a * b_a, z, order - 1)
        for v in ed:
            ds.append(sc * v)
    return ds


def taylor_hi_lower_on_seg_arb(
    ya_q: Q,
    yb_q: Q,
    c_val: int,
    exp_terms,
    erf_terms,
    r_lo_q: Q,
    r_hi_q: Q,
    vl_q: Q,
    vh_q: Q,
    deg_1d: int = 9,
    deg_a: int = 5,
):
    """Zero-float flint.arb exact degree-(deg_1d, deg_a) Taylor polynomials (q_1d(y), p_a(y))
    around midpoint ym and certified rational remainder delta_q >= 0 such that for ALL
    y in [ya, yb] and ALL a in [-1, 1]:
        S_exp(y) - c * E_c(y) + a * E_a(y) >= q_1d(y) + a * p_a(y) - delta_q.
    Note: deg_1d <= 12 and deg_a <= 5 preserve exact YuQ9 degree bounds (8, 12)!"""
    if not (Q(0) <= ya_q < yb_q):
        raise ArithmeticError(f"Invalid y-segment: [{ya_q}, {yb_q}]")
    old_dps = ctx.dps
    ctx.dps = 50
    try:
        half = arb(1) / arb(2)
        ya = M.q_to_arb(ya_q)
        yb = M.q_to_arb(yb_q)
        ym_q = (ya_q + yb_q) / 2
        ym = M.q_to_arb(ym_q)
        h = (yb - ya) * half
        iv = ya.union(yb)

        c1d = [arb(0)] * (deg_1d + 1)
        ca = [arb(0)] * (deg_a + 1)
        rem1d = arb(0)
        rema = arb(0)
        fac_1d = (h ** (deg_1d + 1)) / arb(factorial(deg_1d + 1))
        fac_a = (h ** (deg_a + 1)) / arb(factorial(deg_a + 1))

        for g_q, w_net_q in exp_terms:
            if w_net_q == 0:
                continue
            g_a = M.q_to_arb(g_q)
            w_a = M.q_to_arb(w_net_q)
            ds_m = _exp_derivs_arb(g_a, ym, deg_1d)
            for k in range(deg_1d + 1):
                c1d[k] += w_a * (ds_m[k] / arb(factorial(k)))
            ds_iv = _exp_derivs_arb(g_a, iv, deg_1d + 1)
            rem1d += abs(w_a) * arb(abs(ds_iv[deg_1d + 1]).upper()) * fac_1d

        for b_q, w_net_q in erf_terms:
            if w_net_q == 0:
                continue
            b_a = M.q_to_arb(b_q)
            w_a = M.q_to_arb(w_net_q)
            ds_am = _erf_derivs_arb(b_a, ym, deg_a)
            for k in range(deg_a + 1):
                ca[k] += w_a * (ds_am[k] / arb(factorial(k)))
            ds_aiv = _erf_derivs_arb(b_a, iv, deg_a + 1)
            rema += abs(w_a) * arb(abs(ds_aiv[deg_a + 1]).upper()) * fac_a
            if c_val != 0:
                br_a = EQ9.erf_beta_star_arb(b_q, r_lo_q, r_hi_q, vl_q, vh_q)
                ds_cm = _erf_derivs_arb(br_a, ym, deg_1d)
                wc = -arb(c_val) * w_a
                for k in range(deg_1d + 1):
                    c1d[k] += wc * (ds_cm[k] / arb(factorial(k)))
                ds_civ = _erf_derivs_arb(br_a, iv, deg_1d + 1)
                rem1d += abs(wc) * arb(abs(ds_civ[deg_1d + 1]).upper()) * fac_1d

        q1d_cs = []
        hk = arb(1)
        for k in range(deg_1d + 1):
            q1 = EQ9._arb_mid_to_q(c1d[k], bits=20)
            q1d_cs.append(q1)
            rem1d += abs(c1d[k] - M.q_to_arb(q1)) * hk
            hk *= h
        qa_cs = []
        hk = arb(1)
        for k in range(deg_a + 1):
            qa = EQ9._arb_mid_to_q(ca[k], bits=20)
            qa_cs.append(qa)
            rema += abs(ca[k] - M.q_to_arb(qa)) * hk
            hk *= h
        delta_q = EQ9._arb_upper_to_q_safe(rem1d + rema, bits=24)
        return ym_q, q1d_cs, qa_cs, delta_q
    finally:
        ctx.dps = old_dps


def get_y_segments_hi(
    st: LeafAffineState,
    use_hi_taylor: bool = True,
    dq_tol: Q = Q(1, 1000),
):
    """Build exact y-segments for smooth low_beta leaves using either Taylor-(5,9) or Taylor-3."""
    if not st.has_smooth or not use_hi_taylor:
        return get_y_segments_for_state(st, dq_tol=dq_tol)

    base_knots = sorted(set([Q(0), st.K] + [t_q for t_q, _ in st.ep3]))
    def _add_ep3_to_C(C_base: Poly1D, ya: Q) -> Poly1D:
        out = dict(C_base)
        for t_q, wt in st.ep3:
            if t_q <= ya:
                out = add_poly1d(out, expand_shifted_poly1d([Q(0), Q(0), Q(0), wt], t_q))
        return out

    exp_terms = tuple((g_q, wp_q - wn_q) for g_q, wp_q, wn_q in st.exp_y if wp_q != wn_q)
    erf_terms = tuple((b_q, wp_q - wn_q) for b_q, wp_q, wn_q in st.erf_lin if wp_q != wn_q)
    work = list(zip(base_knots[:-1], base_knots[1:]))
    segs = []
    while work:
        ya, yb = work.pop(0)
        ym_q, q1d, qa, dq = taylor_hi_lower_on_seg_arb(
            ya, yb, st.c, exp_terms, erf_terms, st.R[0], st.R[1], st.V[0], st.V[1],
            deg_1d=9, deg_a=5,
        )
        if dq > dq_tol and (yb - ya) > Q(1, 256):
            mid = (ya + yb) / 2
            work.insert(0, (mid, yb))
            work.insert(0, (ya, mid))
            continue
        A_seg = add_poly1d(st.A_y, expand_shifted_poly1d(qa, ym_q))
        C_seg = add_poly1d(_add_ep3_to_C(st.C_y, ya), expand_shifted_poly1d(q1d, ym_q))
        C_seg[0] = C_seg.get(0, Q(0)) - dq
        segs.append((ya, yb, A_seg, dict(st.B_y), C_seg))

    # Reuse exact tail from standard helper
    _, tail_info = get_y_segments_for_state(st, dq_tol=Q(10))
    return segs, tail_info


# ---------------------------------------------------------------------------
# Exact 3D Coordinate Transforms & Homogeneous Bernstein Conversion
# ---------------------------------------------------------------------------

def poly2d_to_vw(F_ab: Poly2D, tri: Triangle) -> dict[tuple[int, int], Q]:
    (a0, b0), (a1, b1), (a2, b2) = tri
    da1, db1 = a1 - a0, b1 - b0
    da2, db2 = a2 - a0, b2 - b0

    def mul_lin(p, c0, cv, cw):
        out = {}
        for (i, j), val in p.items():
            if c0: out[(i, j)] = out.get((i, j), Q(0)) + val * c0
            if cv: out[(i + 1, j)] = out.get((i + 1, j), Q(0)) + val * cv
            if cw: out[(i, j + 1)] = out.get((i, j + 1), Q(0)) + val * cw
        return {k: v for k, v in out.items() if v}

    max_p = max((p for p, _ in F_ab), default=0)
    max_q = max((q for _, q in F_ab), default=0)
    pa = [{(0, 0): Q(1)}]
    for _ in range(max_p):
        pa.append(mul_lin(pa[-1], a0, da1, da2))
    pb = [{(0, 0): Q(1)}]
    for _ in range(max_q):
        pb.append(mul_lin(pb[-1], b0, db1, db2))
    out = {}
    for (p, q), c in F_ab.items():
        if not c:
            continue
        for (i1, j1), v1 in pa[p].items():
            cv1 = c * v1
            for (i2, j2), v2 in pb[q].items():
                k = (i1 + i2, j1 + j2)
                out[k] = out.get(k, Q(0)) + cv1 * v2
    return {k: v for k, v in out.items() if v}


def poly1d_to_s(P_y: Poly1D, ya: Q, yb: Q) -> dict[int, Q]:
    ym = (ya + yb) / 2
    h = (yb - ya) / 2
    out: dict[int, Q] = {}
    for k, c in P_y.items():
        if not c:
            continue
        for j in range(k + 1):
            term = c * comb(k, j) * (ym ** (k - j)) * (h ** j)
            if term:
                out[j] = out.get(j, Q(0)) + term
    return {k: v for k, v in out.items() if v}


def build_3d_vw_s(F_ab: Poly2D, A_y: Poly1D, B_y: Poly1D, C_y: Poly1D, tri: Triangle, ya: Q, yb: Q):
    out: dict[tuple[int, int, int], Q] = {}
    for (iv, iw), val in poly2d_to_vw(F_ab, tri).items():
        out[(iv, iw, 0)] = out.get((iv, iw, 0), Q(0)) + val
    g_verts = [poly1d_to_s(add_poly1d(add_poly1d(C_y, A_y, av), B_y, bv), ya, yb) for av, bv in tri]
    g0, g1, g2 = g_verts
    for k, val in g0.items():
        out[(0, 0, k)] = out.get((0, 0, k), Q(0)) + val
    for k in set(g1.keys()) | set(g0.keys()):
        d = g1.get(k, Q(0)) - g0.get(k, Q(0))
        if d:
            out[(1, 0, k)] = out.get((1, 0, k), Q(0)) + d
    for k in set(g2.keys()) | set(g0.keys()):
        d = g2.get(k, Q(0)) - g0.get(k, Q(0))
        if d:
            out[(0, 1, k)] = out.get((0, 1, k), Q(0)) + d
    return {k: v for k, v in out.items() if v}


_S_TAB_CACHE: dict[int, list[list[int]]] = {}


def poly3d_vws_to_homog_bern(p_dict: dict[tuple[int, int, int], Q], dab: int = 8, dy: int = 12) -> list[Q]:
    """Exact conversion of P(v, w, s) on Delta x [-1, 1] to homogeneous 3D Bernstein
    array of length (dab+1)(dab+2)/2 * (dy+1) in (u, v, w; t, sp) with s = sp - t."""
    idxs = tri_monomial_index(dab)
    pos = {t: i for i, t in enumerate(idxs)}
    n_ab = len(idxs)
    ny = dy + 1
    out = [Q(0)] * (n_ab * ny)
    if dy not in _S_TAB_CACHE:
        st = []
        for k in range(dy + 1):
            p1 = [comb(k, j) * ((-1) ** (k - j)) for j in range(k + 1)]
            m = dy - k
            p2 = [comb(m, j) for j in range(m + 1)]
            row = [0] * ny
            for i1, v1 in enumerate(p1):
                for i2, v2 in enumerate(p2):
                    row[i1 + i2] += v1 * v2
            st.append(row)
        _S_TAB_CACHE[dy] = st
    s_tab = _S_TAB_CACHE[dy]
    for (iv, iw, is_), coeff in p_dict.items():
        if not coeff:
            continue
        m = dab - iv - iw
        if m < 0 or is_ > dy:
            raise ValueError(f"Degree overflow {(iv, iw, is_)} vs ({dab}, {dy})")
        srow = s_tab[is_]
        for b in range(m + 1):
            cb = comb(m, b)
            for c in range(m - b + 1):
                a = m - b - c
                tr = cb * comb(m - b, c)
                p = pos[(a, iv + b, iw + c)]
                base = p * ny
                ct = coeff * tr
                for l in range(ny):
                    sv = srow[l]
                    if sv:
                        out[base + l] += ct * sv
    return out


# Fast 0.05ms float sample grid for point-guided splitting
_SAMPLE_VW = [(i / 8.0, j / 8.0) for i in range(9) for j in range(9 - i)]
_SAMPLE_S = np.linspace(-1.0, 1.0, 25)
_SV = np.array([p[0] for p in _SAMPLE_VW])[:, None]
_SW = np.array([p[1] for p in _SAMPLE_VW])[:, None]
_SS = _SAMPLE_S[None, :]


def fast_min_3d_pt(p_dict: dict[tuple[int, int, int], Q]) -> tuple[float, float, float, float]:
    val = np.zeros((len(_SAMPLE_VW), len(_SAMPLE_S)))
    for (iv, iw, is_), c in p_dict.items():
        val += float(c) * (_SV ** iv) * (_SW ** iw) * (_SS ** is_)
    idx = np.unravel_index(int(np.argmin(val)), val.shape)
    return float(val[idx]), _SAMPLE_VW[idx[0]][0], _SAMPLE_VW[idx[0]][1], float(_SAMPLE_S[idx[1]])


# ---------------------------------------------------------------------------
# Exact 5-Block Newton-Polytope 3D Putinar/SOS Engine (DPP-compiled)
# ---------------------------------------------------------------------------

class ExactSOS3DEngine:
    def __init__(self):
        m_ab4 = [(i, j, 0) for d in range(5) for i in range(d + 1) for j in [d - i]]
        m_ab3 = [(i, j, 0) for d in range(4) for i in range(d + 1) for j in [d - i]]
        m_s6 = [(0, 0, k) for k in range(1, 7)]
        b0 = m_ab4 + m_s6 + [(1, 0, 1), (0, 1, 1), (1, 0, 2), (0, 1, 2)]  # 25
        bs = [
            (0, 0, 0), (1, 0, 0), (0, 1, 0), (2, 0, 0), (1, 1, 0), (0, 2, 0),
            (0, 0, 1), (0, 0, 2), (0, 0, 3), (0, 0, 4), (0, 0, 5), (1, 0, 1), (0, 1, 1),
        ]  # 13
        buv = m_ab3  # 10

        poly_1 = {(0, 0, 0): 1}
        poly_u = {(0, 0, 0): 1, (1, 0, 0): -1, (0, 1, 0): -1}
        poly_v = {(1, 0, 0): 1}
        poly_w = {(0, 1, 0): 1}
        poly_1s2 = {(0, 0, 0): 1, (0, 0, 2): -1}

        def mul_p(p1, p2):
            o = {}
            for k1, v1 in p1.items():
                for k2, v2 in p2.items():
                    k = (k1[0] + k2[0], k1[1] + k2[1], k1[2] + k2[2])
                    o[k] = o.get(k, 0) + v1 * v2
            return {k: v for k, v in o.items() if v}

        blocks = [
            ("Q0", poly_1, b0, True),
            ("Qs", poly_1s2, bs, True),
            ("Quv", mul_p(poly_u, poly_v), buv, False),
            ("Qvw", mul_p(poly_v, poly_w), buv, False),
            ("Qwu", mul_p(poly_w, poly_u), buv, False),
        ]
        mon_set = set()
        for _, mult, basis, _ in blocks:
            for m1 in basis:
                for m2 in basis:
                    for mk in mult:
                        mon_set.add((m1[0] + m2[0] + mk[0], m1[1] + m2[1] + mk[1], m1[2] + m2[2] + mk[2]))
        self.mons = sorted(mon_set)
        self.mon_idx = {m: i for i, m in enumerate(self.mons)}
        n_m = len(self.mons)
        self.Q_vars = []
        expr = 0
        tr_sum = 0
        for name, mult, basis, has_s in blocks:
            nb = len(basis)
            Qv = cp.Variable((nb, nb), PSD=True, name=name)
            self.Q_vars.append((name, mult, basis, has_s, Qv))
            rows, cols, vals = [], [], []
            for r, m1 in enumerate(basis):
                for c, m2 in enumerate(basis):
                    for mk, mv in mult.items():
                        k = self.mon_idx[(m1[0] + m2[0] + mk[0], m1[1] + m2[1] + mk[1], m1[2] + m2[2] + mk[2])]
                        rows.append(k)
                        cols.append(r * nb + c)
                        vals.append(float(mv))
            A = sp.csc_matrix((vals, (rows, cols)), shape=(n_m, nb * nb))
            expr = expr + A @ cp.vec(Qv, order="C")
            tr_sum = tr_sum + cp.trace(Qv)
        self.p_param = cp.Parameter(n_m)
        self.tr_pen = cp.Parameter(nonneg=True)
        self.t_var = cp.Variable()
        e0 = np.zeros(n_m)
        e0[self.mon_idx[(0, 0, 0)]] = 1.0
        self.prob = cp.Problem(
            cp.Maximize(self.t_var - self.tr_pen * tr_sum),
            [expr + self.t_var * e0 == self.p_param, self.t_var <= 0.5],
        )
        # Warm-up compile
        self.p_param.value = np.zeros(n_m)
        self.p_param.value[self.mon_idx[(0, 0, 0)]] = 1.0
        self.tr_pen.value = 1e-5
        self.prob.solve(solver=cp.CLARABEL, tol_gap_abs=1e-7, tol_gap_rel=1e-7, tol_feas=1e-7, max_iter=80)

    def prove_exact(
        self,
        p_dict: dict[tuple[int, int, int], Q],
        dab: int = 8,
        dy: int = 12,
    ) -> tuple[bool, int, int, int, int, float, float]:
        """Returns (passed, n_sq_3d, n_sq_2d, round_bits, kpack_slot_bits, solve_ms, sdp_t_val)."""
        vec = np.zeros(len(self.mons))
        for k, v in p_dict.items():
            if k not in self.mon_idx:
                return False, 0, 0, 0, 0, 0.0, -1e9
            vec[self.mon_idx[k]] = float(v)
        sc = max(1.0, float(np.max(np.abs(vec))))
        self.p_param.value = vec / sc
        fm, _, _, _ = fast_min_3d_pt(p_dict)
        rel_m = fm / sc
        if rel_m > 2e-3:
            self.tr_pen.value = 5e-5
        elif rel_m > 5e-5:
            self.tr_pen.value = 2e-6
        else:
            self.tr_pen.value = 1e-8
        t0 = time.perf_counter()
        try:
            self.prob.solve(solver=cp.CLARABEL, tol_gap_abs=1e-7, tol_gap_rel=1e-7, tol_feas=1e-7, max_iter=80)
        except Exception:
            return False, 0, 0, 0, 0, (time.perf_counter() - t0) * 1000.0, -1e9
        tv = float(self.t_var.value) * sc if (
            self.prob.status in (cp.OPTIMAL, cp.OPTIMAL_INACCURATE) and self.t_var.value is not None
        ) else -1e9
        # Tight retry once with tiny trace penalty if near zero / inaccurate
        if tv <= 1e-7 and tv > -10.0:
            try:
                self.tr_pen.value = 1e-8
                self.prob.solve(solver=cp.CLARABEL, tol_gap_abs=1e-9, tol_gap_rel=1e-9, tol_feas=1e-9, max_iter=120)
                if self.prob.status in (cp.OPTIMAL, cp.OPTIMAL_INACCURATE) and self.t_var.value is not None:
                    tv = float(self.t_var.value) * sc
            except Exception:
                pass
        ms = (time.perf_counter() - t0) * 1000.0
        if self.prob.status not in (cp.OPTIMAL, cp.OPTIMAL_INACCURATE) or self.t_var.value is None:
            return False, 0, 0, 0, 0, ms, -1e9
        if tv <= 1e-10:
            return False, 0, 0, 0, 0, ms, tv

        sc_q = Q(max(1, int(round(sc * 1024))), 1024)
        for eig_cut, bits in ((1e-5, 14), (1e-7, 16), (1e-9, 22), (1e-11, 30), (1e-13, 38)):
            scale_p = 1 << bits
            scale_d = 1 << bits
            den_fac = Q(1, 1 << (3 * bits)) * sc_q
            sos_poly: dict[tuple[int, int, int], int] = {}
            n_sq_3d = 0
            n_sq_2d = 0
            sos_l1_sum = 0
            for name, mult, basis, has_s, Qv in self.Q_vars:
                Qm = Qv.value
                if Qm is None:
                    continue
                Qsym = 0.5 * (Qm + Qm.T)
                evals, evecs = np.linalg.eigh(Qsym)
                for lam, evec in zip(evals, evecs.T):
                    if lam <= eig_cut:
                        continue
                    mx = float(np.max(np.abs(evec)))
                    if mx <= 0:
                        continue
                    vn = evec / mx
                    d_i = int(round(float(lam) * mx * mx * scale_d))
                    if d_i <= 0:
                        continue
                    p_i = [int(round(float(x) * scale_p)) for x in vn]
                    if not any(p_i):
                        continue
                    if has_s:
                        n_sq_3d += 1
                    else:
                        n_sq_2d += 1
                    s_abs = sum(abs(x) for x in p_i)
                    sos_l1_sum += d_i * s_abs * s_abs * sum(abs(v) for v in mult.values())
                    nz = [(r, val) for r, val in enumerate(p_i) if val]
                    sq: dict[tuple[int, int, int], int] = {}
                    for i_a, (r1, v1) in enumerate(nz):
                        m1 = basis[r1]
                        k0 = (2 * m1[0], 2 * m1[1], 2 * m1[2])
                        sq[k0] = sq.get(k0, 0) + v1 * v1
                        for r2, v2 in nz[i_a + 1:]:
                            m2 = basis[r2]
                            k = (m1[0] + m2[0], m1[1] + m2[1], m1[2] + m2[2])
                            sq[k] = sq.get(k, 0) + 2 * v1 * v2
                    for ks, vs in sq.items():
                        if not vs:
                            continue
                        dv = d_i * vs
                        for km, vm in mult.items():
                            k = (ks[0] + km[0], ks[1] + km[1], ks[2] + km[2])
                            sos_poly[k] = sos_poly.get(k, 0) + dv * vm
            rem = dict(p_dict)
            for k, v in sos_poly.items():
                if v:
                    rem[k] = rem.get(k, Q(0)) - den_fac * v
            h_rem = poly3d_vws_to_homog_bern(rem, dab=dab, dy=dy)
            if min(h_rem) >= 0:
                den_p = lcm(*(v.denominator for v in p_dict.values())) if p_dict else 1
                max_p_int = max((abs(int(v * den_p)) for v in p_dict.values()), default=1)
                maj_exact = (max_p_int << (3 * bits + 10)) + den_p * sc_q.numerator * sos_l1_sum
                slot_b = max(16, (4 * maj_exact + 1).bit_length() + 18)
                return True, n_sq_3d, n_sq_2d, bits, slot_b, ms, tv
        return False, 0, 0, 0, 0, ms, tv


# ---------------------------------------------------------------------------
# Unified Point-Guided Lazy 3D State Certifier (Pure Bern vs Bern+SOS)
# ---------------------------------------------------------------------------

@dataclass
class Lazy3DStats:
    passed: bool
    mode: str
    total_leaves: int = 0
    bern0_leaves: int = 0
    bern_sub_nodes: int = 0
    sos_leaves: int = 0
    sos_fail: int = 0
    tot_sq_3d: int = 0
    tot_sq_2d: int = 0
    max_slot_bits: int = 0
    max_depth: int = 0
    n_y_segs_init: int = 0
    wall_ms: float = 0.0
    sdp_ms: float = 0.0
    reason: str = "OK"


def certify_state_ptguided_3d(
    st: LeafAffineState,
    use_sos: bool = True,
    sos_engine: ExactSOS3DEngine | None = None,
    use_hi_taylor_lowb: bool = True,
    max_leaves: int = 800,
    max_bern_sub_nodes: int = 2000,
) -> Lazy3DStats:
    """Certify LeafAffineState for one source state c in {-1, 0, +1}:
      - Tail j >= 1 certified in 0 BnB nodes via exact 3-vertex affine check.
      - Non-smooth leaves (90%): LAZY ep3 + LAZY Lorenz hinge slicing starting from 1 single region T x [0, K]!
      - Smooth low_beta leaves (10%): Taylor-(5,9) (or Taylor-3) y-segments + LAZY Lorenz slicing!
      - If use_sos=True: tries 0-split 3D Bernstein first, then 1-shot Exact Rational 3D SOS!
      - If use_sos=False: pure Affine 3D Barycentric-Triangle x y-Bernstein BnB (ZERO SOS)!
    """
    t0 = time.perf_counter()
    mode = ("lazy3d_sos" if use_sos else "lazy3d_bern") + ("_t9" if (st.has_smooth and use_hi_taylor_lowb) else "")
    dab = max(st.deg_ab, 2)
    if dab % 2 == 1:
        dab += 1

    # Tail check j >= 1
    if not st.has_smooth:
        _, tail_info = get_y_segments_for_state(st)
        ok_tail, _ = verify_tail_affine_jge1(tail_info[0], tail_info[1], tail_info[2], st.K)
        if not ok_tail:
            return Lazy3DStats(passed=False, mode=mode, reason="tail_jge1_failed")
        # Start with SINGLE region BASE_TRIANGLE x [0, K], lazy ep3!
        init_tasks = [(BASE_TRIANGLE, Q(0), st.K, st.A_y, st.B_y, st.C_y, True, False, 0)]
        n_y_init = 1
    else:
        y_segs, tail_info = get_y_segments_hi(st, use_hi_taylor=use_hi_taylor_lowb)
        ok_tail, _ = verify_tail_affine_jge1(tail_info[0], tail_info[1], tail_info[2], st.K)
        if not ok_tail:
            return Lazy3DStats(passed=False, mode=mode, reason="tail_jge1_failed")
        init_tasks = [
            (BASE_TRIANGLE, ya, yb, As, Bs, Cs, False, False, 0)
            for (ya, yb, As, Bs, Cs) in y_segs
        ]
        # Add tail0 (2D slice at y=K)
        A_tail, B_tail, C_tail, sum_erf_net, tail_err_q = tail_info
        K = st.K
        a_j0 = sum((v * (K ** k) for k, v in A_tail.items()), Q(0)) + sum_erf_net
        b_j0 = sum((v * (K ** k) for k, v in B_tail.items()), Q(0))
        c_j0 = sum((v * (K ** k) for k, v in C_tail.items()), Q(0)) - st.c * sum_erf_net - tail_err_q
        init_tasks.append((BASE_TRIANGLE, Q(0), Q(0), {0: a_j0}, {0: b_j0}, {0: c_j0}, False, True, 0))
        n_y_init = len(y_segs)

    stack = list(reversed(init_tasks))
    bern0 = bern_sub = sos_ok = sos_fail = tot_sq3 = tot_sq2 = max_slot = max_dep = 0
    sdp_ms = 0.0

    while stack:
        tri, ya, yb, A_base, B_base, C_base, lazy_ep3, is_t0, dep = stack.pop()
        if dep > max_dep:
            max_dep = dep
        if bern0 + sos_ok + len(stack) > max_leaves or bern_sub > max_bern_sub_nodes:
            return Lazy3DStats(
                passed=False, mode=mode, total_leaves=bern0 + sos_ok,
                bern0_leaves=bern0, bern_sub_nodes=bern_sub, sos_leaves=sos_ok,
                sos_fail=sos_fail, tot_sq_3d=tot_sq3, tot_sq_2d=tot_sq2,
                max_slot_bits=max_slot, max_depth=max_dep, n_y_segs_init=n_y_init,
                wall_ms=(time.perf_counter() - t0) * 1000.0, sdp_ms=sdp_ms,
                reason="limit_exceeded",
            )

        folded_h, crossing_h = classify_hinges_on_tri(st.hinges, tri)
        F_eff = add_poly2d(st.F_ab, folded_h)
        thetas: list[Q] = []
        if crossing_h:
            for line, w, lo, hi in crossing_h:
                ratio = hi / (hi - lo)
                num = max(0, min(256, (ratio.numerator * 256) // ratio.denominator))
                th = Q(num, 256)
                thetas.append(th)
                if th > 0:
                    F_eff = add_linear_to_poly2d(F_eff, line, w * th)

        rhc_s_vals: list[tuple[Line, Q, Q]] = []
        if st.rhcs:
            s_bits = 16 if dep < 6 else 22
            s_den = 1 << s_bits
            for line, w in st.rhcs:
                vals = [eval_line(line, v) for v in tri]
                lo, hi = min(vals), max(vals)
                if hi <= 0:
                    continue
                mid = (max(Q(0), lo) + hi) / 2
                if mid <= 0:
                    mid = hi
                num = mid.numerator * (s_den * s_den)
                m_i = isqrt(num // mid.denominator)
                if m_i * m_i * mid.denominator < num:
                    m_i += 1
                s_q = Q(max(1, m_i), s_den)
                rhc_s_vals.append((line, w, s_q))
                c0, ca, cb = line
                F_eff = add_linear_to_poly2d(F_eff, (c0 + s_q * s_q, ca, cb), -w / (2 * s_q))

        C_eff = dict(C_base)
        crossing_ep3: list[tuple[Q, Q]] = []
        if lazy_ep3:
            for t_q, wt in st.ep3:
                if t_q <= ya:
                    C_eff = add_poly1d(C_eff, expand_shifted_poly1d([Q(0), Q(0), Q(0), wt], t_q))
                elif t_q < yb:
                    crossing_ep3.append((t_q, wt))

        deg_y = 0 if is_t0 else max(
            max(A_base.keys(), default=0), max(B_base.keys(), default=0), max(C_eff.keys(), default=0)
        )

        # Pure Bernstein fast path when use_sos=False AND no crossing hinges / ep3 / RHC!
        if (not use_sos) and (not crossing_h) and (not crossing_ep3) and (not st.rhcs):
            ok3, nd3, dp3 = prove_3d_tri_seg_pos_homog(
                F_eff, A_base, B_base, C_eff, tri, ya, yb,
                deg_ab=dab, deg_y=deg_y,
                max_nodes=max(16, max_bern_sub_nodes - bern_sub),
                max_depth=16,
            )
            bern_sub += nd3
            if dep + dp3 > max_dep:
                max_dep = dep + dp3
            if ok3:
                # Count leaves = (nd3 + 1) // 2 in binary tree!
                bern0 += (nd3 + 1) // 2
                continue
            return Lazy3DStats(
                passed=False, mode=mode, total_leaves=bern0 + sos_ok,
                bern0_leaves=bern0, bern_sub_nodes=bern_sub, max_depth=max_dep,
                n_y_segs_init=n_y_init, wall_ms=(time.perf_counter() - t0) * 1000.0,
                reason="pure_3d_bern_failed",
            )

        # Fast 0.05ms float falsification check (also locates worst point (a*, b*, y*)!)
        p_dict = build_3d_vw_s(F_eff, A_base, B_base, C_eff, tri, ya, yb)
        fmin, v_min, w_min, s_min = fast_min_3d_pt(p_dict)
        if fmin >= -1e-9:
            # 1) Try 0-split 3D homogeneous Bernstein!
            H0, _ = build_3d_homog_tri_seg(F_eff, A_base, B_base, C_eff, tri, ya, yb, dab, deg_y)
            if min(H0) >= 0:
                bern0 += 1
                bern_sub += 1
                mx = max(abs(x) for x in H0)
                sb = max(16, (4 * mx + 1).bit_length() + 1)
                if sb > max_slot:
                    max_slot = sb
                continue
            # 2) If use_sos=True, try 1-shot Exact Rational 3D Putinar/SOS!
            if use_sos and sos_engine is not None:
                ok_s, nsq3, nsq2, rbits, slot_b, ms, _tv = sos_engine.prove_exact(p_dict, dab=dab, dy=max(deg_y, 2))
                sdp_ms += ms
                if ok_s:
                    sos_ok += 1
                    tot_sq3 += nsq3
                    tot_sq2 += nsq2
                    if slot_b > max_slot:
                        max_slot = slot_b
                    continue
                sos_fail += 1
            else:
                bern_sub += 1

        # Point-guided splitting at (a*, b*, y*)!
        u_min = 1.0 - v_min - w_min
        a_star = u_min * float(tri[0][0]) + v_min * float(tri[1][0]) + w_min * float(tri[2][0])
        b_star = u_min * float(tri[0][1]) + v_min * float(tri[1][1]) + w_min * float(tri[2][1])
        y_star = 0.5 * float(ya + yb) + 0.5 * float(yb - ya) * s_min

        best_ep_loss = 0.0
        best_ep_t: Q | None = None
        for t_q, wt in crossing_ep3:
            dt = y_star - float(t_q)
            if dt > 0:
                loss = float(wt) * (dt ** 3)
                if loss > best_ep_loss:
                    best_ep_loss = loss
                    best_ep_t = t_q

        best_h_loss = 0.0
        best_h_line: Line | None = None
        for (line, w, lo, hi), th in zip(crossing_h, thetas):
            lv = float(line[0]) + float(line[1]) * a_star + float(line[2]) * b_star
            loss = float(w) * (max(0.0, lv) - float(th) * lv)
            if loss > best_h_loss:
                best_h_loss = loss
                best_h_line = line

        best_rhc_loss = 0.0
        for line, w, s_q in rhc_s_vals:
            rv = max(0.0, float(line[0]) + float(line[1]) * a_star + float(line[2]) * b_star)
            sf = float(s_q)
            loss = float(w) * ((rv + sf * sf) / (2.0 * sf) - math.sqrt(rv))
            if loss > best_rhc_loss:
                best_rhc_loss = loss

        if best_ep_t is not None and best_ep_loss >= max(best_h_loss, best_rhc_loss) and best_ep_loss > 1e-9:
            stack.append((tri, best_ep_t, yb, A_base, B_base, C_base, lazy_ep3, is_t0, dep + 1))
            stack.append((tri, ya, best_ep_t, A_base, B_base, C_base, lazy_ep3, is_t0, dep + 1))
            continue
        if best_h_line is not None and best_h_loss >= best_rhc_loss and best_h_loss > 1e-9:
            sub = split_triangle_by_line(tri, best_h_line)
            if len(sub) > 1:
                for t in reversed(sub):
                    stack.append((t, ya, yb, A_base, B_base, C_base, lazy_ep3, is_t0, dep + 1))
                continue
        if best_rhc_loss > 1e-9:
            tL, tR = bisect_triangle_longest_edge(tri)
            stack.append((tR, ya, yb, A_base, B_base, C_base, lazy_ep3, is_t0, dep + 1))
            stack.append((tL, ya, yb, A_base, B_base, C_base, lazy_ep3, is_t0, dep + 1))
            continue
        if crossing_h:
            best_h = max(crossing_h, key=lambda item: item[1] * item[3] * (-item[2]) / (item[3] - item[2]))
            sub = split_triangle_by_line(tri, best_h[0])
            if len(sub) > 1:
                for t in reversed(sub):
                    stack.append((t, ya, yb, A_base, B_base, C_base, lazy_ep3, is_t0, dep + 1))
                continue
        if crossing_ep3:
            t_pick = crossing_ep3[len(crossing_ep3) // 2][0]
            stack.append((tri, t_pick, yb, A_base, B_base, C_base, lazy_ep3, is_t0, dep + 1))
            stack.append((tri, ya, t_pick, A_base, B_base, C_base, lazy_ep3, is_t0, dep + 1))
            continue

        # Pure polynomial refinement: split y if wide, else bisect triangle!
        v0, v1, v2 = tri
        max_d2 = max(
            (v0[0] - v1[0]) ** 2 + (v0[1] - v1[1]) ** 2,
            (v1[0] - v2[0]) ** 2 + (v1[1] - v2[1]) ** 2,
            (v2[0] - v0[0]) ** 2 + (v2[1] - v0[1]) ** 2,
        )
        dy_w = yb - ya
        if (not is_t0) and deg_y > 0 and ((dy_w * dy_w > max_d2 * Q(4)) or (dep % 3 == 0 and dy_w > Q(1))):
            ym = (ya + yb) / 2
            stack.append((tri, ym, yb, A_base, B_base, C_base, lazy_ep3, is_t0, dep + 1))
            stack.append((tri, ya, ym, A_base, B_base, C_base, lazy_ep3, is_t0, dep + 1))
        else:
            tL, tR = bisect_triangle_longest_edge(tri)
            stack.append((tR, ya, yb, A_base, B_base, C_base, lazy_ep3, is_t0, dep + 1))
            stack.append((tL, ya, yb, A_base, B_base, C_base, lazy_ep3, is_t0, dep + 1))

    return Lazy3DStats(
        passed=True,
        mode=mode,
        total_leaves=bern0 + sos_ok,
        bern0_leaves=bern0,
        bern_sub_nodes=bern_sub,
        sos_leaves=sos_ok,
        sos_fail=sos_fail,
        tot_sq_3d=tot_sq3,
        tot_sq_2d=tot_sq2,
        max_slot_bits=max_slot,
        max_depth=max_dep,
        n_y_segs_init=n_y_init,
        wall_ms=(time.perf_counter() - t0) * 1000.0,
        sdp_ms=sdp_ms,
        reason="OK",
    )


# ---------------------------------------------------------------------------
# Polygon-First LP-Dual + Counterexample-Refined + Cost-Aware Hybrid 3D Engine
# ---------------------------------------------------------------------------

def _eval_poly2d_pts(F: Poly2D, pts_a: np.ndarray, pts_b: np.ndarray) -> np.ndarray:
    out = np.zeros_like(pts_a)
    for (ia, ib), v in F.items():
        if v:
            out += float(v) * (pts_a ** ia) * (pts_b ** ib)
    return out


def _eval_poly1d_pts(P: Poly1D, ys: np.ndarray) -> np.ndarray:
    out = np.zeros_like(ys)
    for k, v in P.items():
        if v:
            out += float(v) * (ys ** k)
    return out


def _sample_poly_2d(poly: Polygon, n_edge: int = 5) -> tuple[np.ndarray, np.ndarray]:
    pts = [(float(p[0]), float(p[1])) for p in poly]
    for t in triangulate_polygon(poly):
        v0 = (float(t[0][0]), float(t[0][1]))
        v1 = (float(t[1][0]), float(t[1][1]))
        v2 = (float(t[2][0]), float(t[2][1]))
        for i in range(n_edge + 1):
            for j in range(n_edge + 1 - i):
                u = (n_edge - i - j) / n_edge
                v = i / n_edge
                w = j / n_edge
                pts.append((u * v0[0] + v * v1[0] + w * v2[0], u * v0[1] + v * v1[1] + w * v2[1]))
    arr = np.array(pts, dtype=float)
    return arr[:, 0], arr[:, 1]


def _classify_hinges_on_poly(hinges: Sequence[tuple[Line, Q]], poly: Polygon):
    folded: Poly2D = {}
    crossing: list[tuple[Line, Q, Q, Q]] = []
    for line, w in hinges:
        vals = [eval_line(line, v) for v in poly]
        lo, hi = min(vals), max(vals)
        if lo >= 0:
            folded = add_linear_to_poly2d(folded, line, w)
        elif hi > 0:
            crossing.append((line, w, lo, hi))
    return folded, crossing


def _build_rhc_tangents_on_poly(
    rhcs: Sequence[tuple[Line, Q]],
    poly: Polygon,
    s_bits: int = 18,
) -> tuple[Poly2D, list[tuple[Line, Q, Q, Q, Q]]]:
    """Returns (F_rhc_linear_minorant, active_rhcs=[(line, w, s_q, lo, hi)])."""
    F_add: Poly2D = {}
    active: list[tuple[Line, Q, Q, Q, Q]] = []
    s_den = 1 << s_bits
    for line, w in rhcs:
        vals = [eval_line(line, v) for v in poly]
        lo, hi = min(vals), max(vals)
        if hi <= 0:
            continue
        mid = (max(Q(0), lo) + hi) / 2
        if mid <= 0:
            mid = hi
        num = mid.numerator * (s_den * s_den)
        m_i = isqrt(num // mid.denominator)
        if m_i * m_i * mid.denominator < num:
            m_i += 1
        s_q = Q(max(1, m_i), s_den)
        active.append((line, w, s_q, lo, hi))
        c0, ca, cb = line
        F_add = add_linear_to_poly2d(F_add, (c0 + s_q * s_q, ca, cb), -w / (2 * s_q))
    return F_add, active


def _solve_opt_theta_dual(
    F_base: Poly2D,
    A_y: Poly1D,
    B_y: Poly1D,
    C_y: Poly1D,
    crossing_h: list[tuple[Line, Q, Q, Q]],
    crossing_ep3: list[tuple[Q, Q]],
    active_rhc: list[tuple[Line, Q, Q, Q, Q]],
    poly: Polygon,
    ya: Q,
    yb: Q,
    is_t0: bool,
    extra_pts: list[tuple[float, float, float]],
):
    """Solve tiny HiGHS LP for optimal linear/cubic minorant weights theta in [0, 1].
    Returns (t_opt, th_h, th_e, cut_kind, cut_payload), where cut_kind in
    {None, 'hinge', 'ep3', 'rhc'}."""
    m_h = len(crossing_h)
    m_e = len(crossing_ep3)

    if is_t0 or yb == ya:
        ys = np.array([float(ya)], dtype=float)
    elif m_e == 0:
        ys = np.linspace(float(ya), float(yb), 25)
    else:
        ys = np.linspace(float(ya), float(yb), 17)

    n_edge = 6 if m_e == 0 else 4
    pa, pb = _sample_poly_2d(poly, n_edge=n_edge)

    Av = _eval_poly1d_pts(A_y, ys)
    Bv = _eval_poly1d_pts(B_y, ys)
    Cv = _eval_poly1d_pts(C_y, ys)
    Fv = _eval_poly2d_pts(F_base, pa, pb)

    if m_e == 0:
        vals3d = Fv[:, None] + pa[:, None] * Av[None, :] + pb[:, None] * Bv[None, :] + Cv[None, :]
        phi = np.min(vals3d, axis=1)
        pts_a, pts_b = pa, pb
        if extra_pts:
            ea = np.array([p[0] for p in extra_pts], dtype=float)
            eb = np.array([p[1] for p in extra_pts], dtype=float)
            ey = np.array([p[2] for p in extra_pts], dtype=float)
            ef = (
                _eval_poly2d_pts(F_base, ea, eb)
                + ea * _eval_poly1d_pts(A_y, ey)
                + eb * _eval_poly1d_pts(B_y, ey)
                + _eval_poly1d_pts(C_y, ey)
            )
            pts_a = np.concatenate([pts_a, ea])
            pts_b = np.concatenate([pts_b, eb])
            phi = np.concatenate([phi, ef])
        if m_h == 0:
            idx = int(np.argmin(phi))
            t_val = float(phi[idx])
            # Check RHC gap at worst point
            best_rhc = None
            best_rhc_g = 0.0
            for item in active_rhc:
                line, w, s_q, lo, hi = item
                rv = max(0.0, float(line[0]) + float(line[1]) * pts_a[idx] + float(line[2]) * pts_b[idx])
                sf = float(s_q)
                g = float(w) * ((rv + sf * sf) / (2.0 * sf) - math.sqrt(rv))
                if g > best_rhc_g:
                    best_rhc_g = g
                    best_rhc = item
            if best_rhc is not None and best_rhc_g > 1e-12:
                return t_val, [], [], "rhc", best_rhc
            return t_val, [], [], None, None

        Lmat = np.zeros((len(pts_a), m_h))
        for i, (line, w, lo, hi) in enumerate(crossing_h):
            Lmat[:, i] = float(w) * (float(line[0]) + float(line[1]) * pts_a + float(line[2]) * pts_b)
        c_obj = np.zeros(m_h + 1)
        c_obj[-1] = -1.0
        A_ub = np.hstack([-Lmat, np.ones((len(pts_a), 1))])
        bounds = [(0.0, 1.0)] * m_h + [(-1e12, 1e8)]
        res = linprog(c_obj, A_ub=A_ub, b_ub=phi, bounds=bounds, method="highs")
        if not res.success:
            return -1e9, [0.5] * m_h, [], "hinge", crossing_h[0][0]
        th_h = np.clip(res.x[:m_h], 0.0, 1.0)
        t_val = float(res.x[-1])
        alpha = np.maximum(0.0, -res.ineqlin.marginals)
        pos_L = np.maximum(0.0, Lmat)
        gaps_h = alpha @ (pos_L - Lmat * th_h[None, :])
        best_hi = int(np.argmax(gaps_h))
        best_h_g = float(gaps_h[best_hi])

        best_rhc = None
        best_rhc_g = 0.0
        for item in active_rhc:
            line, w, s_q, lo, hi = item
            rv = np.maximum(0.0, float(line[0]) + float(line[1]) * pts_a + float(line[2]) * pts_b)
            sf = float(s_q)
            g = float(alpha @ (float(w) * ((rv + sf * sf) / (2.0 * sf) - np.sqrt(rv))))
            if g > best_rhc_g:
                best_rhc_g = g
                best_rhc = item

        if best_rhc is not None and best_rhc_g > max(best_h_g, 1e-12):
            return t_val, th_h.tolist(), [], "rhc", best_rhc
        if best_h_g > 1e-12:
            return t_val, th_h.tolist(), [], "hinge", crossing_h[best_hi][0]
        return t_val, th_h.tolist(), [], None, None

    # General case: crossing_ep3 non-empty -> 3D (a, b, y) sample LP
    vals3d = Fv[:, None] + pa[:, None] * Av[None, :] + pb[:, None] * Bv[None, :] + Cv[None, :]
    n2, ny = len(pa), len(ys)
    N = n2 * ny
    pts_a = np.repeat(pa, ny)
    pts_b = np.repeat(pb, ny)
    pts_y = np.tile(ys, n2)
    phi = vals3d.reshape(N)
    if extra_pts:
        ea = np.array([p[0] for p in extra_pts], dtype=float)
        eb = np.array([p[1] for p in extra_pts], dtype=float)
        ey = np.array([p[2] for p in extra_pts], dtype=float)
        ef = (
            _eval_poly2d_pts(F_base, ea, eb)
            + ea * _eval_poly1d_pts(A_y, ey)
            + eb * _eval_poly1d_pts(B_y, ey)
            + _eval_poly1d_pts(C_y, ey)
        )
        pts_a = np.concatenate([pts_a, ea])
        pts_b = np.concatenate([pts_b, eb])
        pts_y = np.concatenate([pts_y, ey])
        phi = np.concatenate([phi, ef])
    N_tot = len(phi)
    Lmat = np.zeros((N_tot, m_h + m_e))
    for i, (line, w, lo, hi) in enumerate(crossing_h):
        Lmat[:, i] = float(w) * (float(line[0]) + float(line[1]) * pts_a + float(line[2]) * pts_b)
    for j, (t_q, wt) in enumerate(crossing_ep3):
        Lmat[:, m_h + j] = float(wt) * ((pts_y - float(t_q)) ** 3)
    c_obj = np.zeros(m_h + m_e + 1)
    c_obj[-1] = -1.0
    A_ub = np.hstack([-Lmat, np.ones((N_tot, 1))])
    bounds = [(0.0, 1.0)] * (m_h + m_e) + [(-1e12, 1e8)]
    res = linprog(c_obj, A_ub=A_ub, b_ub=phi, bounds=bounds, method="highs")
    if not res.success:
        return -1e9, [0.5] * m_h, [0.0] * m_e, "ep3", crossing_ep3[0][0]
    th_all = np.clip(res.x[: m_h + m_e], 0.0, 1.0)
    t_val = float(res.x[-1])
    alpha = np.maximum(0.0, -res.ineqlin.marginals)
    pos_L = np.maximum(0.0, Lmat)
    gaps = alpha @ (pos_L - Lmat * th_all[None, :])
    best_idx = int(np.argmax(gaps))
    best_g = float(gaps[best_idx])

    best_rhc = None
    best_rhc_g = 0.0
    for item in active_rhc:
        line, w, s_q, lo, hi = item
        rv = np.maximum(0.0, float(line[0]) + float(line[1]) * pts_a + float(line[2]) * pts_b)
        sf = float(s_q)
        g = float(alpha @ (float(w) * ((rv + sf * sf) / (2.0 * sf) - np.sqrt(rv))))
        if g > best_rhc_g:
            best_rhc_g = g
            best_rhc = item

    if best_rhc is not None and best_rhc_g > max(best_g, 1e-12):
        return t_val, th_all[:m_h].tolist(), th_all[m_h:].tolist(), "rhc", best_rhc
    if best_g > 1e-12:
        if best_idx < m_h:
            return t_val, th_all[:m_h].tolist(), th_all[m_h:].tolist(), "hinge", crossing_h[best_idx][0]
        return t_val, th_all[:m_h].tolist(), th_all[m_h:].tolist(), "ep3", crossing_ep3[best_idx - m_h][0]
    return t_val, th_all[:m_h].tolist(), th_all[m_h:].tolist(), None, None


@dataclass
class PolyLP3DStats:
    passed: bool
    mode: str
    total_leaves: int = 0
    bern_leaves: int = 0
    bern0_leaves: int = 0
    bern_sub_nodes: int = 0
    sos_leaves: int = 0
    sos_fail: int = 0
    n_lp_calls: int = 0
    n_polys_final: int = 0
    n_tris_from_lp: int = 0
    tot_sq_3d: int = 0
    tot_sq_2d: int = 0
    max_slot_bits: int = 0
    max_depth: int = 0
    n_y_segs_init: int = 0
    vol_verified: bool = False
    wall_ms: float = 0.0
    lp_ms: float = 0.0
    sdp_ms: float = 0.0
    reason: str = "OK"


def certify_state_poly_lp_3d(
    st: LeafAffineState,
    use_sos: bool = True,
    sos_engine: ExactSOS3DEngine | None = None,
    fast_bern_max_nodes: int = 1,
    use_hi_taylor_lowb: bool = True,
    max_leaves: int = 2500,
    max_bern_sub_nodes: int = 15000,
    max_depth_cap: int = 22,
) -> PolyLP3DStats:
    """Polygon-First LP-Dual + Counterexample-Refined + Cost-Aware Hybrid 3D Certifier.

    Modes:
      - use_sos=False: Pure Affine 3D Barycentric-Bernstein on LP-Dual polygon partition.
      - use_sos=True, fast_bern_max_nodes=1: 0-split Bern -> 1-shot Exact Rational 3D SOS (Min-Leaves).
      - use_sos=True, fast_bern_max_nodes=13: Up to 7 Bern leaves (depth<=3) -> 1-shot Exact 3D SOS (Lean-Optimal).

    Verifies exact 3D domain volume conservation (sum area2 * dy == 2 * K) on every certified state!
    """
    t0 = time.perf_counter()
    if not use_sos:
        mode = "polylp_pure_bern"
    elif fast_bern_max_nodes <= 1:
        mode = "polylp_minleaves_sos"
    else:
        mode = f"polylp_leanopt_b{fast_bern_max_nodes}_sos"
    dab = max(st.deg_ab, 2)
    if dab % 2 == 1:
        dab += 1

    # Step 1: Exact 0-BnB 3-vertex affine tail check (j = 1..12)
    if not st.has_smooth:
        _, tail_info = get_y_segments_for_state(st)
        ok_tail, _ = verify_tail_affine_jge1(tail_info[0], tail_info[1], tail_info[2], st.K)
        if not ok_tail:
            return PolyLP3DStats(passed=False, mode=mode, reason="tail_jge1_failed")
        init_tasks = [(BASE_TRIANGLE, Q(0), st.K, st.A_y, st.B_y, st.C_y, True, False, 0)]
        n_y_init = 1
    else:
        y_segs, tail_info = get_y_segments_hi(st, use_hi_taylor=use_hi_taylor_lowb)
        ok_tail, _ = verify_tail_affine_jge1(tail_info[0], tail_info[1], tail_info[2], st.K)
        if not ok_tail:
            return PolyLP3DStats(passed=False, mode=mode, reason="tail_jge1_failed")
        init_tasks = [
            (BASE_TRIANGLE, ya, yb, As, Bs, Cs, False, False, 0)
            for (ya, yb, As, Bs, Cs) in y_segs
        ]
        A_tail, B_tail, C_tail, sum_erf_net, tail_err_q = tail_info
        K = st.K
        a_j0 = sum((v * (K ** k) for k, v in A_tail.items()), Q(0)) + sum_erf_net
        b_j0 = sum((v * (K ** k) for k, v in B_tail.items()), Q(0))
        c_j0 = sum((v * (K ** k) for k, v in C_tail.items()), Q(0)) - st.c * sum_erf_net - tail_err_q
        init_tasks.append((BASE_TRIANGLE, Q(0), Q(0), {0: a_j0}, {0: b_j0}, {0: c_j0}, False, True, 0))
        n_y_init = len(y_segs)

    poly_stack = list(reversed(init_tasks))
    bern_leaves = bern0 = bern_sub = sos_ok = sos_fail = 0
    n_lp = n_polys_final = n_tris_lp = tot_sq3 = tot_sq2 = max_slot = max_dep = 0
    lp_ms = sdp_ms = 0.0
    vol_compact = Q(0)
    area_t0 = Q(0)

    def _split_poly_by_cut(poly: Polygon, ya: Q, yb: Q, A_b, B_b, C_b, lazy_ep3: bool, is_t0: bool, dep: int,
                           cut_kind, cut_payload, crossing_h, crossing_ep3, active_rhc) -> bool:
        if cut_kind == "ep3" and cut_payload is not None:
            t_cut = cut_payload
            if ya < t_cut < yb:
                poly_stack.append((poly, t_cut, yb, A_b, B_b, C_b, lazy_ep3, is_t0, dep + 1))
                poly_stack.append((poly, ya, t_cut, A_b, B_b, C_b, lazy_ep3, is_t0, dep + 1))
                return True
        if cut_kind == "hinge" and cut_payload is not None:
            p_pos = clip_polygon_halfplane(poly, cut_payload, keep_ge=True)
            p_neg = clip_polygon_halfplane(poly, cut_payload, keep_ge=False)
            if p_pos and p_neg:
                poly_stack.append((p_neg, ya, yb, A_b, B_b, C_b, lazy_ep3, is_t0, dep + 1))
                poly_stack.append((p_pos, ya, yb, A_b, B_b, C_b, lazy_ep3, is_t0, dep + 1))
                return True
        if cut_kind == "rhc" and cut_payload is not None:
            line, w, s_q, lo, hi = cut_payload
            c0, ca, cb = line
            # Cut at R = 0 first if crossing zero; hi/4 near sqrt(0); else midpoint (lo + hi)/2
            if lo < 0 < hi:
                lvl = Q(0)
            elif lo <= 0:
                lvl = hi / 4
            else:
                lvl = (lo + hi) / 2
            cut_line = (c0 - lvl, ca, cb)
            p_pos = clip_polygon_halfplane(poly, cut_line, keep_ge=True)
            p_neg = clip_polygon_halfplane(poly, cut_line, keep_ge=False)
            if p_pos and p_neg:
                poly_stack.append((p_neg, ya, yb, A_b, B_b, C_b, lazy_ep3, is_t0, dep + 1))
                poly_stack.append((p_pos, ya, yb, A_b, B_b, C_b, lazy_ep3, is_t0, dep + 1))
                return True
        # Fallbacks: remaining crossing hinge -> ep3 -> rhc -> geometric bisection
        if crossing_h:
            bh = max(crossing_h, key=lambda it: it[1] * it[3] * (-it[2]) / (it[3] - it[2]))
            p_pos = clip_polygon_halfplane(poly, bh[0], keep_ge=True)
            p_neg = clip_polygon_halfplane(poly, bh[0], keep_ge=False)
            if p_pos and p_neg:
                poly_stack.append((p_neg, ya, yb, A_b, B_b, C_b, lazy_ep3, is_t0, dep + 1))
                poly_stack.append((p_pos, ya, yb, A_b, B_b, C_b, lazy_ep3, is_t0, dep + 1))
                return True
        if crossing_ep3:
            t_pick = crossing_ep3[len(crossing_ep3) // 2][0]
            poly_stack.append((poly, t_pick, yb, A_b, B_b, C_b, lazy_ep3, is_t0, dep + 1))
            poly_stack.append((poly, ya, t_pick, A_b, B_b, C_b, lazy_ep3, is_t0, dep + 1))
            return True
        if active_rhc:
            line, w, s_q, lo, hi = active_rhc[0]
            c0, ca, cb = line
            lvl = Q(0) if (lo < 0 < hi) else (lo + hi) / 2
            cut_line = (c0 - lvl, ca, cb)
            p_pos = clip_polygon_halfplane(poly, cut_line, keep_ge=True)
            p_neg = clip_polygon_halfplane(poly, cut_line, keep_ge=False)
            if p_pos and p_neg:
                poly_stack.append((p_neg, ya, yb, A_b, B_b, C_b, lazy_ep3, is_t0, dep + 1))
                poly_stack.append((p_pos, ya, yb, A_b, B_b, C_b, lazy_ep3, is_t0, dep + 1))
                return True
        # Pure geometric split: split y if wide, else triangulate & bisect longest edge
        if (not is_t0) and (yb - ya) > Q(1, 4):
            # Compare y-width vs 2D diameter
            xs = [p[0] for p in poly]
            ys_p = [p[1] for p in poly]
            diam2 = (max(xs) - min(xs)) ** 2 + (max(ys_p) - min(ys_p)) ** 2
            dy_w = yb - ya
            if dy_w * dy_w > diam2 * Q(2) or (dep % 2 == 0 and dy_w > Q(1)):
                ym = (ya + yb) / 2
                poly_stack.append((poly, ym, yb, A_b, B_b, C_b, lazy_ep3, is_t0, dep + 1))
                poly_stack.append((poly, ya, ym, A_b, B_b, C_b, lazy_ep3, is_t0, dep + 1))
                return True
        tris = triangulate_polygon(poly)
        if len(tris) > 1:
            for tr in reversed(tris):
                poly_stack.append((tr, ya, yb, A_b, B_b, C_b, lazy_ep3, is_t0, dep + 1))
            return True
        tL, tR = bisect_triangle_longest_edge(tris[0])
        poly_stack.append((tR, ya, yb, A_b, B_b, C_b, lazy_ep3, is_t0, dep + 1))
        poly_stack.append((tL, ya, yb, A_b, B_b, C_b, lazy_ep3, is_t0, dep + 1))
        return True

    while poly_stack:
        poly, ya, yb, A_base, B_base, C_base, lazy_ep3, is_t0, dep = poly_stack.pop()
        if dep > max_dep:
            max_dep = dep
        if (bern_leaves + sos_ok + len(poly_stack) > max_leaves) or (bern_sub > max_bern_sub_nodes) or (dep > max_depth_cap):
            return PolyLP3DStats(
                passed=False, mode=mode, total_leaves=bern_leaves + sos_ok,
                bern_leaves=bern_leaves, bern0_leaves=bern0, bern_sub_nodes=bern_sub,
                sos_leaves=sos_ok, sos_fail=sos_fail, n_lp_calls=n_lp,
                n_polys_final=n_polys_final, n_tris_from_lp=n_tris_lp,
                tot_sq_3d=tot_sq3, tot_sq_2d=tot_sq2, max_slot_bits=max_slot,
                max_depth=max_dep, n_y_segs_init=n_y_init, vol_verified=False,
                wall_ms=(time.perf_counter() - t0) * 1000.0, lp_ms=lp_ms, sdp_ms=sdp_ms,
                reason="limit_exceeded",
            )

        folded_h, crossing_h = _classify_hinges_on_poly(st.hinges, poly)
        F_base = add_poly2d(st.F_ab, folded_h)
        active_rhc: list[tuple[Line, Q, Q, Q, Q]] = []
        if st.rhcs:
            F_rhc, active_rhc = _build_rhc_tangents_on_poly(st.rhcs, poly, s_bits=18 if dep < 6 else 24)
            F_base = add_poly2d(F_base, F_rhc)

        C_base_loc = dict(C_base)
        crossing_ep3: list[tuple[Q, Q]] = []
        if lazy_ep3:
            for t_q, wt in st.ep3:
                if t_q <= ya:
                    C_base_loc = add_poly1d(C_base_loc, expand_shifted_poly1d([Q(0), Q(0), Q(0), wt], t_q))
                elif t_q < yb:
                    crossing_ep3.append((t_q, wt))

        # Counterexample-refined LP loop on polygon `poly`
        extra_pts: list[tuple[float, float, float]] = []
        accepted = False
        F_eff: Poly2D = F_base
        C_eff: Poly1D = C_base_loc
        tris: list[Triangle] = []
        p_dicts: list[dict[tuple[int, int, int], Q]] = []
        cut_kind = None
        cut_payload = None

        for _cut_round in range(3):
            tl0 = time.perf_counter()
            n_lp += 1
            t_opt, th_h, th_e, cut_kind, cut_payload = _solve_opt_theta_dual(
                F_base, A_base, B_base, C_base_loc,
                crossing_h, crossing_ep3, active_rhc,
                poly, ya, yb, is_t0, extra_pts,
            )
            lp_ms += (time.perf_counter() - tl0) * 1000.0

            t_thresh = 1e-6 if dep < 10 else 1e-9
            if t_opt <= t_thresh and (cut_kind is not None or crossing_h or crossing_ep3 or active_rhc):
                break

            # Quantize optimal thetas to exact rationals k/1024 (use 4096 if t_opt very tight!)
            q_den = 4096 if t_opt < 1e-3 else 1024
            F_eff = dict(F_base)
            for (line, w, lo, hi), th in zip(crossing_h, th_h):
                tq = Q(max(0, min(q_den, int(round(th * q_den)))), q_den)
                if tq > 0:
                    F_eff = add_linear_to_poly2d(F_eff, line, w * tq)
            C_eff = dict(C_base_loc)
            for (t_q, wt), th in zip(crossing_ep3, th_e):
                tq = Q(max(0, min(q_den, int(round(th * q_den)))), q_den)
                if tq > 0:
                    C_eff = add_poly1d(C_eff, expand_shifted_poly1d([Q(0), Q(0), Q(0), wt * tq], t_q))

            tris = triangulate_polygon(poly)
            p_dicts = []
            worst_fmin = 1e30
            worst_pt = None
            for tr in tris:
                pd = build_3d_vw_s(F_eff, A_base, B_base, C_eff, tr, ya, yb)
                p_dicts.append(pd)
                fm, vm, wm, sm = fast_min_3d_pt(pd)
                if fm < worst_fmin:
                    worst_fmin = fm
                    um = 1.0 - vm - wm
                    a_s = um * float(tr[0][0]) + vm * float(tr[1][0]) + wm * float(tr[2][0])
                    b_s = um * float(tr[0][1]) + vm * float(tr[1][1]) + wm * float(tr[2][1])
                    y_s = float(ya) if is_t0 else (0.5 * float(ya + yb) + 0.5 * float(yb - ya) * sm)
                    worst_pt = (a_s, b_s, y_s)

            if worst_fmin >= -1e-10:
                accepted = True
                break
            if worst_pt is not None and (crossing_h or crossing_ep3):
                extra_pts.append(worst_pt)
            else:
                break

        if not accepted:
            _split_poly_by_cut(
                poly, ya, yb, A_base, B_base, C_base, lazy_ep3, is_t0, dep,
                cut_kind, cut_payload, crossing_h, crossing_ep3, active_rhc,
            )
            continue

        # Polygon accepted! Certify each triangle of `tris` via local `tri_stack` (preserves clean dyadic splits)!
        n_polys_final += 1
        n_tris_lp += len(tris)
        deg_y = 0 if is_t0 else max(
            max(A_base.keys(), default=0), max(B_base.keys(), default=0), max(C_eff.keys(), default=0)
        )

        tri_stack = [(tr, ya, yb, pd, dep) for tr, pd in zip(reversed(tris), reversed(p_dicts))]
        while tri_stack:
            tr, t_ya, t_yb, pd, t_dep = tri_stack.pop()
            if t_dep > max_dep:
                max_dep = t_dep
            if (bern_leaves + sos_ok + len(poly_stack) + len(tri_stack) > max_leaves) or (bern_sub > max_bern_sub_nodes) or (t_dep > max_depth_cap):
                return PolyLP3DStats(
                    passed=False, mode=mode, total_leaves=bern_leaves + sos_ok,
                    bern_leaves=bern_leaves, bern0_leaves=bern0, bern_sub_nodes=bern_sub,
                    sos_leaves=sos_ok, sos_fail=sos_fail, n_lp_calls=n_lp,
                    n_polys_final=n_polys_final, n_tris_from_lp=n_tris_lp,
                    tot_sq_3d=tot_sq3, tot_sq_2d=tot_sq2, max_slot_bits=max_slot,
                    max_depth=max_dep, n_y_segs_init=n_y_init, vol_verified=False,
                    wall_ms=(time.perf_counter() - t0) * 1000.0, lp_ms=lp_ms, sdp_ms=sdp_ms,
                    reason="limit_exceeded",
                )
            if pd is None:
                pd = build_3d_vw_s(F_eff, A_base, B_base, C_eff, tr, t_ya, t_yb)

            # 1) Try 0-split 3D homogeneous Bernstein (always first!)
            H0, _ = build_3d_homog_tri_seg(F_eff, A_base, B_base, C_eff, tr, t_ya, t_yb, dab, deg_y)
            if min(H0) >= 0:
                bern0 += 1
                bern_leaves += 1
                bern_sub += 1
                mx = max(abs(x) for x in H0)
                max_slot = max(max_slot, max(16, (4 * mx + 1).bit_length() + 1))
                if is_t0:
                    area_t0 += poly_area2(tr)
                else:
                    vol_compact += poly_area2(tr) * (t_yb - t_ya)
                continue

            # 2) Pure Affine 3D Bernstein mode (use_sos=False)
            if not use_sos:
                ok3, nd3, dp3 = prove_3d_tri_seg_pos_homog(
                    F_eff, A_base, B_base, C_eff, tr, t_ya, t_yb,
                    deg_ab=dab, deg_y=deg_y,
                    max_nodes=max(16, max_bern_sub_nodes - bern_sub),
                    max_depth=24,
                )
                bern_sub += nd3
                if ok3:
                    max_dep = max(max_dep, t_dep + dp3)
                    bern_leaves += (nd3 + 1) // 2
                    if is_t0:
                        area_t0 += poly_area2(tr)
                    else:
                        vol_compact += poly_area2(tr) * (t_yb - t_ya)
                    continue
                # Off-grid negative under fixed theta -> bisect & re-optimize theta on poly_stack!
                tL, tR = bisect_triangle_longest_edge(tr)
                poly_stack.append((tR, t_ya, t_yb, A_base, B_base, C_base, lazy_ep3, is_t0, t_dep + 1))
                poly_stack.append((tL, t_ya, t_yb, A_base, B_base, C_base, lazy_ep3, is_t0, t_dep + 1))
                continue

            # 3) Cost-Aware Fast Bernstein check (if fast_bern_max_nodes > 1) BEFORE SOS!
            if fast_bern_max_nodes > 1:
                ok_fb, nd_fb, dp_fb = prove_3d_tri_seg_pos_homog(
                    F_eff, A_base, B_base, C_eff, tr, t_ya, t_yb,
                    deg_ab=dab, deg_y=deg_y,
                    max_nodes=fast_bern_max_nodes,
                    max_depth=max(4, int(math.log2(fast_bern_max_nodes)) + 1),
                )
                if ok_fb:
                    bern_sub += nd_fb
                    max_dep = max(max_dep, t_dep + dp_fb)
                    bern_leaves += (nd_fb + 1) // 2
                    if is_t0:
                        area_t0 += poly_area2(tr)
                    else:
                        vol_compact += poly_area2(tr) * (t_yb - t_ya)
                    continue

            # 4) 1-Shot Exact Rational 3D Putinar/SOS!
            tv = -1e9
            if sos_engine is not None:
                ok_s, nsq3, nsq2, rbits, slot_b, ms, tv = sos_engine.prove_exact(pd, dab=dab, dy=max(deg_y, 2))
                sdp_ms += ms
                if ok_s:
                    sos_ok += 1
                    tot_sq3 += nsq3
                    tot_sq2 += nsq2
                    max_slot = max(max_slot, slot_b)
                    if is_t0:
                        area_t0 += poly_area2(tr)
                    else:
                        vol_compact += poly_area2(tr) * (t_yb - t_ya)
                    continue
                sos_fail += 1

            # SOS failed:
            # If negative off-grid (tv <= 0) OR stalled >3 dyadic splits under crossing hinges/ep3/rhc,
            # abandon stale quantized (F_eff, C_eff) and split via LP-dual / hinge cut onto poly_stack!
            if (tv <= 0.0 or t_dep >= dep + 3) and (crossing_h or crossing_ep3 or active_rhc):
                _split_poly_by_cut(
                    tr, t_ya, t_yb, A_base, B_base, C_base, lazy_ep3, is_t0, t_dep,
                    None, None, crossing_h, crossing_ep3, active_rhc,
                )
            else:
                # Positive conditioning failure: clean dyadic split keeping (F_eff, C_eff)!
                if (not is_t0) and deg_y > 0 and (
                    (t_yb - t_ya) > Q(1) or ((t_yb - t_ya) > Q(1, 16) and t_dep % 2 == 0)
                ):
                    ym = (t_ya + t_yb) / 2
                    tri_stack.append((tr, ym, t_yb, None, t_dep + 1))
                    tri_stack.append((tr, t_ya, ym, None, t_dep + 1))
                else:
                    tL, tR = bisect_triangle_longest_edge(tr)
                    tri_stack.append((tR, t_ya, t_yb, None, t_dep + 1))
                    tri_stack.append((tL, t_ya, t_yb, None, t_dep + 1))

    vol_ok = (vol_compact == Q(2) * st.K) and ((not st.has_smooth) or (area_t0 == Q(2)))
    if not vol_ok:
        return PolyLP3DStats(
            passed=False, mode=mode, total_leaves=bern_leaves + sos_ok,
            bern_leaves=bern_leaves, bern0_leaves=bern0, bern_sub_nodes=bern_sub,
            sos_leaves=sos_ok, sos_fail=sos_fail, n_lp_calls=n_lp,
            n_polys_final=n_polys_final, n_tris_from_lp=n_tris_lp,
            tot_sq_3d=tot_sq3, tot_sq_2d=tot_sq2, max_slot_bits=max_slot,
            max_depth=max_dep, n_y_segs_init=n_y_init, vol_verified=False,
            wall_ms=(time.perf_counter() - t0) * 1000.0, lp_ms=lp_ms, sdp_ms=sdp_ms,
            reason=f"volume_mismatch({vol_compact}!={Q(2)*st.K})",
        )

    return PolyLP3DStats(
        passed=True,
        mode=mode,
        total_leaves=bern_leaves + sos_ok,
        bern_leaves=bern_leaves,
        bern0_leaves=bern0,
        bern_sub_nodes=bern_sub,
        sos_leaves=sos_ok,
        sos_fail=sos_fail,
        n_lp_calls=n_lp,
        n_polys_final=n_polys_final,
        n_tris_from_lp=n_tris_lp,
        tot_sq_3d=tot_sq3,
        tot_sq_2d=tot_sq2,
        max_slot_bits=max_slot,
        max_depth=max_dep,
        n_y_segs_init=n_y_init,
        vol_verified=True,
        wall_ms=(time.perf_counter() - t0) * 1000.0,
        lp_ms=lp_ms,
        sdp_ms=sdp_ms,
        reason="OK",
    )


def certify_state_fullslice_bern(
    st: LeafAffineState,
    use_hi_taylor_lowb: bool = True,
    max_bern_nodes_per_tri: int = 2000,
) -> dict:
    """Naive Full-Arrangement Affine Slicing + Pure 3D Barycentric Bernstein baseline
    (no LP-Dual hinge minorization, no SOS). Used for 4-way ablation comparison."""
    t0 = time.perf_counter()
    dab = max(st.deg_ab, 2)
    if dab % 2 == 1:
        dab += 1
    if not st.has_smooth:
        y_segs, tail_info = get_y_segments_for_state(st)
    else:
        y_segs, tail_info = get_y_segments_hi(st, use_hi_taylor=use_hi_taylor_lowb)
    ok_tail, _ = verify_tail_affine_jge1(tail_info[0], tail_info[1], tail_info[2], st.K)
    if not ok_tail:
        return {"passed": False, "reason": "tail_failed"}
    polys = slice_domain_by_lines([h[0] for h in st.hinges], BASE_TRIANGLE)
    tris = [t for p in polys for t in triangulate_polygon(p)]
    tot_nodes = 0
    tot_leaves = 0
    bern0 = 0
    passed = True
    for tr in tris:
        folded, crossing = _classify_hinges_on_poly(st.hinges, tr)
        assert not crossing, "Full slice left a crossing hinge!"
        F_eff = add_poly2d(st.F_ab, folded)
        if st.rhcs:
            F_rhc, _ = _build_rhc_tangents_on_poly(st.rhcs, tr, s_bits=20)
            F_eff = add_poly2d(F_eff, F_rhc)
        for ya, yb, As, Bs, Cs in y_segs:
            dy = max(max(As.keys(), default=0), max(Bs.keys(), default=0), max(Cs.keys(), default=0))
            ok, nd, _ = prove_3d_tri_seg_pos_homog(
                F_eff, As, Bs, Cs, tr, ya, yb, deg_ab=dab, deg_y=dy,
                max_nodes=max_bern_nodes_per_tri, max_depth=16,
            )
            tot_nodes += nd
            tot_leaves += (nd + 1) // 2
            if ok and nd == 1:
                bern0 += 1
            if not ok:
                passed = False
    return {
        "passed": passed,
        "n_polys": len(polys),
        "n_tris": len(tris),
        "n_y_segs": len(y_segs),
        "init_cells": len(tris) * len(y_segs),
        "bern0_cells": bern0,
        "total_leaves": tot_leaves,
        "total_nodes": tot_nodes,
        "wall_ms": (time.perf_counter() - t0) * 1000.0,
    }
