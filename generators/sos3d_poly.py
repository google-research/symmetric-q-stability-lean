# Copyright 2026 Google LLC
# Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
"""Exact-rational affine (a, b, y) polynomial representation & barycentric Bernstein engine.

Key structural discovery verified across q9_cover.json.gz:
For every certified leaf and every source state c in {-1, 0, +1}, at fixed r = r0,
the pointwise positivity expression in affine (a, b) coordinates has the EXACT
separable affine-coupled form:
    P(a, b, y) = F(a, b) + a * A(y) + b * B(y) + C(y)
where:
  - F(a, b) = F_poly(a, b) [total deg <= 8]
              + sum_i w_i * max(0, L_i(a, b))        [Lorenz hinges, affine in (a,b)]
              - sum_j w_j * sqrt(R_j(a, b))          [RHC radicals, affine in (a,b)]
  - A(y) = polynomial of deg <= 5 in y  (+ optional erf_lin(y))
  - B(y) = polynomial of deg <= 4 in y
  - C(y) = polynomial of deg <= 12 in y (+ optional ep3(y) + optional exp_y(y) + erf_lin_c(y))

Notice there are ZERO cross terms of degree >= 2 in (a, b) with y!
"""
from __future__ import annotations

import math
import sys
from dataclasses import dataclass
from fractions import Fraction as Q
from math import comb, isqrt, lcm
from pathlib import Path
from typing import Sequence

BUNDLE = Path(__file__).resolve().parent.parent / "refs" / "q9_audit_bundle"
for _p in (str(BUNDLE), str(BUNDLE / "base_modules")):
    if _p not in sys.path:
        sys.path.insert(0, _p)

import exact_coupled as C
import exact_q9 as EQ9
from flint import arb, ctx
import certify_phi_subsolution as M

from sos3d_geom import Point, Line, Triangle, eval_line, bisect_triangle_longest_edge

Poly2D = dict[tuple[int, int], Q]   # (ia, ib) -> Q
Poly1D = dict[int, Q]               # iy -> Q
Poly3D = dict[tuple[int, int, int], Q]  # (ia, ib, iy) -> Q


def _div_by_1_minus_b_pow(poly_by: dict[tuple[int, int], Q], power: int) -> dict[tuple[int, int], Q]:
    """Exact polynomial division of sum c_{jb, jy} b^jb y^jy by (1 - b)^power.
    Raises ValueError if remainder is nonzero."""
    if power == 0 or not poly_by:
        return dict(poly_by)
    # Group by jy and divide univariate polynomial in b by (1 - b)^power
    by_y: dict[int, dict[int, Q]] = {}
    for (jb, jy), val in poly_by.items():
        if val:
            by_y.setdefault(jy, {})[jb] = val
    out: dict[tuple[int, int], Q] = {}
    for jy, pb in by_y.items():
        deg = max(pb.keys())
        coeffs = [pb.get(j, Q(0)) for j in range(deg + 1)]
        for _ in range(power):
            if len(coeffs) < 2:
                raise ValueError(f"Degree too small to divide by (1-b): jy={jy}, coeffs={coeffs}")
            # Divide coeffs(b) by (1 - b): coeffs(b) = (1 - b) * q(b) + rem
            # Synthetic division from lowest degree: q[0] = c[0], q[k] = c[k] + q[k-1], rem = c[d] + q[d-1]
            d = len(coeffs) - 1
            q = [Q(0)] * d
            q[0] = coeffs[0]
            for k in range(1, d):
                q[k] = coeffs[k] + q[k - 1]
            rem = coeffs[d] + q[d - 1]
            if rem != 0:
                raise ValueError(f"Nonzero remainder {rem} dividing by (1 - b) at jy={jy}")
            coeffs = q
        for jb, val in enumerate(coeffs):
            if val:
                out[(jb, jy)] = val
    return out


def tb_to_affine_3d(pp: C.P, r0: Q) -> Poly3D:
    """Convert exact_coupled.P(t, b, y, r) at r = r0 to exact affine Poly3D in (a, b, y),
    where a = (2*t - 1)*(1 - b). Verifies exact divisibility by (1 - b)^ia."""
    # Step 1: evaluate r = r0 -> (it, ib, iy)
    p_tby: dict[tuple[int, int, int], Q] = {}
    for (it, ib, iy, ir), val in pp.p.items():
        if val:
            v = val * (r0 ** ir) if ir else val
            if v:
                key = (it, ib, iy)
                p_tby[key] = p_tby.get(key, Q(0)) + v

    # Step 2: substitute t = (s + 1)/2 where s = 2t - 1
    by_s: dict[int, dict[tuple[int, int], Q]] = {}
    for (it, ib, iy), val in p_tby.items():
        if not val:
            continue
        inv2 = Q(1, 1 << it)
        for ia in range(it + 1):
            c = val * comb(it, ia) * inv2
            if c:
                d_s = by_s.setdefault(ia, {})
                k2 = (ib, iy)
                d_s[k2] = d_s.get(k2, Q(0)) + c

    # Step 3: divide coefficient of s^ia by (1 - b)^ia exactly
    out: Poly3D = {}
    for ia, poly_by in by_s.items():
        # Filter zeros
        poly_by = {k: v for k, v in poly_by.items() if v}
        if not poly_by:
            continue
        quot = _div_by_1_minus_b_pow(poly_by, ia)
        for (ib, iy), val in quot.items():
            if val:
                out[(ia, ib, iy)] = val
    return out


def tb_to_affine_linear(X_poly: C.P, r0: Q) -> Line:
    """Convert a bilinear output-only polynomial X(t, b, 0, r) to exact affine (c0, ca, cb)."""
    aff = tb_to_affine_3d(X_poly, r0)
    c0 = ca = cb = Q(0)
    for (ia, ib, iy), val in aff.items():
        if iy != 0 or ia + ib > 1:
            raise ValueError(f"Expected affine (a,b) linear form, got term ({ia},{ib},{iy}): {val}")
        if ia == 0 and ib == 0:
            c0 = val
        elif ia == 1 and ib == 0:
            ca = val
        elif ia == 0 and ib == 1:
            cb = val
    return (c0, ca, cb)


def split_separable(aff: Poly3D) -> tuple[Poly2D, Poly1D, Poly1D, Poly1D]:
    """Split affine Poly3D into (F_ab, A_y, B_y, C_y) such that
       aff(a, b, y) = F_ab(a, b) + a * A_y(y) + b * B_y(y) + C_y(y)
    with A_y(0) = B_y(0) = C_y(0) = 0.
    Raises ValueError if ANY nonlinear (a,b)*y cross term exists."""
    F_ab: Poly2D = {}
    A_y: Poly1D = {}
    B_y: Poly1D = {}
    C_y: Poly1D = {}
    for (ia, ib, iy), val in aff.items():
        if not val:
            continue
        if iy == 0:
            F_ab[(ia, ib)] = F_ab.get((ia, ib), Q(0)) + val
        else:
            if ia + ib > 1:
                raise ValueError(f"Nonlinear (a,b)*y cross term found: a^{ia} b^{ib} y^{iy} * {val}")
            if ia == 1:
                A_y[iy] = A_y.get(iy, Q(0)) + val
            elif ib == 1:
                B_y[iy] = B_y.get(iy, Q(0)) + val
            else:
                C_y[iy] = C_y.get(iy, Q(0)) + val
    return F_ab, A_y, B_y, C_y


@dataclass
class LeafAffineState:
    c: int
    r0: Q
    K: Q
    R: tuple[Q, Q]
    B: tuple[Q, Q]
    V: tuple[Q, Q]
    F_ab: Poly2D
    A_y: Poly1D
    B_y: Poly1D
    C_y: Poly1D
    hinges: list[tuple[Line, Q]]       # ((c0, ca, cb), w) for +w * max(0, L(a,b))
    rhcs: list[tuple[Line, Q]]         # ((c0, ca, cb), w) for -w * sqrt(R(a,b))
    ep3: tuple[tuple[Q, Q], ...]       # (t_q, w) for +w * max(0, y - t_q)^3
    exp_y: tuple[tuple[Q, Q, Q], ...]  # (g_q, w_pos, w_neg)
    erf_lin: tuple[tuple[Q, Q, Q], ...]  # (b_q, w_pos, w_neg)

    @property
    def deg_ab(self) -> int:
        return max((ia + ib for (ia, ib), v in self.F_ab.items() if v), default=0)

    @property
    def deg_y_poly(self) -> int:
        d = max(
            max((k for k, v in self.A_y.items() if v), default=0),
            max((k for k, v in self.B_y.items() if v), default=0),
            max((k for k, v in self.C_y.items() if v), default=0),
        )
        if self.ep3:
            d = max(d, 3)
        if self.exp_y or self.erf_lin:
            d = max(d, 3)
        return d

    @property
    def has_smooth(self) -> bool:
        return bool(self.exp_y or self.erf_lin)

    def eval_F_exact(self, a: Q, b: Q) -> float:
        """Float evaluation of F(a, b) including hinges and RHC (for heuristics only!)."""
        af, bf = float(a), float(b)
        val = sum(float(v) * (af ** ia) * (bf ** ib) for (ia, ib), v in self.F_ab.items())
        for (c0, ca, cb), w in self.hinges:
            lv = float(c0) + float(ca) * af + float(cb) * bf
            if lv > 0.0:
                val += float(w) * lv
        for (c0, ca, cb), w in self.rhcs:
            rv = float(c0) + float(ca) * af + float(cb) * bf
            if rv > 0.0:
                val -= float(w) * math.sqrt(rv)
        return val


def extract_leaf_affine(cert: dict, c: int) -> LeafAffineState:
    """Build exact affine (a, b, y) state from a certified leaf dict for source state c in {-1, 0, +1}."""
    pp, bd, hel_weights, rhc_specs, hinge_specs, ep3, exp_y, erf_lin = EQ9.combined_q9(cert, c)
    if any(w != 0 for w in hel_weights):
        raise ValueError(f"Unexpected nonzero Hellinger weight: {hel_weights}")
    r0 = Q(cert["r0"])
    K = Q(cert.get("Y", 6))
    R = (Q(cert["R"][0]), Q(cert["R"][1]))
    B = (Q(cert["B"][0]), Q(cert["B"][1]))
    V = (Q(cert["V"][0]), Q(cert["V"][1]))

    aff = tb_to_affine_3d(pp, r0)
    F_ab, A_y, B_y, C_y = split_separable(aff)

    hinges: list[tuple[Line, Q]] = []
    for X_poly, tau, w in hinge_specs:
        if w:
            c0, ca, cb = tb_to_affine_linear(X_poly, r0)
            hinges.append(((c0 - tau, ca, cb), w))

    rhcs: list[tuple[Line, Q]] = []
    for X_poly, w in rhc_specs:
        if w:
            ln = tb_to_affine_linear(X_poly, r0)
            rhcs.append((ln, w))

    return LeafAffineState(
        c=c, r0=r0, K=K, R=R, B=B, V=V,
        F_ab=F_ab, A_y=A_y, B_y=B_y, C_y=C_y,
        hinges=hinges, rhcs=rhcs, ep3=ep3, exp_y=exp_y, erf_lin=erf_lin,
    )


def add_poly1d(p: Poly1D, q: Poly1D, scale: Q = Q(1)) -> Poly1D:
    out = dict(p)
    for k, v in q.items():
        nv = out.get(k, Q(0)) + scale * v
        if nv:
            out[k] = nv
        elif k in out:
            del out[k]
    return out


def add_poly2d(p: Poly2D, q: Poly2D, scale: Q = Q(1)) -> Poly2D:
    out = dict(p)
    for k, v in q.items():
        nv = out.get(k, Q(0)) + scale * v
        if nv:
            out[k] = nv
        elif k in out:
            del out[k]
    return out


def add_linear_to_poly2d(p: Poly2D, line: Line, scale: Q = Q(1)) -> Poly2D:
    out = dict(p)
    c0, ca, cb = line
    for key, val in (((0, 0), c0), ((1, 0), ca), ((0, 1), cb)):
        if val:
            nv = out.get(key, Q(0)) + scale * val
            if nv:
                out[key] = nv
            elif key in out:
                del out[key]
    return out


def expand_shifted_poly1d(coeffs: Sequence[Q], ym: Q) -> Poly1D:
    """Expand sum_{k} coeffs[k] * (y - ym)^k into standard monomial Poly1D."""
    out: Poly1D = {}
    for k, ck in enumerate(coeffs):
        if not ck:
            continue
        for j in range(k + 1):
            term = ck * comb(k, j) * ((-ym) ** (k - j))
            if term:
                out[j] = out.get(j, Q(0)) + term
    return {k: v for k, v in out.items() if v}


def get_y_segments_for_state(st: LeafAffineState, dq_tol: Q = Q(1, 1000)) -> tuple[
    list[tuple[Q, Q, Poly1D, Poly1D, Poly1D]],
    tuple[Poly1D, Poly1D, Poly1D, Q, Q],
]:
    """Return exact y-segments and tail data for a LeafAffineState.
    Each segment is (ya, yb, A_seg, B_seg, C_seg) where on [ya, yb]:
      P(a, b, y) >= F(a, b) + a * A_seg(y) + b * B_seg(y) + C_seg(y)
    Tail data is (A_tail, B_tail, C_tail, sum_erf_net, tail_err_q), where for y >= K:
      - if not has_smooth: tail_j(a, b) = (1/j!) d^j/dy^j [a A_tail + b B_tail + C_tail](K) for j >= 1
      - if has_smooth: also j=0 floor includes + sum_erf_net * (a - c) - tail_err_q.
    """
    base_knots = sorted(set([Q(0), st.K] + [t_q for t_q, _ in st.ep3]))

    def _add_ep3_to_C(C_base: Poly1D, ya: Q) -> Poly1D:
        out = dict(C_base)
        for t_q, wt in st.ep3:
            if t_q <= ya:
                # wt * (y - t_q)^3
                cub = expand_shifted_poly1d([Q(0), Q(0), Q(0), wt], t_q)
                out = add_poly1d(out, cub)
        return out

    C_tail = _add_ep3_to_C(st.C_y, st.K)
    if not st.has_smooth:
        segs = []
        for idx in range(len(base_knots) - 1):
            ya, yb = base_knots[idx], base_knots[idx + 1]
            segs.append((ya, yb, dict(st.A_y), dict(st.B_y), _add_ep3_to_C(st.C_y, ya)))
        return segs, (dict(st.A_y), dict(st.B_y), C_tail, Q(0), Q(0))

    # Smooth exp_y / erf_lin adaptive Taylor-3 segments
    exp_terms = tuple((g_q, wp_q - wn_q) for g_q, wp_q, wn_q in st.exp_y if wp_q != wn_q)
    erf_terms = tuple((b_q, wp_q - wn_q) for b_q, wp_q, wn_q in st.erf_lin if wp_q != wn_q)
    work = list(zip(base_knots[:-1], base_knots[1:]))
    segs = []
    while work:
        ya, yb = work.pop(0)
        ym_q, q1d, qa, dq = EQ9.taylor3_lower_on_seg_arb(
            ya, yb, st.c, exp_terms, erf_terms, st.R[0], st.R[1], st.V[0], st.V[1]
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

    # Tail error for smooth terms (exact match to exact_q9.py lines 1833-1860)
    old_dps = ctx.dps
    ctx.dps = 40
    try:
        K_a = M.q_to_arb(st.K)
        tail_err_a = arb(0)
        for g_q, _, wn_q in st.exp_y:
            if wn_q > 0:
                tail_err_a += M.q_to_arb(wn_q) * (-M.q_to_arb(g_q) * K_a * K_a).exp()
        for b_q, wp_q, wn_q in st.erf_lin:
            w_abs = wp_q + wn_q
            if w_abs > 0:
                ba = M.q_to_arb(b_q)
                err_c = (ba * K_a).erfc()
                if st.c != 0:
                    bra = EQ9.erf_beta_star_arb(b_q, st.R[0], st.R[1], st.V[0], st.V[1])
                    err_c += (bra * K_a).erfc()
                tail_err_a += M.q_to_arb(w_abs) * err_c
        tail_err_q = Q(0) if bool(arb(tail_err_a.upper()) <= 0) else EQ9._arb_upper_to_q_safe(tail_err_a, bits=24)
    finally:
        ctx.dps = old_dps
    sum_erf_net = sum((wnet for _, wnet in erf_terms), Q(0))
    return segs, (dict(st.A_y), dict(st.B_y), C_tail, sum_erf_net, tail_err_q)


def verify_tail_affine_jge1(A_tail: Poly1D, B_tail: Poly1D, C_tail: Poly1D, K: Q) -> tuple[bool, int]:
    """Exact 3-vertex affine check for all tail derivatives j = 1..max_dy at y = K!
    Since P_tail^(j)(a, b, K) / j! = a * A^(j)(K)/j! + b * B^(j)(K)/j! + C^(j)(K)/j!
    is AFFINE in (a, b), nonnegativity on T = conv((-1,0),(1,0),(0,1)) is equivalent
    to nonnegativity at the 3 vertices! Zero BnB nodes needed!"""
    max_dy = max(
        max(A_tail.keys(), default=0),
        max(B_tail.keys(), default=0),
        max(C_tail.keys(), default=0),
    )
    def _tcoeff(p: Poly1D, j: int) -> Q:
        return sum((v * comb(k, j) * (K ** (k - j)) for k, v in p.items() if k >= j), Q(0))

    verts = ((Q(-1), Q(0)), (Q(1), Q(0)), (Q(0), Q(1)))
    for j in range(1, max_dy + 1):
        aj = _tcoeff(A_tail, j)
        bj = _tcoeff(B_tail, j)
        cj = _tcoeff(C_tail, j)
        for av, bv in verts:
            if aj * av + bj * bv + cj < 0:
                return False, j
    return True, max_dy


# ---------------------------------------------------------------------------
# Homogeneous 1D Bernstein on [ya, yb] and 2D Barycentric Bernstein on Triangle
# ---------------------------------------------------------------------------

def poly1d_to_homog_int(p: Poly1D, ya: Q, yb: Q, deg: int | None = None) -> tuple[list[int], int]:
    """Convert 1D polynomial p(y) on [ya, yb] to integer homogeneous coefficients g[0..d]
    such that D * (t + s)^d * p((ya*t + yb*s)/(t + s)) = sum_{l=0}^d g[l] * t^(d-l) * s^l.
    Nonnegativity of all g[l] >= 0 implies p(y) >= 0 on [ya, yb]."""
    if deg is None:
        deg = max(p.keys(), default=0)
    # Expand p(ya*t + yb*s) homogenized with (t + s)^(deg - k)
    # Using binomial expansion: (ya*t + yb*s)^k * (t + s)^(deg-k)
    res_q = [Q(0)] * (deg + 1)
    for k, ck in p.items():
        if not ck:
            continue
        # Multiply (ya*t + yb*s)^k by (t + s)^(deg - k)
        # First compute coeffs of (ya*t + yb*s)^k
        p1 = [comb(k, j) * (ya ** (k - j)) * (yb ** j) for j in range(k + 1)]
        m = deg - k
        p2 = [comb(m, j) for j in range(m + 1)]
        for i1, v1 in enumerate(p1):
            if v1:
                for i2, v2 in enumerate(p2):
                    res_q[i1 + i2] += ck * v1 * v2
    den = lcm(*(v.denominator for v in res_q)) if res_q else 1
    return [int(v * den) for v in res_q], den


def split_homog_1d(g: list[int]) -> tuple[list[int], list[int]]:
    """Exact integer de Casteljau bisection for UNNORMALIZED homogeneous coeffs g[l] = C(d,l) * b[l].
    Left: substitute t <- 2t + s, s <- s (equivalently on Bernstein b[l], divide by C(d,l)...).
    Wait: on homogeneous H(t, s) = sum g[l] t^(d-l) s^l:
      H_L(t, s) = H(2t + s, s)  -> exact polynomial substitution!
      H_R(t, s) = H(t, t + 2s)  -> exact polynomial substitution!
    Notice: H_L(t, s) has degree d; at (t=1, s=0) -> H(2, 0) = 2^d H(1,0); at (t=0, s=1) -> H(1, 1)!"""
    d = len(g) - 1
    if d <= 0:
        return list(g), list(g)
    # Convert via exact binomial identity:
    # H(2t+s, s) = sum_{l=0}^d g[l] (2t+s)^(d-l) s^l = sum_{m=0}^d (sum_{l=0}^m g[l] C(d-l, m-l) 2^(d-m)) t^(d-m) s^m
    # H(t, t+2s) = sum_{l=0}^d g[l] t^(d-l) (t+2s)^l = sum_{m=0}^d (sum_{l=m}^d g[l] C(l, m) 2^m) t^(d-m) s^m
    # Both are O(d^2) with pure integer ops and ZERO division!
    left = [0] * (d + 1)
    right = [0] * (d + 1)
    for m in range(d + 1):
        sl = 0
        for l in range(m + 1):
            sl += g[l] * comb(d - l, m - l)
        left[m] = sl << (d - m)
        sr = 0
        for l in range(m, d + 1):
            sr += g[l] * comb(l, m)
        right[m] = sr << m
    return left, right


def prove_1d_pos_homog(p: Poly1D, ya: Q, yb: Q, deg: int | None = None, max_nodes: int = 256) -> tuple[bool, int, int]:
    """Exact 1D homogeneous Bernstein BnB prover for p(y) >= 0 on [ya, yb].
    Returns (passed, nodes, max_depth)."""
    g0, _ = poly1d_to_homog_int(p, ya, yb, deg)
    stack = [(g0, 0)]
    nodes = 0
    deep = 0
    while stack:
        g, dep = stack.pop()
        nodes += 1
        if min(g) >= 0:
            if dep > deep:
                deep = dep
            continue
        if g[0] < 0 or g[-1] < 0:
            return False, nodes, dep
        if nodes >= max_nodes or dep >= 24:
            return False, nodes, dep
        gl, gr = split_homog_1d(g)
        stack.append((gr, dep + 1))
        stack.append((gl, dep + 1))
    return True, nodes, deep


def tri_monomial_index(deg: int) -> list[tuple[int, int, int]]:
    """Canonical ordering of (i, j, k) with i + j + k == deg."""
    out = []
    for k in range(deg + 1):
        for j in range(deg - k + 1):
            out.append((deg - j - k, j, k))
    return out


def _mul_homog_tri(
    p: dict[tuple[int, int, int], Q],
    lin: tuple[Q, Q, Q],
) -> dict[tuple[int, int, int], Q]:
    """Multiply homogeneous polynomial p(u, v, w) by (c_u*u + c_v*v + c_w*w)."""
    cu, cv, cw = lin
    out: dict[tuple[int, int, int], Q] = {}
    for (i, j, k), val in p.items():
        if cu:
            key = (i + 1, j, k)
            out[key] = out.get(key, Q(0)) + val * cu
        if cv:
            key = (i, j + 1, k)
            out[key] = out.get(key, Q(0)) + val * cv
        if cw:
            key = (i, j, k + 1)
            out[key] = out.get(key, Q(0)) + val * cw
    return {k: v for k, v in out.items() if v}


def poly2d_to_homog_tri_q(F_ab: Poly2D, tri: Triangle, deg: int) -> dict[tuple[int, int, int], Q]:
    """Exact homogeneous barycentric representation of F_ab(a, b) of total degree <= deg on tri:
       F_ab(u*v0 + v*v1 + w*v2) = sum_{i+j+k=deg} h[i,j,k] * u^i * v^j * w^k  (on u+v+w=1).
    Uses incremental multiplication by linear forms a(u,v,w), b(u,v,w), and (u+v+w)."""
    (a0, b0), (a1, b1), (a2, b2) = tri
    la = (a0, a1, a2)
    lb = (b0, b1, b2)
    l1 = (Q(1), Q(1), Q(1))

    # Precompute powers a^p * b^q * (u+v+w)^(deg - p - q) only for active (p, q)
    # Build table pow_a[p] (for p = 0..max_p), pow_ab[p,q], then elevate by l1
    max_p = max((p for p, _ in F_ab), default=0)
    max_q = max((q for _, q in F_ab), default=0)
    pow_a: list[dict[tuple[int, int, int], Q]] = [{(0, 0, 0): Q(1)}]
    for _ in range(max_p):
        pow_a.append(_mul_homog_tri(pow_a[-1], la))
    pow_b: list[dict[tuple[int, int, int], Q]] = [{(0, 0, 0): Q(1)}]
    for _ in range(max_q):
        pow_b.append(_mul_homog_tri(pow_b[-1], lb))

    # Accumulate by total degree m = p + q, then elevate once per degree m!
    by_deg: list[dict[tuple[int, int, int], Q]] = [{} for _ in range(deg + 1)]
    for (p, q), coeff in F_ab.items():
        if not coeff:
            continue
        m = p + q
        if m > deg:
            raise ValueError(f"Poly2D degree {m} exceeds target deg {deg}")
        pa = pow_a[p]
        pb = pow_b[q]
        acc = by_deg[m]
        for (i1, j1, k1), v1 in pa.items():
            cv1 = coeff * v1
            for (i2, j2, k2), v2 in pb.items():
                key = (i1 + i2, j1 + j2, k1 + k2)
                acc[key] = acc.get(key, Q(0)) + cv1 * v2

    # Horner-like elevation: start from m=0, multiply by (u+v+w) and add next degree!
    cur: dict[tuple[int, int, int], Q] = {}
    for m in range(deg + 1):
        if cur:
            cur = _mul_homog_tri(cur, l1)
        for key, val in by_deg[m].items():
            if val:
                cur[key] = cur.get(key, Q(0)) + val
    return {k: v for k, v in cur.items() if v}


def poly2d_to_homog_tri_int(F_ab: Poly2D, tri: Triangle, deg: int) -> tuple[list[int], int]:
    """Return integer homogeneous array h[idx] (ordered by tri_monomial_index(deg)) and denominator D."""
    hq = poly2d_to_homog_tri_q(F_ab, tri, deg)
    idxs = tri_monomial_index(deg)
    vals = [hq.get(k, Q(0)) for k in idxs]
    den = lcm(*(v.denominator for v in vals)) if vals else 1
    return [int(v * den) for v in vals], den


def split_homog_tri_edge(h: list[int], deg: int, edge: int) -> tuple[list[int], list[int]]:
    """Exact integer homogeneous edge bisection of H(u, v, w) of degree deg.
    edge == 0: bisect (v0, v1) [u, v] -> L: (2u+v, v, 2w), R: (u, u+2v, 2w)
    edge == 1: bisect (v1, v2) [v, w] -> L: (2u, 2v+w, w), R: (2u, v, v+2w)
    edge == 2: bisect (v2, v0) [w, u] -> L: (u, 2v, u+2w), R: (2u+w, 2v, w)
    """
    idxs = tri_monomial_index(deg)
    pos = {t: idx for idx, t in enumerate(idxs)}
    n = len(idxs)
    left = [0] * n
    right = [0] * n
    if edge == 0:
        # Hold k fixed; (i, j) with i+j = d-k undergoes 1D split!
        for k in range(deg + 1):
            m = deg - k
            row = [h[pos[(m - j, j, k)]] for j in range(m + 1)]
            rl, rr = split_homog_1d(row)
            sh = k  # factor 2^k from (2w)^k
            for j in range(m + 1):
                p = pos[(m - j, j, k)]
                left[p] = rl[j] << sh
                right[p] = rr[j] << sh
    elif edge == 1:
        # Hold i fixed; (j, k) with j+k = d-i undergoes 1D split!
        for i in range(deg + 1):
            m = deg - i
            row = [h[pos[(i, m - k, k)]] for k in range(m + 1)]
            rl, rr = split_homog_1d(row)
            sh = i  # factor 2^i from (2u)^i
            for k in range(m + 1):
                p = pos[(i, m - k, k)]
                left[p] = rl[k] << sh
                right[p] = rr[k] << sh
    else:
        # edge == 2: hold j fixed; (k, i) with k+i = d-j undergoes 1D split!
        for j in range(deg + 1):
            m = deg - j
            row = [h[pos[(i, j, m - i)]] for i in range(m + 1)]
            rl, rr = split_homog_1d(row)
            sh = j  # factor 2^j from (2v)^j
            for i in range(m + 1):
                p = pos[(i, j, m - i)]
                left[p] = rl[i] << sh
                right[p] = rr[i] << sh
    return left, right


def prove_2d_tri_pos_homog(
    F_ab: Poly2D,
    tri: Triangle,
    deg: int = 8,
    max_nodes: int = 1024,
    max_depth: int = 14,
) -> tuple[bool, int, int, list[Triangle]]:
    """Exact 2D homogeneous barycentric Bernstein BnB on triangle tri.
    Returns (passed, nodes, max_depth, certified_leaf_triangles)."""
    h0, _ = poly2d_to_homog_tri_int(F_ab, tri, deg)
    idxs = tri_monomial_index(deg)
    pos = {t: idx for idx, t in enumerate(idxs)}
    c_u = pos[(deg, 0, 0)]
    c_v = pos[(0, deg, 0)]
    c_w = pos[(0, 0, deg)]

    stack = [(h0, tri, 0)]
    nodes = 0
    deep = 0
    leaves: list[Triangle] = []
    while stack:
        h, cur_tri, dep = stack.pop()
        nodes += 1
        if min(h) >= 0:
            if dep > deep:
                deep = dep
            leaves.append(cur_tri)
            continue
        if h[c_u] < 0 or h[c_v] < 0 or h[c_w] < 0:
            return False, nodes, dep, leaves
        if nodes >= max_nodes or dep >= max_depth:
            return False, nodes, dep, leaves
        # Choose longest edge of cur_tri
        v0, v1, v2 = cur_tri
        d01 = (v0[0] - v1[0]) ** 2 + (v0[1] - v1[1]) ** 2
        d12 = (v1[0] - v2[0]) ** 2 + (v1[1] - v2[1]) ** 2
        d20 = (v2[0] - v0[0]) ** 2 + (v2[1] - v0[1]) ** 2
        if d01 >= d12 and d01 >= d20:
            edge = 0
            m = ((v0[0] + v1[0]) / 2, (v0[1] + v1[1]) / 2)
            tL, tR = (v0, m, v2), (m, v1, v2)
        elif d12 >= d01 and d12 >= d20:
            edge = 1
            m = ((v1[0] + v2[0]) / 2, (v1[1] + v2[1]) / 2)
            tL, tR = (v0, v1, m), (v0, m, v2)
        else:
            edge = 2
            m = ((v2[0] + v0[0]) / 2, (v2[1] + v0[1]) / 2)
            tL, tR = (v0, v1, m), (m, v1, v2)
            # Check edge 2 mapping: L has (u, 2v, u+2w) -> at (u=1,v=0,w=0) -> (1,0,1) = mid(v0,v2)!
            # Wait: let's match exact substitution of edge 2:
            # In split_homog_tri_edge(edge=2): row[i] = h[(i, j, m-i)]
            #   rl evaluates at (t=2t'+s', s=s') where t corresponds to i=0 (w) and s to i=m (u)!
            #   Wait: in row[i] = h[(i, j, m-i)], power of u is i, power of w is m-i!
            #   So row[l] has s=u (l=i), t=w (m-l = m-i)!
            #   Left substitutes t <- 2t+s, s <- s  ==> w <- 2w+u, u <- u, v <- 2v
            #     at (u=1,v=0,w=0): (u=1, v=0, w=1) => mid(v0, v2)!
            #     at (u=0,v=1,w=0): v1!
            #     at (u=0,v=0,w=1): v2!
            #   So tL = (m, v1, v2) and tR = (v0, v1, m)!
            tL, tR = (m, v1, v2), (v0, v1, m)
        hL, hR = split_homog_tri_edge(h, deg, edge)
        stack.append((hR, tR, dep + 1))
        stack.append((hL, tL, dep + 1))
    return True, nodes, deep, leaves


# ---------------------------------------------------------------------------
# Exact 3D Homogeneous Barycentric-Triangle x y-Bernstein Engine
# ---------------------------------------------------------------------------

def build_3d_homog_tri_seg(
    F_ab: Poly2D,
    A_y: Poly1D,
    B_y: Poly1D,
    C_y: Poly1D,
    tri: Triangle,
    ya: Q,
    yb: Q,
    deg_ab: int,
    deg_y: int,
) -> tuple[list[int], int]:
    """Build exact integer 3D homogeneous array H[p * (deg_y + 1) + l] for
       P(u*v0 + v*v1 + w*v2, (ya*t + yb*s)/(t+s)) on tri x [ya, yb].
    Uses exact separable formula:
       P = F(u,v,w) * (t+s)^dy + (u*g0(t,s) + v*g1(t,s) + w*g2(t,s)) * (u+v+w)^(dab-1)
    where gm(y) = am*A(y) + bm*B(y) + C(y).
    """
    deg_ab = max(deg_ab, 1)
    hf_q = poly2d_to_homog_tri_q(F_ab, tri, deg_ab)
    idxs = tri_monomial_index(deg_ab)
    n_ab = len(idxs)
    ny = deg_y + 1

    # Vertex 1D homogeneous polynomials g0, g1, g2
    g_verts_int: list[list[int]] = []
    g_verts_den: list[int] = []
    for av, bv in tri:
        gv = add_poly1d(add_poly1d(C_y, A_y, av), B_y, bv)
        gi, gd = poly1d_to_homog_int(gv, ya, yb, deg_y)
        g_verts_int.append(gi)
        g_verts_den.append(gd)

    hf_vals = [hf_q.get(k, Q(0)) for k in idxs]
    d_f = lcm(*(v.denominator for v in hf_vals)) if hf_vals else 1
    D = lcm(d_f, *g_verts_den)

    hf_int = [int(v * d_f) * (D // d_f) for v in hf_vals]
    g0 = [v * (D // g_verts_den[0]) for v in g_verts_int[0]]
    g1 = [v * (D // g_verts_den[1]) for v in g_verts_int[1]]
    g2 = [v * (D // g_verts_den[2]) for v in g_verts_int[2]]

    binom_y = [comb(deg_y, l) for l in range(ny)]

    def trinom(n: int, a: int, b: int, c: int) -> int:
        if a < 0 or b < 0 or c < 0:
            return 0
        return comb(n, a) * comb(n - a, b)

    out = [0] * (n_ab * ny)
    dm1 = deg_ab - 1
    for p, (i, j, k) in enumerate(idxs):
        base = p * ny
        fv = hf_int[p]
        c0 = trinom(dm1, i - 1, j, k)
        c1 = trinom(dm1, i, j - 1, k)
        c2 = trinom(dm1, i, j, k - 1)
        for l in range(ny):
            out[base + l] = fv * binom_y[l] + c0 * g0[l] + c1 * g1[l] + c2 * g2[l]
    return out, D


def split_3d_homog_y(H: list[int], n_ab: int, ny: int) -> tuple[list[int], list[int]]:
    L = [0] * len(H)
    R = [0] * len(H)
    for p in range(n_ab):
        base = p * ny
        gl, gr = split_homog_1d(H[base:base + ny])
        L[base:base + ny] = gl
        R[base:base + ny] = gr
    return L, R


def split_3d_homog_edge(H: list[int], deg_ab: int, ny: int, edge: int) -> tuple[list[int], list[int]]:
    idxs = tri_monomial_index(deg_ab)
    n_ab = len(idxs)
    L = [0] * len(H)
    R = [0] * len(H)
    # Split each y-slice independently along edge
    for l in range(ny):
        sl = [H[p * ny + l] for p in range(n_ab)]
        slL, slR = split_homog_tri_edge(sl, deg_ab, edge)
        for p in range(n_ab):
            L[p * ny + l] = slL[p]
            R[p * ny + l] = slR[p]
    return L, R


def prove_3d_tri_seg_pos_homog(
    F_ab: Poly2D,
    A_y: Poly1D,
    B_y: Poly1D,
    C_y: Poly1D,
    tri: Triangle,
    ya: Q,
    yb: Q,
    deg_ab: int = 8,
    deg_y: int = 12,
    max_nodes: int = 2000,
    max_depth: int = 18,
) -> tuple[bool, int, int]:
    """Exact 3D homogeneous barycentric-triangle x y-Bernstein BnB on tri x [ya, yb].
    Returns (passed, nodes, max_depth)."""
    deg_ab = max(deg_ab, 1)
    H0, _ = build_3d_homog_tri_seg(F_ab, A_y, B_y, C_y, tri, ya, yb, deg_ab, deg_y)
    idxs = tri_monomial_index(deg_ab)
    pos = {t: idx for idx, t in enumerate(idxs)}
    n_ab = len(idxs)
    ny = deg_y + 1
    corners_ab = (pos[(deg_ab, 0, 0)], pos[(0, deg_ab, 0)], pos[(0, 0, deg_ab)])
    corners_y = (0,) if deg_y == 0 else (0, deg_y)

    stack = [(H0, tri, ya, yb, 0)]
    nodes = 0
    deep = 0
    while stack:
        H, cur_tri, cy_a, cy_b, dep = stack.pop()
        nodes += 1
        if min(H) >= 0:
            if dep > deep:
                deep = dep
            continue
        # Corner falsification
        for cab in corners_ab:
            base = cab * ny
            for cy in corners_y:
                if H[base + cy] < 0:
                    return False, nodes, dep
        if nodes >= max_nodes or dep >= max_depth:
            return False, nodes, dep
        # Decide whether to split y or triangle edge:
        # Check if min occurs strictly in y (y-variation dominates) or in (a,b)
        v0, v1, v2 = cur_tri
        d01 = (v0[0] - v1[0]) ** 2 + (v0[1] - v1[1]) ** 2
        d12 = (v1[0] - v2[0]) ** 2 + (v1[1] - v2[1]) ** 2
        d20 = (v2[0] - v0[0]) ** 2 + (v2[1] - v0[1]) ** 2
        max_tri_d2 = max(d01, d12, d20)
        dy_w = cy_b - cy_a
        # Heuristic: compare scaled y width vs triangle diameter; alternate if both nontrivial
        split_y = (deg_y > 0) and (
            (dy_w * dy_w > max_tri_d2 * Q(4)) or (dep % 3 == 0 and dy_w > Q(1, 4))
        )
        if split_y:
            HL, HR = split_3d_homog_y(H, n_ab, ny)
            ym = (cy_a + cy_b) / 2
            stack.append((HR, cur_tri, ym, cy_b, dep + 1))
            stack.append((HL, cur_tri, cy_a, ym, dep + 1))
        else:
            if d01 >= d12 and d01 >= d20:
                edge = 0
                m = ((v0[0] + v1[0]) / 2, (v0[1] + v1[1]) / 2)
                tL, tR = (v0, m, v2), (m, v1, v2)
            elif d12 >= d01 and d12 >= d20:
                edge = 1
                m = ((v1[0] + v2[0]) / 2, (v1[1] + v2[1]) / 2)
                tL, tR = (v0, v1, m), (v0, m, v2)
            else:
                edge = 2
                m = ((v2[0] + v0[0]) / 2, (v2[1] + v0[1]) / 2)
                tL, tR = (m, v1, v2), (v0, v1, m)
            HL, HR = split_3d_homog_edge(H, deg_ab, ny, edge)
            stack.append((HR, tR, cy_a, cy_b, dep + 1))
            stack.append((HL, tL, cy_a, cy_b, dep + 1))
    return True, nodes, deep
