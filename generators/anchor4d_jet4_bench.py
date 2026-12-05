# Copyright 2026 Google LLC
# Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
"""Task 3: Path 2A Rigorous Zero-Float flint.arb Jet4 (Taylor-4 + O(w^5)) Benchmark on r0723.

Measures exact 4D box count reduction on real slabs of the hardest anchor r0723 (8.68M baseline boxes):
  - Baseline: exact certify_phi_ell_global.py Taylor-2 (4x4 Cholesky + factored_cone + lip)
  - Path 2A (Jet4): exact 2D Jet2/Jet3 propagation of (F_aa, F_ab, F_bb) -> exact 4D degree-4
    Taylor polynomial P_4(t) on [-1, 1]^4 + exact order-5 interval remainder E_5 = O(w^5),
    certified via exact shifted-minimum 4x4 Cholesky (+ pure-polynomial sub-splitting, ZERO extra F evals).
"""

from __future__ import annotations

import json
import math
import multiprocessing as mp
import sys
import time
from fractions import Fraction as Q
from pathlib import Path

from flint import arb, ctx

ROOT = Path(__file__).resolve().parent.parent
BUNDLE = ROOT / "refs/q9_audit_bundle"
if str(BUNDLE) not in sys.path:
    sys.path.insert(0, str(BUNDLE))

import certify_phi_ell_global as CPE
import certify_phi_subsolution as M

HALF = arb(1) / 2


# ---------------------------------------------------------------------------
# 1. Exact zero-float 2D truncated Taylor arithmetic over flint.arb (order <= 3)
#    Coefficients stored as monomial coeffs: f(u, v) = sum_{i+j <= deg} c[idx] * u^i * v^j
#    deg=2: (0,0), (1,0), (0,1), (2,0), (1,1), (0,2)   [6 comps]
#    deg=3: + (3,0), (2,1), (1,2), (0,3)               [10 comps]
# ---------------------------------------------------------------------------

class Jet2D:
    __slots__ = ("d", "c")

    def __init__(self, deg: int, coeffs: list[arb]):
        self.d = deg
        self.c = coeffs

    @staticmethod
    def const(deg: int, val: arb) -> "Jet2D":
        n = 6 if deg == 2 else 10
        arr = [arb(0)] * n
        arr[0] = val
        return Jet2D(deg, arr)

    def __add__(self, o):
        if isinstance(o, Jet2D):
            return Jet2D(self.d, [a + b for a, b in zip(self.c, o.c)])
        res = list(self.c)
        res[0] = res[0] + o
        return Jet2D(self.d, res)

    def __radd__(self, o):
        return self.__add__(o)

    def __sub__(self, o):
        if isinstance(o, Jet2D):
            return Jet2D(self.d, [a - b for a, b in zip(self.c, o.c)])
        res = list(self.c)
        res[0] = res[0] - o
        return Jet2D(self.d, res)

    def __rsub__(self, o):
        res = [-a for a in self.c]
        res[0] = o + res[0]
        return Jet2D(self.d, res)

    def __neg__(self):
        return Jet2D(self.d, [-a for a in self.c])

    def __mul__(self, o):
        if not isinstance(o, Jet2D):
            return Jet2D(self.d, [a * o for a in self.c])
        a, b = self.c, o.c
        c0 = a[0] * b[0]
        c1 = a[0] * b[1] + a[1] * b[0]
        c2 = a[0] * b[2] + a[2] * b[0]
        c3 = a[0] * b[3] + a[1] * b[1] + a[3] * b[0]
        c4 = a[0] * b[4] + a[1] * b[2] + a[2] * b[1] + a[4] * b[0]
        c5 = a[0] * b[5] + a[2] * b[2] + a[5] * b[0]
        if self.d == 2:
            return Jet2D(2, [c0, c1, c2, c3, c4, c5])
        c6 = a[0] * b[6] + a[1] * b[3] + a[3] * b[1] + a[6] * b[0]
        c7 = a[0] * b[7] + a[1] * b[4] + a[2] * b[3] + a[3] * b[2] + a[4] * b[1] + a[7] * b[0]
        c8 = a[0] * b[8] + a[1] * b[5] + a[2] * b[4] + a[4] * b[2] + a[5] * b[1] + a[8] * b[0]
        c9 = a[0] * b[9] + a[2] * b[5] + a[5] * b[2] + a[9] * b[0]
        return Jet2D(3, [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9])

    def __rmul__(self, o):
        return self.__mul__(o)

    def _compose_univar(self, f0: arb, f1: arb, f2: arb, f3: arb) -> "Jet2D":
        """Compose univariate Taylor series f(a0 + w) = f0 + f1*w + f2*w^2 + f3*w^3 (w has 0 const term)."""
        a = self.c
        w1, w2, w3, w4, w5 = a[1], a[2], a[3], a[4], a[5]
        # w^2 up to deg 3
        w2_3 = w1 * w1
        w2_4 = 2 * w1 * w2
        w2_5 = w2 * w2
        c0 = f0
        c1 = f1 * w1
        c2 = f1 * w2
        c3 = f1 * w3 + f2 * w2_3
        c4 = f1 * w4 + f2 * w2_4
        c5 = f1 * w5 + f2 * w2_5
        if self.d == 2:
            return Jet2D(2, [c0, c1, c2, c3, c4, c5])
        w6, w7, w8, w9 = a[6], a[7], a[8], a[9]
        # w^2 deg-3 terms
        w2_6 = 2 * w1 * w3
        w2_7 = 2 * (w1 * w4 + w2 * w3)
        w2_8 = 2 * (w1 * w5 + w2 * w4)
        w2_9 = 2 * w2 * w5
        # w^3 deg-3 terms
        w3_6 = w2_3 * w1
        w3_7 = 3 * w2_3 * w2
        w3_8 = 3 * w1 * w2_5
        w3_9 = w2_5 * w2
        c6 = f1 * w6 + f2 * w2_6 + f3 * w3_6
        c7 = f1 * w7 + f2 * w2_7 + f3 * w3_7
        c8 = f1 * w8 + f2 * w2_8 + f3 * w3_8
        c9 = f1 * w9 + f2 * w2_9 + f3 * w3_9
        return Jet2D(3, [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9])

    def inv(self) -> "Jet2D":
        a0 = self.c[0]
        i1 = arb(1) / a0
        i2 = i1 * i1
        i3 = i2 * i1
        i4 = i2 * i2
        return self._compose_univar(i1, -i2, i3, -i4)

    def __truediv__(self, o):
        if isinstance(o, Jet2D):
            return self * o.inv()
        inv_o = arb(1) / o
        return Jet2D(self.d, [a * inv_o for a in self.c])

    def __rtruediv__(self, o):
        return self.inv() * o

    def sqrt(self) -> "Jet2D":
        s = self.c[0].sqrt()
        inv_a = arb(1) / self.c[0]
        f0 = s
        f1 = HALF * s * inv_a
        f2 = -(arb(1) / 8) * s * inv_a * inv_a
        f3 = (arb(1) / 16) * s * inv_a * inv_a * inv_a
        return self._compose_univar(f0, f1, f2, f3)

    def exp(self) -> "Jet2D":
        e = self.c[0].exp()
        return self._compose_univar(e, e, e * HALF, e / 6)


def make_ppf_jet(x0: arb, deg: int, is_b: bool) -> Jet2D:
    """Exact truncated Taylor series of Phi^{-1}(p0 + dp) in dp up to order deg (2 or 3).
    Uses exact ODE: x' = 1/phi(x), x'' = x*(x')^2, x''' = (1+2x^2)*(x')^3!"""
    x1 = arb(1) / M.arb_phi(x0)
    x1_2 = x1 * x1
    x2 = (x0 * x1_2) * HALF
    n = 6 if deg == 2 else 10
    arr = [arb(0)] * n
    arr[0] = x0
    if not is_b:
        arr[1] = x1
        arr[3] = x2
        if deg == 3:
            arr[6] = ((1 + 2 * x0 * x0) * x1_2 * x1) / 6
    else:
        arr[2] = x1
        arr[5] = x2
        if deg == 3:
            arr[9] = ((1 + 2 * x0 * x0) * x1_2 * x1) / 6
    return Jet2D(deg, arr)


def eval_hess_jet2d(x_val: arb, y_val: arb, deg: int, sp_arb: dict):
    """Exact Jet2D (deg 2 or 3) of c * (F_aa, F_ab, F_bb) with respect to (da, db) at quantile (x_val, y_val)."""
    x = make_ppf_jet(x_val, deg, is_b=False)
    y = make_ppf_jet(y_val, deg, is_b=True)

    c_a = sp_arb["c_a"]
    r0_a = sp_arb["r0_a"]
    delta_a = sp_arb["delta_a"]
    au_a = sp_arb["au_a"]
    av_a = sp_arb["av_a"]
    d_a = sp_arb["d_a"]
    d2 = d_a * d_a
    ap_a = sp_arb["ap_a"]
    am_a = sp_arb["am_a"]
    auav4 = 4 * au_a * av_a

    u = x + y
    v = x - y
    R2 = au_a * (u * u) + av_a * (v * v) + d2
    R = R2.sqrt()
    inv_R = R.inv()
    inv_R3 = inv_R * R2.inv()
    dex = delta_a * (-(R - d_a)).exp()
    rho = r0_a + dex
    r2 = rho * rho
    s2 = 1 - r2
    sr = s2.sqrt()
    inv_s2 = s2.inv()

    sx = (au_a * u + av_a * v) * inv_R
    sy = (au_a * u - av_a * v) * inv_R
    x2 = x * x
    y2 = y * y
    xy = x * y
    sxx = (auav4 * y2 + ap_a * d2) * inv_R3
    syy = (auav4 * x2 + ap_a * d2) * inv_R3
    sxy = (-auav4 * xy + am_a * d2) * inv_R3

    K_dex = ((rho * s2 - rho * (x2 + y2) - (1 + r2) * xy) * (inv_s2 * inv_s2)) * dex
    xp = (x + rho * y) * inv_s2
    yp = (y + rho * x) * inv_s2
    sx2 = sx * sx
    sy2 = sy * sy
    sxsy = sx * sy

    At = r0_a + dex * (1 - (2 * xp - x) * sx - (sx2 - sxx) - K_dex * sx2)
    Bt = r0_a + dex * (1 - (2 * yp - y) * sy - (sy2 - syy) - K_dex * sy2)
    Ct = 1 + dex * (-xp * sy - yp * sx - (sxsy - sxy) - K_dex * sxsy)

    i2s = HALF * inv_s2
    k1 = 1 - 2 * r2
    e_aa = ((k1 * x2 - y2 - 2 * rho * xy) * i2s).exp()
    e_bb = ((-x2 + k1 * y2 - 2 * rho * xy) * i2s).exp()
    e_ab = ((-r2 * (x2 + y2) - 2 * rho * xy) * i2s).exp()
    sc = c_a * sr.inv()
    return sc * e_aa * At, sc * e_ab * Ct, sc * e_bb * Bt


def taylor2d_from_hess_jets(Haa_pt: Jet2D, Hab_pt: Jet2D, Hbb_pt: Jet2D,
                            Haa_box: Jet2D, Hab_box: Jet2D, Hbb_box: Jet2D,
                            ra: arb, rb: arb):
    """Assemble exact 2D Taylor coeffs c_{i,j} (2 <= i+j <= 4) around midpoint
    and rigorous order-5 remainder bound E_5 >= max_{|u|<=ra, |v|<=rb} |R_5(u, v)|."""
    a, b, g = Haa_pt.c, Hab_pt.c, Hbb_pt.c
    # Order 2: (2,0), (1,1), (0,2)
    c20 = a[0] * HALF
    c11 = b[0]
    c02 = g[0] * HALF
    # Order 3: (3,0), (2,1), (1,2), (0,3)
    c30 = a[1] / 6
    c21 = a[2] * HALF          # == b[1] / 2
    c12 = g[1] * HALF          # == b[2] / 2
    c03 = g[2] / 6
    # Order 4: (4,0), (3,1), (2,2), (1,3), (0,4)
    c40 = a[3] / 12
    c31 = a[4] / 6             # == b[3] / 3
    c22 = a[5] * HALF          # == b[4] / 4 == g[3] / 2
    c13 = g[4] / 6             # == b[5] / 3
    c04 = g[5] / 12

    # Order 5 interval remainder on box:
    # c_{5,0} = alpha_{3,0}/20, c_{4,1} = min(|alpha_{2,1}|/12, |beta_{3,0}|/4), etc.
    ab, bb, gb = Haa_box.c, Hab_box.c, Hbb_box.c
    def min_abs(*xs):
        m = abs(xs[0])
        for z in xs[1:]:
            az = abs(z)
            if bool(arb(az.upper()) < arb(m.upper())):
                m = az
        return m

    m50 = abs(ab[6]) / 20
    m41 = min_abs(ab[7] / 12, bb[6] / 4)
    m32 = min_abs(ab[8] / 6, bb[7] / 6, gb[6] / 2)
    m23 = min_abs(gb[7] / 6, bb[8] / 6, ab[9] / 2)
    m14 = min_abs(gb[8] / 12, bb[9] / 4)
    m05 = abs(gb[9]) / 20
    ra2, rb2 = ra * ra, rb * rb
    ra3, rb3 = ra2 * ra, rb2 * rb
    ra4, rb4 = ra2 * ra2, rb2 * rb2
    E5 = arb((m50 * ra4 * ra + m41 * ra4 * rb + m32 * ra3 * rb2 + m23 * ra2 * rb3 + m14 * ra * rb4 + m05 * rb4 * rb).upper())
    return (c20, c11, c02, c30, c21, c12, c03, c40, c31, c22, c13, c04), E5


# ---------------------------------------------------------------------------
# 2. 4D Degree-4 Polynomial Manipulation & Exact Shifted-Cholesky Lower Bound
# ---------------------------------------------------------------------------

MONS_4D_DEG4 = [
    (i0, i1, i2, i3)
    for tot in range(5)
    for i0 in range(tot + 1)
    for i1 in range(tot + 1 - i0)
    for i2 in range(tot + 1 - i0 - i1)
    for i3 in [tot - i0 - i1 - i2]
]
MON4_IDX = {m: k for k, m in enumerate(MONS_4D_DEG4)}
N_MON4 = len(MONS_4D_DEG4)  # 70


def add_2d_poly_into_4d(P: list[arb], wt: arb, coeffs2d, idx_a: tuple[int, ...], idx_b: tuple[int, ...], r_vec: list[arb]):
    """Add wt * sum_{2<=i+j<=4} c_{i,j} * (du)^i * (dv)^j into normalized 4D poly P(t) on [-1,1]^4,
    where du = sum_{k in idx_a} (r_k / len(idx_a)) * t_k, dv = sum_{k in idx_b} (r_k / len(idx_b)) * t_k."""
    c20, c11, c02, c30, c21, c12, c03, c40, c31, c22, c13, c04 = coeffs2d
    na = len(idx_a)
    nb = len(idx_b)
    if na == 1 and nb == 1:
        ia, ib = idx_a[0], idx_b[0]
        ra, rb = r_vec[ia], r_vec[ib]
        ra2, rb2 = ra * ra, rb * rb
        ra3, rb3 = ra2 * ra, rb2 * rb
        ra4, rb4 = ra2 * ra2, rb2 * rb2
        terms = (
            (2, 0, c20 * ra2), (1, 1, c11 * ra * rb), (0, 2, c02 * rb2),
            (3, 0, c30 * ra3), (2, 1, c21 * ra2 * rb), (1, 2, c12 * ra * rb2), (0, 3, c03 * rb3),
            (4, 0, c40 * ra4), (3, 1, c31 * ra3 * rb), (2, 2, c22 * ra2 * rb2), (1, 3, c13 * ra * rb3), (0, 4, c04 * rb4),
        )
        for pa, pb, val in terms:
            e = [0, 0, 0, 0]
            e[ia] += pa
            e[ib] += pb
            P[MON4_IDX[tuple(e)]] += wt * val
    else:
        # Center term: du = (r0*t0 + r1*t1)/2, dv = (r2*t2 + r3*t3)/2
        u0, u1 = r_vec[0] * HALF, r_vec[1] * HALF
        v0, v1 = r_vec[2] * HALF, r_vec[3] * HALF
        # Powers of u = u0*t0 + u1*t1: list of (e0, e1, coeff)
        u_pows = [
            [(0, 0, arb(1))],
            [(1, 0, u0), (0, 1, u1)],
            [(2, 0, u0 * u0), (1, 1, 2 * u0 * u1), (0, 2, u1 * u1)],
            [(3, 0, u0 ** 3), (2, 1, 3 * u0 * u0 * u1), (1, 2, 3 * u0 * u1 * u1), (0, 3, u1 ** 3)],
            [(4, 0, u0 ** 4), (3, 1, 4 * (u0 ** 3) * u1), (2, 2, 6 * u0 * u0 * u1 * u1), (1, 3, 4 * u0 * (u1 ** 3)), (0, 4, u1 ** 4)],
        ]
        v_pows = [
            [(0, 0, arb(1))],
            [(1, 0, v0), (0, 1, v1)],
            [(2, 0, v0 * v0), (1, 1, 2 * v0 * v1), (0, 2, v1 * v1)],
            [(3, 0, v0 ** 3), (2, 1, 3 * v0 * v0 * v1), (1, 2, 3 * v0 * v1 * v1), (0, 3, v1 ** 3)],
            [(4, 0, v0 ** 4), (3, 1, 4 * (v0 ** 3) * v1), (2, 2, 6 * v0 * v0 * v1 * v1), (1, 3, 4 * v0 * (v1 ** 3)), (0, 4, v1 ** 4)],
        ]
        terms = (
            (2, 0, c20), (1, 1, c11), (0, 2, c02),
            (3, 0, c30), (2, 1, c21), (1, 2, c12), (0, 3, c03),
            (4, 0, c40), (3, 1, c31), (2, 2, c22), (1, 3, c13), (0, 4, c04),
        )
        for pa, pb, val in terms:
            wv = wt * val
            for e0, e1, cu in u_pows[pa]:
                wvu = wv * cu
                for e2, e3, cv in v_pows[pb]:
                    P[MON4_IDX[(e0, e1, e2, e3)]] += wvu * cv


def _poly4_eval_grad_hess_float(pf: list[float], t: list[float]):
    """Untrusted float eval of value, gradient, Hessian of degree-4 4D poly at t."""
    val = 0.0
    g = [0.0, 0.0, 0.0, 0.0]
    H = [[0.0] * 4 for _ in range(4)]
    t0, t1, t2, t3 = t
    p0 = [1.0, t0, t0*t0, t0**3, t0**4]
    p1 = [1.0, t1, t1*t1, t1**3, t1**4]
    p2 = [1.0, t2, t2*t2, t2**3, t2**4]
    p3 = [1.0, t3, t3*t3, t3**3, t3**4]
    ps = (p0, p1, p2, p3)
    for k, (i0, i1, i2, i3) in enumerate(MONS_4D_DEG4):
        c = pf[k]
        if c == 0.0:
            continue
        es = (i0, i1, i2, i3)
        v = c * p0[i0] * p1[i1] * p2[i2] * p3[i3]
        val += v
        for a in range(4):
            ea = es[a]
            if ea >= 1:
                prod = c * ea
                for q in range(4):
                    prod *= ps[q][es[q] - 1 if q == a else es[q]]
                g[a] += prod
                if ea >= 2:
                    prod2 = c * ea * (ea - 1)
                    for q in range(4):
                        prod2 *= ps[q][es[q] - 2 if q == a else es[q]]
                    H[a][a] += prod2
                for b in range(a + 1, 4):
                    eb = es[b]
                    if eb >= 1:
                        prod2 = c * ea * eb
                        for q in range(4):
                            e_q = es[q] - (1 if q == a or q == b else 0)
                            prod2 *= ps[q][e_q]
                        H[a][b] += prod2
                        H[b][a] += prod2
    return val, g, H


def _poly4_recenter_arb(P: list[arb], tc: list[arb], scale: list[arb]) -> list[arb]:
    """Exact arb affine map Q(s) = P(tc + scale * s) on [-1, 1]^4."""
    # Precompute binomial expansions of (tc_j + scale_j * s_j)^k for k = 0..4
    # Store as table pows[j][k] = list of length k+1 of arb coeffs of s_j^m
    pows = []
    for j in range(4):
        c, r = tc[j], scale[j]
        c2, r2 = c * c, r * r
        c3, r3 = c2 * c, r2 * r
        pows.append([
            [arb(1)],
            [c, r],
            [c2, 2 * c * r, r2],
            [c3, 3 * c2 * r, 3 * c * r2, r3],
            [c2 * c2, 4 * c3 * r, 6 * c2 * r2, 4 * c * r3, r2 * r2],
        ])
    Q_poly = [arb(0)] * N_MON4
    for k, (i0, i1, i2, i3) in enumerate(MONS_4D_DEG4):
        coef = P[k]
        if bool(coef == 0):
            continue
        p0, p1, p2, p3 = pows[0][i0], pows[1][i1], pows[2][i2], pows[3][i3]
        for a0, v0 in enumerate(p0):
            w0 = coef * v0
            for a1, v1 in enumerate(p1):
                w1 = w0 * v1
                for a2, v2 in enumerate(p2):
                    w2 = w1 * v2
                    for a3, v3 in enumerate(p3):
                        Q_poly[MON4_IDX[(a0, a1, a2, a3)]] += w2 * v3
    return Q_poly


def certify_poly4_positive_arb(P: list[arb], E5: arb, max_poly_splits: int = 32) -> bool:
    """100% sound zero-float arb proof that P(t) > E5 for ALL t in [-1, 1]^4!
    Uses exact quadratic-absorption at untrusted projected-Newton minimizer + recursive pure-poly splits."""
    # Fast untrusted float screen: if P(t) <= E5 at some corner/Newton point, don't waste arb time!
    pf = [float(x.mid()) for x in P]
    e5_f = float(E5.upper())

    # Projected gradient/Newton search in float on [-1, 1]^4
    def find_min_float(lo_f, hi_f):
        t = [0.5 * (lo_f[j] + hi_f[j]) for j in range(4)]
        best_v, g, H = _poly4_eval_grad_hess_float(pf, t)
        best_t = list(t)
        for _ in range(8):
            # Take damped projected gradient step
            step = [0.0] * 4
            for j in range(4):
                d_ii = max(abs(H[j][j]), 1e-12)
                step[j] = -g[j] / d_ii
            improved = False
            for alpha in (1.0, 0.5, 0.2, 0.05):
                tn = [min(hi_f[j], max(lo_f[j], t[j] + alpha * step[j])) for j in range(4)]
                vn, gn, Hn = _poly4_eval_grad_hess_float(pf, tn)
                if vn < best_v:
                    best_v, best_t, t, g, H = vn, tn, tn, gn, Hn
                    improved = True
                    break
            if not improved:
                break
        return best_v, best_t

    fv, best_t_root = find_min_float([-1.0] * 4, [1.0] * 4)
    if fv <= e5_f * 0.999:
        return False

    def corner_linear_lb_arb(Q_box: list[arb], t_hint: list[float]) -> arb:
        """Exact arb lower bound at corner sgn_j in {-1, +1} via linear absorption on u_j in [0, 1]!
        Zero O(w^3) wrapping on gradient-dominated boxes (true O(w^5) tightness!)."""
        # Map u_j in [0, 1] -> t_j = c_j + d_j * u_j where c_j = -1 if t_hint[j] <= 0 else +1, d_j = -2*c_j
        tc = [arb(-1) if t_hint[j] <= 0.0 else arb(1) for j in range(4)]
        sc = [arb(2) if t_hint[j] <= 0.0 else arb(-2) for j in range(4)]
        Qu = _poly4_recenter_arb(Q_box, tc, sc)
        # On u in [0, 1]^4: Qu(u) = Qu[0] + sum g_j u_j + sum_{|I|>=2} c_I u^I.
        # Every term with c_I < 0 satisfies c_I u^I >= c_I u_a for any a with I_a >= 1!
        # Every term with c_I >= 0 satisfies c_I u^I >= 0!
        g_rem = [
            arb(Qu[MON4_IDX[(1, 0, 0, 0)]].lower()),
            arb(Qu[MON4_IDX[(0, 1, 0, 0)]].lower()),
            arb(Qu[MON4_IDX[(0, 0, 1, 0)]].lower()),
            arb(Qu[MON4_IDX[(0, 0, 0, 1)]].lower()),
        ]
        # Only try if all linear slopes at corner are nonnegative (or absorb into largest positive slope)
        extra_neg = arb(0)
        for k, (i0, i1, i2, i3) in enumerate(MONS_4D_DEG4):
            if i0 + i1 + i2 + i3 < 2:
                continue
            clo = arb(Qu[k].lower())
            if bool(clo >= 0):
                continue
            es = (i0, i1, i2, i3)
            # Pick coordinate a with es[a] >= 1 having largest g_rem[a]
            best_a = max((a for a in range(4) if es[a] >= 1), key=lambda a: float(g_rem[a].lower()))
            g_rem[best_a] += clo
        lb = arb(Qu[0].lower())
        for j in range(4):
            if bool(g_rem[j] < 0):
                lb += g_rem[j]
        return lb

    # Sound arb lower bound on a sub-box [lo, hi] subset [-1, 1]^4
    def box_lb_arb(Q_box: list[arb]) -> arb:
        """Exact arb lower bound on Q_box(s) over s in [-1, 1]^4 via 4x4 Cholesky with deg 3,4 absorbed into H(S)."""
        c0 = Q_box[0]
        g = [Q_box[MON4_IDX[(1, 0, 0, 0)]], Q_box[MON4_IDX[(0, 1, 0, 0)]],
             Q_box[MON4_IDX[(0, 0, 1, 0)]], Q_box[MON4_IDX[(0, 0, 0, 1)]]]
        H = [[arb(0)] * 4 for _ in range(4)]
        for i in range(4):
            e = [0, 0, 0, 0]; e[i] = 2
            H[i][i] += 2 * Q_box[MON4_IDX[tuple(e)]]
            for j in range(i + 1, 4):
                e = [0, 0, 0, 0]; e[i] = 1; e[j] = 1
                v = Q_box[MON4_IDX[tuple(e)]]
                H[i][j] += v; H[j][i] += v
        unit_sym = arb(-1).union(arb(1))
        unit_pos = arb(0).union(arb(1))
        for k, (i0, i1, i2, i3) in enumerate(MONS_4D_DEG4):
            tot = i0 + i1 + i2 + i3
            if tot < 3:
                continue
            coef = Q_box[k]
            if bool(coef == 0):
                continue
            es = [i0, i1, i2, i3]
            pair = None
            for a in range(4):
                if es[a] >= 2:
                    pair = (a, a)
                    break
            if pair is None:
                nz = [a for a in range(4) if es[a] >= 1]
                pair = (nz[0], nz[1])
            a, b = pair
            rem = list(es)
            rem[a] -= 1; rem[b] -= 1
            all_even = all((x % 2 == 0) for x in rem)
            fac = unit_pos if all_even else unit_sym
            if a == b:
                H[a][a] += 2 * coef * fac
            else:
                v = coef * fac
                H[a][b] += v
                H[b][a] += v
        return c0 + M.taylor2_lower_4x4(g, H, [arb(1), arb(1), arb(1), arb(1)])

    # Fast check #1 at root: corner linear absorption (zero O(w^3) loss on gradient-dominated boxes!)
    if bool(arb((corner_linear_lb_arb(P, best_t_root) - E5).lower()) > 0):
        return True
    # Fast check #2 at root: 4x4 Cholesky with deg 3,4 absorbed
    if bool(arb((box_lb_arb(P) - E5).lower()) > 0):
        return True

    # Recursive pure-polynomial sub-splitting (ZERO transcendental evaluations!)
    stack = [([-1.0] * 4, [1.0] * 4)]
    splits = 0
    while stack:
        lo_f, hi_f = stack.pop()
        mv, mt = find_min_float(lo_f, hi_f)
        if mv <= e5_f * 0.999:
            return False
        tc = [M.q_to_arb((Q(lo_f[j]) + Q(hi_f[j])) / 2) for j in range(4)]
        sc = [M.q_to_arb((Q(hi_f[j]) - Q(lo_f[j])) / 2) for j in range(4)]
        Q_sub = _poly4_recenter_arb(P, tc, sc)
        # Relative hint inside [-1, 1]^4
        rel_hint = [2.0 * (mt[j] - 0.5 * (lo_f[j] + hi_f[j])) / (hi_f[j] - lo_f[j]) for j in range(4)]
        if bool(arb((corner_linear_lb_arb(Q_sub, rel_hint) - E5).lower()) > 0):
            continue
        if bool(arb((box_lb_arb(Q_sub) - E5).lower()) > 0):
            continue
        if splits >= max_poly_splits:
            return False
        splits += 1
        ax = max(range(4), key=lambda j: hi_f[j] - lo_f[j])
        mid = 0.5 * (lo_f[ax] + hi_f[ax])
        b1_hi = list(hi_f); b1_hi[ax] = mid
        b2_lo = list(lo_f); b2_lo[ax] = mid
        stack.append((lo_f, b1_hi))
        stack.append((b2_lo, hi_f))
    return True


# ---------------------------------------------------------------------------
# 3. Single-Slab Benchmark: Baseline Taylor-2 vs Path 2A Jet4 on r0723!
# ---------------------------------------------------------------------------

def _shard_worker(args):
    spec, r_sb_hi_q, sign_k, a_lo, a_hi, b_lo, b_hi, two_h_min, two_h_max, two_l_min, two_l_max, init_box, use_jet4, max_proc = args
    ctx.dps = 20
    sp = CPE.parse_ell_spec(spec)
    H = CPE._make_ell_helpers(sp, r_sb_hi_q, a_hi)
    r_a, c_a, c0_a, eps_a = H["r_a"], H["c_a"], H["c0_a"], H["eps_a"]
    F_tiers, Lsb_tiers = H["F_tiers"], H["Lsb_tiers"]
    dPhi_smooth_pt = H["dPhi_smooth_pt"]
    dPhi_smooth_box = H["dPhi_smooth_box"]
    hess_ell_int = H["hess_ell_int"]
    factored_cone_ok = H["factored_cone_ok"]
    sb_prune_2d = H["sb_prune_2d"]

    sp_arb = {
        "c_a": c_a, "r0_a": M.q_to_arb(sp["r0_q"]),
        "delta_a": M.q_to_arb(sp["r1_q"] - sp["r0_q"]),
        "au_a": M.q_to_arb(sp["au_q"]), "av_a": M.q_to_arb(sp["av_q"]),
        "d_a": M.q_to_arb(sp["d_q"]),
        "ap_a": M.q_to_arb(sp["au_q"] + sp["av_q"]),
        "am_a": M.q_to_arb(sp["au_q"] - sp["av_q"]),
    }

    p1 = (1 + r_a) / 4
    p0 = (1 - r_a) / 4
    w_opp = p1 if sign_k == -1 else p0
    w_sam = p0 if sign_k == -1 else p1

    stats = {"cone": 0, "sb": 0, "t2": 0, "t4": 0, "lip": 0, "pruned": 0, "proc": 0, "left": 0}
    two_a_lo, two_a_hi = 2 * a_lo, 2 * a_hi
    two_b_lo, two_b_hi = 2 * b_lo, 2 * b_hi
    Q2 = Q(2)

    if True:
        if True:
            stack = [init_box]
            while stack:
                if stats["proc"] >= max_proc:
                    stats["left"] += len(stack)
                    break
                upl, uph, uml, umh, vpl, vph, vml, vmh = stack.pop()
                stats["proc"] += 1

                for _ in range(3):
                    chg = False
                    t = uml + two_h_min
                    if upl < t: upl = t; chg = True
                    t = uph - two_h_min
                    if umh > t: umh = t; chg = True
                    t = umh + two_h_max
                    if uph > t: uph = t; chg = True
                    t = upl - two_h_max
                    if uml < t: uml = t; chg = True
                    t = vml + two_l_min
                    if vpl < t: vpl = t; chg = True
                    t = vph - two_l_min
                    if vmh > t: vmh = t; chg = True
                    t = vmh + two_l_max
                    if vph > t: vph = t; chg = True
                    t = vpl - two_l_max
                    if vml < t: vml = t; chg = True
                    t = two_a_lo - umh
                    if upl < t: upl = t; chg = True
                    t = two_a_lo - uph
                    if uml < t: uml = t; chg = True
                    t = two_a_hi - uml
                    if uph > t: uph = t; chg = True
                    t = two_a_hi - upl
                    if umh > t: umh = t; chg = True
                    t = two_b_lo - vmh
                    if vpl < t: vpl = t; chg = True
                    t = two_b_lo - vph
                    if vml < t: vml = t; chg = True
                    t = two_b_hi - vml
                    if vph > t: vph = t; chg = True
                    t = two_b_hi - vpl
                    if vmh > t: vmh = t; chg = True
                    vsum_hi = vph + vmh
                    t = vsum_hi - uml
                    if uph > t: uph = t; chg = True
                    t = vsum_hi - upl
                    if umh > t: umh = t; chg = True
                    usum_lo = upl + uml
                    t = usum_lo - vmh
                    if vpl < t: vpl = t; chg = True
                    t = usum_lo - vph
                    if vml < t: vml = t; chg = True
                    s_lo = usum_lo + vpl + vml
                    if s_lo > Q2:
                        upl = uph + 1
                        break
                    t = Q2 - uml - vpl - vml
                    if uph > t: uph = t; chg = True
                    t = Q2 - upl - vpl - vml
                    if umh > t: umh = t; chg = True
                    t = Q2 - usum_lo - vml
                    if vph > t: vph = t; chg = True
                    t = Q2 - usum_lo - vpl
                    if vmh > t: vmh = t; chg = True
                    if upl > uph or uml > umh or vpl > vph or vml > vmh or not chg:
                        break
                if upl > uph or uml > umh or vpl > vph or vml > vmh:
                    stats["pruned"] += 1
                    continue

                al, ah = (upl + uml) / 2, (uph + umh) / 2
                bl, bh = (vpl + vml) / 2, (vph + vmh) / 2

                if al < Q(10, 100) or bh > Q(80, 100) or (al > Q(35, 100) and bh < Q(65, 100)):
                    if sb_prune_2d(al, ah, bl, bh):
                        stats["sb"] += 1
                        continue

                if uml > 0 and uph < 1 and vml > 0 and vph < 1:
                    xp = M.ppf_q(upl).union(M.ppf_q(uph))
                    xm = M.ppf_q(uml).union(M.ppf_q(umh))
                    yp = M.ppf_q(vpl).union(M.ppf_q(vph))
                    ym = M.ppf_q(vml).union(M.ppf_q(vmh))
                    x0 = M.ppf_q(al).union(M.ppf_q(ah))
                    y0 = M.ppf_q(bl).union(M.ppf_q(bh))
                    x_cone = ((xp + xm) * HALF).union(x0) if uph <= Q(1, 2) else xm.union(xp)
                    y_cone = ((yp + ym) * HALF).union(y0) if (vml >= Q(1, 2) or vph <= Q(1, 2)) else ym.union(yp)
                    dx_cone = arb(0).union(arb(((xp - xm) * HALF).upper()))
                    dy_cone = arb(0).union(arb(((yp - ym) * HALF).upper()))

                    if (
                        bool(arb(dx_cone.upper()) <= arb(3) / 4)
                        and bool(arb(dy_cone.upper()) <= arb(3) / 4)
                        and factored_cone_ok(x_cone, y_cone, dx_cone, dy_cone, w_opp, w_sam, X_box=xm.union(xp), Y_box=ym.union(yp))
                    ):
                        stats["cone"] += 1
                        continue

                    upm, umm, vpm, vmm = (upl + uph) / 2, (uml + umh) / 2, (vpl + vph) / 2, (vml + vmh) / 2
                    am, bm = (upm + umm) / 2, (vpm + vmm) / 2
                    r_vec = [
                        M.q_to_arb((uph - upl) / 2), M.q_to_arb((umh - uml) / 2),
                        M.q_to_arb((vph - vpl) / 2), M.q_to_arb((vmh - vml) / 2),
                    ]
                    da_pm, db_pm = dPhi_smooth_pt(upm, vmm)
                    da_mp, db_mp = dPhi_smooth_pt(umm, vpm)
                    da_pp, db_pp = dPhi_smooth_pt(upm, vpm)
                    da_mm, db_mm = dPhi_smooth_pt(umm, vmm)
                    da_0, db_0 = dPhi_smooth_pt(am, bm)
                    g0 = [
                        w_opp * da_pm + w_sam * da_pp - HALF * da_0,
                        w_opp * da_mp + w_sam * da_mm - HALF * da_0,
                        w_opp * db_mp + w_sam * db_pp - HALF * db_0,
                        w_opp * db_pm + w_sam * db_mm - HALF * db_0,
                    ]
                    a_pp_0 = Q(1) if upm + vpm > 1 else Q(0)
                    a_pm_0 = Q(1) if upm + vmm > 1 else Q(0)
                    a_mp_0 = Q(1) if umm + vpm > 1 else Q(0)

                    # Always try fast Taylor-2 first!
                    pm = hess_ell_int(xp, ym)
                    mp = hess_ell_int(xm, yp)
                    pp = hess_ell_int(xp, yp)
                    mm = hess_ell_int(xm, ym)
                    z0 = hess_ell_int(x0, y0)
                    Hess = [[arb(0)] * 4 for _ in range(4)]
                    for wt, (aa, ab, bb), du, dv in (
                        (w_opp, pm, (1, 0, 0, 0), (0, 0, 0, 1)),
                        (w_opp, mp, (0, 1, 0, 0), (0, 0, 1, 0)),
                        (w_sam, pp, (1, 0, 0, 0), (0, 0, 1, 0)),
                        (w_sam, mm, (0, 1, 0, 0), (0, 0, 0, 1)),
                        (arb(-1), z0, (HALF, HALF, 0, 0), (0, 0, HALF, HALF)),
                    ):
                        for i in range(4):
                            for j in range(i, 4):
                                v = wt * (aa * du[i] * du[j] + ab * (du[i] * dv[j] + dv[i] * du[j]) + bb * dv[i] * dv[j])
                                Hess[i][j] += v
                                if i != j:
                                    Hess[j][i] += v

                    def _eval_subgrad_t2(a_pp: Q, a_pm: Q, a_mp: Q):
                        mv = arb(0)
                        gv = list(g0)
                        if a_pp > 0:
                            wt = c0_a * w_sam * M.q_to_arb(a_pp)
                            mv += wt * M.q_to_arb(upm + vpm - 1)
                            gv[0] += wt; gv[2] += wt
                        if a_pm > 0:
                            wt = c0_a * w_opp * M.q_to_arb(a_pm)
                            mv += wt * M.q_to_arb(upm + vmm - 1)
                            gv[0] += wt; gv[3] += wt
                        if a_mp > 0:
                            wt = c0_a * w_opp * M.q_to_arb(a_mp)
                            mv += wt * M.q_to_arb(umm + vpm - 1)
                            gv[1] += wt; gv[2] += wt
                        return mv, M.taylor2_lower_4x4(gv, Hess, r_vec)

                    m0_val, t2_lb = _eval_subgrad_t2(a_pp_0, a_pm_0, a_mp_0)
                    best_add = m0_val + t2_lb
                    best_subg = (a_pp_0, a_pm_0, a_mp_0)
                    for cond, alt_list, idx_slot in (
                        (upl + vpl < 1 < uph + vph, (Q(1, 2), Q(1) - a_pp_0, Q(1, 4), Q(3, 4)), 0),
                        (upl + vml < 1 < uph + vmh, (Q(1, 2), Q(1) - a_pm_0), 1),
                        (uml + vpl < 1 < umh + vph, (Q(1, 2), Q(1) - a_mp_0), 2),
                    ):
                        if cond:
                            for a_alt in alt_list:
                                sg = [a_pp_0, a_pm_0, a_mp_0]
                                sg[idx_slot] = a_alt
                                mv2, t2_2 = _eval_subgrad_t2(*sg)
                                cand = mv2 + t2_2
                                if bool(arb(cand.lower()) > arb(best_add.lower())):
                                    best_add = cand
                                    best_subg = tuple(sg)

                    L0 = None
                    certified_t2 = False
                    for F_t in F_tiers:
                        L0 = c_a * (
                            w_opp * (F_t(upm, vmm) + F_t(umm, vpm))
                            + w_sam * (F_t(upm, vpm) + F_t(umm, vmm))
                            - F_t(am, bm)
                        )
                        tot = L0 + best_add
                        if bool(arb(tot.lower()) > 0):
                            certified_t2 = True
                            break
                        if not bool(arb(tot.upper()) > 0):
                            break
                    if certified_t2:
                        stats["t2"] += 1
                        continue

                    # Path 2A: Exact Jet4 Taylor-4 + O(w^5) check!
                    if use_jet4:
                        max_x_w = max(
                            float((arb(xp.upper()) - arb(xp.lower())).upper()),
                            float((arb(xm.upper()) - arb(xm.lower())).upper()),
                            float((arb(yp.upper()) - arb(yp.lower())).upper()),
                            float((arb(ym.upper()) - arb(ym.lower())).upper()),
                        )
                        if max_x_w <= 0.55:
                            # Use tight F_tiers[1] (16-panel Plackett) for Jet4 midpoint so Plackett radius doesn't kill O(w^5)!
                            F_j4 = F_tiers[min(1, len(F_tiers) - 1)]
                            L0_j4 = c_a * (
                                w_opp * (F_j4(upm, vmm) + F_j4(umm, vpm))
                                + w_sam * (F_j4(upm, vpm) + F_j4(umm, vmm))
                                - F_j4(am, bm)
                            )
                            xpm, xmm = M.ppf_q(upm), M.ppf_q(umm)
                            ypm, ymm = M.ppf_q(vpm), M.ppf_q(vmm)
                            x0m, y0m = M.ppf_q(am), M.ppf_q(bm)
                            P4 = [arb(0)] * N_MON4
                            P4[0] = L0_j4
                            for j in range(4):
                                e = [0, 0, 0, 0]; e[j] = 1
                                P4[MON4_IDX[tuple(e)]] = g0[j] * r_vec[j]
                            a_pp_s, a_pm_s, a_mp_s = best_subg
                            if a_pp_s > 0:
                                wt = c0_a * w_sam * M.q_to_arb(a_pp_s)
                                P4[0] += wt * M.q_to_arb(upm + vpm - 1)
                                P4[MON4_IDX[(1, 0, 0, 0)]] += wt * r_vec[0]
                                P4[MON4_IDX[(0, 0, 1, 0)]] += wt * r_vec[2]
                            if a_pm_s > 0:
                                wt = c0_a * w_opp * M.q_to_arb(a_pm_s)
                                P4[0] += wt * M.q_to_arb(upm + vmm - 1)
                                P4[MON4_IDX[(1, 0, 0, 0)]] += wt * r_vec[0]
                                P4[MON4_IDX[(0, 0, 0, 1)]] += wt * r_vec[3]
                            if a_mp_s > 0:
                                wt = c0_a * w_opp * M.q_to_arb(a_mp_s)
                                P4[0] += wt * M.q_to_arb(umm + vpm - 1)
                                P4[MON4_IDX[(0, 1, 0, 0)]] += wt * r_vec[1]
                                P4[MON4_IDX[(0, 0, 1, 0)]] += wt * r_vec[2]

                            E5_tot = arb(0)
                            ra0 = (r_vec[0] + r_vec[1]) * HALF
                            rb0 = (r_vec[2] + r_vec[3]) * HALF
                            term_specs = (
                                (w_opp, xpm, ymm, xp, ym, r_vec[0], r_vec[3], (0,), (3,)),
                                (w_opp, xmm, ypm, xm, yp, r_vec[1], r_vec[2], (1,), (2,)),
                                (w_sam, xpm, ypm, xp, yp, r_vec[0], r_vec[2], (0,), (2,)),
                                (w_sam, xmm, ymm, xm, ym, r_vec[1], r_vec[3], (1,), (3,)),
                                (arb(-1), x0m, y0m, x0, y0, ra0, rb0, (0, 1), (2, 3)),
                            )
                            ok_jets = True
                            for wt, xm_t, ym_t, xb_t, yb_t, ra_t, rb_t, ia_t, ib_t in term_specs:
                                h_pt = eval_hess_jet2d(xm_t, ym_t, 2, sp_arb)
                                h_bx = eval_hess_jet2d(xb_t, yb_t, 3, sp_arb)
                                c2d, e5_t = taylor2d_from_hess_jets(*h_pt, *h_bx, ra_t, rb_t)
                                if not e5_t.is_finite():
                                    ok_jets = False
                                    break
                                add_2d_poly_into_4d(P4, wt, c2d, ia_t, ib_t, r_vec)
                                E5_tot += abs(wt) * e5_t
                            if ok_jets and E5_tot.is_finite():
                                if certify_poly4_positive_arb(P4, E5_tot, max_poly_splits=8):
                                    stats["t4"] += 1
                                    continue

                # [5] Boundary lip fallback (exact copy from certify_phi_ell_global.py)
                is_bdry_box = (uml == 0 or uph == 1 or vml == 0 or vph == 1)
                if is_bdry_box:
                    skip_pm = (upl <= 0 and vmh >= 1) or (uph >= 1 and vml <= 0)
                    skip_mp = (uml <= 0 and vph >= 1) or (umh >= 1 and vpl <= 0)
                    skip_pp = (upl <= 0 and vph >= 1) or (uph >= 1 and vpl <= 0)
                    skip_mm = (uml <= 0 and vmh >= 1) or (umh >= 1 and vml <= 0)

                    def _dPhi_or_zero(skip, ul, uh, vl, vh):
                        return (arb(0), arb(0)) if skip else dPhi_smooth_box(ul, uh, vl, vh)

                    l_pm_a, l_pm_b = _dPhi_or_zero(skip_pm, upl, uph, vml, vmh)
                    l_mp_a, l_mp_b = _dPhi_or_zero(skip_mp, uml, umh, vpl, vph)
                    l_pp_a, l_pp_b = _dPhi_or_zero(skip_pp, upl, uph, vpl, vph)
                    l_mm_a, l_mm_b = _dPhi_or_zero(skip_mm, uml, umh, vml, vmh)
                    l_0_a, l_0_b = dPhi_smooth_box(al, ah, bl, bh)
                    g_tot = [
                        w_opp * l_pm_a + w_sam * l_pp_a - HALF * l_0_a,
                        w_opp * l_mp_a + w_sam * l_mm_a - HALF * l_0_a,
                        w_opp * l_mp_b + w_sam * l_pp_b - HALF * l_0_b,
                        w_opp * l_pm_b + w_sam * l_mm_b - HALF * l_0_b,
                    ]
                    use_pp_m0 = (upl + vpl >= 1)
                    use_pm_m0 = (upl + vml >= 1)
                    use_mp_m0 = (uml + vpl >= 1)
                    if use_pp_m0: g_tot[0] += c0_a * w_sam; g_tot[2] += c0_a * w_sam
                    if use_pm_m0: g_tot[0] += c0_a * w_opp; g_tot[3] += c0_a * w_opp
                    if use_mp_m0: g_tot[1] += c0_a * w_opp; g_tot[2] += c0_a * w_opp
                    lo_q = [upl, uml, vpl, vml]
                    hi_q = [uph, umh, vph, vmh]
                    xc = []
                    err_sum = arb(0)
                    for j in range(4):
                        glo, ghi = arb(g_tot[j].lower()), arb(g_tot[j].upper())
                        w = M.q_to_arb(hi_q[j] - lo_q[j])
                        if bool(glo >= 0): xc.append(lo_q[j])
                        elif bool(ghi <= 0): xc.append(hi_q[j])
                        elif bool(-2 * glo <= ghi): xc.append(lo_q[j]); err_sum += -glo * w
                        elif bool(2 * ghi <= -glo): xc.append(hi_q[j]); err_sum += ghi * w
                        else:
                            xc.append((lo_q[j] + hi_q[j]) / 2)
                            mg = -glo if bool(-glo > ghi) else ghi
                            err_sum += mg * (w / 2)
                    upv, umv, vpv, vmv = xc
                    av, bv = (upv + umv) / 2, (vpv + vmv) / 2
                    M0v = (
                        c0_a * w_sam * M.q_to_arb((upv + vpv - 1) if use_pp_m0 else CPE._m0_q(upl, vpl))
                        + c0_a * w_opp * M.q_to_arb((upv + vmv - 1) if use_pm_m0 else CPE._m0_q(upl, vml))
                        + c0_a * w_opp * M.q_to_arb((umv + vpv - 1) if use_mp_m0 else CPE._m0_q(uml, vpl))
                    )
                    cert_lip = False
                    for F_t in F_tiers:
                        t_pm = c_a * F_t(upl if skip_pm else upv, vml if skip_pm else vmv)
                        t_mp = c_a * F_t(uml if skip_mp else umv, vpl if skip_mp else vpv)
                        t_pp = c_a * F_t(upl if skip_pp else upv, vpl if skip_pp else vpv)
                        t_mm = c_a * F_t(uml if skip_mm else umv, vml if skip_mm else vmv)
                        t_0 = c_a * F_t(av, bv)
                        enc1 = w_opp * (t_pm + t_mp) + w_sam * (t_pp + t_mm) - t_0 + M0v - err_sum
                        if bool(arb(enc1.lower()) > 0):
                            cert_lip = True
                            break
                        if not bool(arb(enc1.upper()) > 0):
                            break
                    if cert_lip:
                        stats["lip"] += 1
                        continue

                # Split axis
                peel_u = min(Q(1, 200), a_lo / 10)
                wb_lo = min(b_lo, Q(1) - b_hi) if b_hi < 1 and b_lo > 0 else a_lo
                peel_v = min(Q(1, 200), max(peel_u, wb_lo / 10))
                if uml == 0 and (umh - uml) > peel_u: ax = 1
                elif vph == 1 and (vph - vpl) > peel_v: ax = 2
                elif uph == 1 and (uph - upl) > peel_u: ax = 0
                elif vml == 0 and (vmh - vml) > peel_v: ax = 3
                elif uml > 0 and uph < 1 and vml > 0 and vph < 1:
                    x_widths = [
                        arb(xp.upper()) - arb(xp.lower()), arb(xm.upper()) - arb(xm.lower()),
                        arb(yp.upper()) - arb(yp.lower()), arb(ym.upper()) - arb(ym.lower()),
                    ]
                    ax = max(range(4), key=lambda k: float(x_widths[k].upper()))
                else:
                    u_sc = a_hi
                    v_sc = max(a_hi, min(Q(1, 2), max(Q(1) - b_lo, b_hi)))
                    widths = [(uph - upl) / u_sc, (umh - uml) / u_sc, (vph - vpl) / v_sc, (vmh - vml) / v_sc]
                    ax = max(range(4), key=lambda k: widths[k])
                b1 = [upl, uph, uml, umh, vpl, vph, vml, vmh]
                b2 = b1.copy()
                mid = (b1[2 * ax] + b1[2 * ax + 1]) / 2
                b1[2 * ax + 1] = mid; b2[2 * ax] = mid
                stack.append(tuple(b1)); stack.append(tuple(b2))

    return stats


def run_slab_comparison(spec: dict, r_sb_hi_q: Q, sign_k: int, a_lo: Q, a_hi: Q,
                        b_lo: Q, b_hi: Q, h1: Q, l1: Q, max_proc_shard: int = 100000, n_workers: int = 16):
    ctx.dps = 20
    sp = CPE.parse_ell_spec(spec)
    sp_arb = {
        "c_a": M.q_to_arb(sp["c_q"]), "r0_a": M.q_to_arb(sp["r0_q"]),
        "delta_a": M.q_to_arb(sp["r1_q"] - sp["r0_q"]),
        "au_a": M.q_to_arb(sp["au_q"]), "av_a": M.q_to_arb(sp["av_q"]),
        "d_a": M.q_to_arb(sp["d_q"]),
        "ap_a": M.q_to_arb(sp["au_q"] + sp["av_q"]),
        "am_a": M.q_to_arb(sp["au_q"] - sp["av_q"]),
    }
    x_t, y_t = M.ppf_q(Q(2, 5)), M.ppf_q(Q(3, 5))
    h2 = eval_hess_jet2d(x_t, y_t, 2, sp_arb)
    d1 = h2[0].c[2] - h2[1].c[1]
    d2 = h2[2].c[1] - h2[1].c[2]
    d3 = h2[0].c[5] * HALF - h2[1].c[4] / 4
    assert bool(d1.contains(arb(0))) and bool(d2.contains(arb(0))) and bool(d3.contains(arb(0)))

    branches = [
        ("BranchH", 2 * h1, Q(1), Q(0), Q(1)),
        ("BranchL", Q(0), 2 * h1, 2 * l1, Q(1)),
    ]
    shard_jobs = []
    for _, th_min, th_max, tl_min, tl_max in branches:
        shards = CPE._make_shards(a_lo, a_hi, b_lo, b_hi, th_min, th_max, tl_min, tl_max, target=64)
        for bx in shards:
            shard_jobs.append((th_min, th_max, tl_min, tl_max, bx))

    def run_mode(use_jet4: bool):
        t0 = time.time()
        tasks = [
            (spec, r_sb_hi_q, sign_k, a_lo, a_hi, b_lo, b_hi, th_min, th_max, tl_min, tl_max, bx, use_jet4, max_proc_shard)
            for th_min, th_max, tl_min, tl_max, bx in shard_jobs
        ]
        tot = {"cone": 0, "sb": 0, "t2": 0, "t4": 0, "lip": 0, "pruned": 0, "proc": 0, "left": 0}
        with mp.Pool(processes=n_workers) as pool:
            for st in pool.imap_unordered(_shard_worker, tasks, chunksize=1):
                for k in tot:
                    tot[k] += st[k]
        tot["wall_sec"] = round(time.time() - t0, 2)
        return tot

    print(f"\nSlab sign_k={sign_k:+d}, a=[{a_lo}, {a_hi}], b=[{b_lo}, {b_hi}], collar=({h1}, {l1}) [{len(shard_jobs)} shards, {n_workers} workers]:", flush=True)
    st_t2 = run_mode(use_jet4=False)
    print(f"  Baseline : {st_t2}", flush=True)
    st_j4 = run_mode(use_jet4=True)
    print(f"  Jet4     : {st_j4}", flush=True)
    if st_j4["left"] == 0 and st_t2["left"] == 0:
        ratio = st_t2["proc"] / max(1, st_j4["proc"])
        print(f"  >>> BOX REDUCTION (Taylor-2 -> Jet4): {ratio:.2f}x ({st_t2['proc']:,} -> {st_j4['proc']:,} boxes) <<<", flush=True)
    return st_t2, st_j4


def main():
    d = json.loads((BUNDLE / "anchors/phi_ell_cert_r0723.json").read_text())
    sp = d["spec"]
    r_sb_hi_q = Q(d["params"]["r_sb_hi"])

    # Test 1: sign_k = +1, [3/8, 1/2] x [3/8, 5/8]
    run_slab_comparison(sp, r_sb_hi_q, sign_k=+1, a_lo=Q(3, 8), a_hi=Q(1, 2), b_lo=Q(3, 8), b_hi=Q(5, 8), h1=Q(1, 256), l1=Q(1, 256))

    # Test 2: HARDEST interior slab sign_k = -1, [3/8, 1/2] x [3/8, 5/8] (613,207 baseline boxes in r0723!)
    run_slab_comparison(sp, r_sb_hi_q, sign_k=-1, a_lo=Q(3, 8), a_hi=Q(1, 2), b_lo=Q(3, 8), b_hi=Q(5, 8), h1=Q(3, 4096), l1=Q(3, 4096))

    # Test 3: Mid-range slab sign_k = -1, [5/16, 3/8] x [5/16, 1/2] (part of 619,944-box slab!)
    run_slab_comparison(sp, r_sb_hi_q, sign_k=-1, a_lo=Q(5, 16), a_hi=Q(3, 8), b_lo=Q(5, 16), b_hi=Q(1, 2), h1=Q(1, 320), l1=Q(1, 320))


if __name__ == "__main__":
    main()
