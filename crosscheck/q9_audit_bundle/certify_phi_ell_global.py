# Copyright 2026 Google LLC
# Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
"""Complete, zero-gap, zero-float flint.arb global certifier for the closed-form
elliptic-cone variable-correlation Gaussian 2-point tensorization subsolution:

    rho(x, y)       = r_0 + (r_1 - r_0) * exp(-(sqrt(a_u*(x+y)^2 + a_v*(x-y)^2 + d^2) - d)),
    F(a, b)         = Lambda_{-rho(Phi^{-1}(a), Phi^{-1}(b))}^{Gauss}(a, b),
    Phi_hat(a, b)   = c * F(a, b) + (1 - c) * max(0, a + b - 1),
    Phi_tilde(a, b) = max(Phi_hat(a, b) - eps, Lambda_{-r_sb_hi}^{Gauss}(a, b)),

with exact rational parameters 0 < r < r_0 < r_1 < r_sb_hi < 1, 0 < c < 1, a_u, a_v, d, eps > 0,
and r_sb_hi >= sin(pi * r / 2).

Zero-gap proof structure on ALL of [0, 1]^4:
  0. Global 2D analytic-tail + zero-float flint.arb quadtree certification that the factored
     Hessian coefficients satisfy A_tilde > 0, B_tilde > 0, C_tilde > 0, and
     A_tilde * B_tilde - r^2 * C_tilde^2 > 0 everywhere on R^2. Because
     F_aa = (phi_2/phi(x)^2)*A_tilde, F_bb = (phi_2/phi(y)^2)*B_tilde, F_ab = (phi_2/(phi(x)*phi(y)))*C_tilde,
     with F_a(0+, b) = F_b(a, 0+) = 0, this rigorously proves globally on (0, 1)^2:
       - F is strictly increasing and strictly convex in each variable,
       - F is strictly supermodular (F_ab > 0),
       - F_a, F_b in [0, 1] are strictly increasing in BOTH arguments (exact corner gradient boxes!).
  1. Exact symmetry (a, b) <-> (b, a), (a, b) <-> (1-a, 1-b), (h, k) <-> (-h, -k) reduces [0, 1]^4
     to Omega = {0 <= a <= 1/2, a <= b <= 1-a, 0 <= h <= a, 0 <= l <= min(b, 1-b)} and BOTH sign_k in {-1, +1}.
  2. When Phi_tilde(a, b) = Phi_SB(a, b), Delta_r Phi_tilde >= Delta_r Phi_SB >= 0 in 1 line by Sheppard-Borell.
     On a + b <= 1, M_0 = 0 and F(a, b) <= a, so Phi_hat(a, b) <= c * a.
     Hence ALL a <= a_cut <= eps / c are proved analytically in 1 line.
  3. On Omega intersect {a >= a_cut} for BOTH sign_k in {-1, +1}:
       - Exact 2D SB active-set quadtree narrows [a_lo, a_hi] x [b_lo, b_hi],
       - Symmetric 2-sided geometric b_strips + 2D factored-center-exponential ray-cone collar,
       - 4D adaptive work-stealing over Branch H and Branch L using:
           [2] Active-region SB MVT prune,
           [3] Factored-center-exponential 2x2 ray-cone Hessian check (zero exponential wrapping!),
           [4] 4x4 arb Cholesky completing-the-square Taylor-2 lower bound with M_0 subgradient search,
           [5] Baumann-vertex 1st-order MVT + pure-SB corner substitution.
  4. Zero-float box-uniform Lorenz upper bounds certify_U_ell_box_arb (1D convexity + 2-tangent kink
     intersection in alpha) and certify_U_b1_ell_arb (2D separately-convex + supermodular corner-plane solver).

Zero intermediate 53-bit float casts occur anywhere inside any bound, comparison, or decision.
"""

from __future__ import annotations

if not __debug__:
    raise SystemExit("REFUSED: ell_exp anchor certification/verification requires nonoptimized Python (no -O)")

import hashlib
import json
import math
import multiprocessing as mp
import sys
import time
from fractions import Fraction as Q
from functools import lru_cache
from pathlib import Path
from flint import arb, ctx

BUNDLE_DIR = Path(__file__).resolve().parent
if str(BUNDLE_DIR) not in sys.path:
    sys.path.insert(0, str(BUNDLE_DIR))

import certify_phi_subsolution as M

ctx.dps = 24
HALF = arb(1) / 2


class _Dual2:
    """Zero-float 2-variable forward-mode automatic differentiation (val, dx, dy) over flint.arb."""
    __slots__ = ("v", "x", "y")

    def __init__(self, v: arb, x: arb = arb(0), y: arb = arb(0)):
        self.v = v
        self.x = x
        self.y = y

    def __add__(self, o):
        if isinstance(o, _Dual2):
            return _Dual2(self.v + o.v, self.x + o.x, self.y + o.y)
        return _Dual2(self.v + o, self.x, self.y)

    def __radd__(self, o):
        return _Dual2(o + self.v, self.x, self.y)

    def __sub__(self, o):
        if isinstance(o, _Dual2):
            return _Dual2(self.v - o.v, self.x - o.x, self.y - o.y)
        return _Dual2(self.v - o, self.x, self.y)

    def __rsub__(self, o):
        return _Dual2(o - self.v, -self.x, -self.y)

    def __neg__(self):
        return _Dual2(-self.v, -self.x, -self.y)

    def __mul__(self, o):
        if isinstance(o, _Dual2):
            return _Dual2(self.v * o.v, self.x * o.v + self.v * o.x, self.y * o.v + self.v * o.y)
        return _Dual2(self.v * o, self.x * o, self.y * o)

    def __rmul__(self, o):
        return _Dual2(o * self.v, o * self.x, o * self.y)

    def __truediv__(self, o):
        if isinstance(o, _Dual2):
            inv = arb(1) / o.v
            q = self.v * inv
            return _Dual2(q, (self.x - q * o.x) * inv, (self.y - q * o.y) * inv)
        inv = arb(1) / o
        return _Dual2(self.v * inv, self.x * inv, self.y * inv)

    def __rtruediv__(self, o):
        inv = arb(1) / self.v
        q = o * inv
        return _Dual2(q, -q * self.x * inv, -q * self.y * inv)

    def sqrt(self):
        s = self.v.sqrt()
        inv2s = HALF / s
        return _Dual2(s, self.x * inv2s, self.y * inv2s)

    def exp(self):
        e = self.v.exp()
        return _Dual2(e, e * self.x, e * self.y)


def _eval_tilde_dual_xy(
    x_a: arb, y_a: arb,
    r0_a: arb, delta_a: arb, au_a: arb, av_a: arb, d_a: arb, ap_a: arb, am_a: arb,
):
    """Exact 1st-order forward-AD enclosure of (rho, At, Bt, Ct, K) and their (d/dx, d/dy) on (x_a, y_a)."""
    x = _Dual2(x_a, arb(1), arb(0))
    y = _Dual2(y_a, arb(0), arb(1))
    u = x + y
    v = x - y
    d2 = d_a * d_a
    R2 = au_a * u * u + av_a * v * v + d2
    R = R2.sqrt()
    R3 = R2 * R
    dex = delta_a * (-(R - d_a)).exp()
    rho = r0_a + dex
    s2 = 1 - rho * rho
    s4 = s2 * s2
    sx = (au_a * u + av_a * v) / R
    sy = (au_a * u - av_a * v) / R
    auav4 = 4 * au_a * av_a
    x2 = x * x
    y2 = y * y
    xy = x * y
    sxx = (auav4 * y2 + ap_a * d2) / R3
    syy = (auav4 * x2 + ap_a * d2) / R3
    sxy = (-auav4 * xy + am_a * d2) / R3
    K = (rho * s2 - rho * (x2 + y2) - (1 + rho * rho) * xy) / s4
    xp = (x + rho * y) / s2
    yp = (y + rho * x) / s2
    At = r0_a + dex * (1 - (2 * xp - x) * sx - (sx * sx - sxx) - K * dex * sx * sx)
    Bt = r0_a + dex * (1 - (2 * yp - y) * sy - (sy * sy - syy) - K * dex * sy * sy)
    Ct = 1 + dex * (-xp * sy - yp * sx - (sx * sy - sxy) - K * dex * sx * sy)
    return rho, At, Bt, Ct, K


def _need(cond: bool, msg: str = "Verification check failed") -> None:
    if not cond:
        raise ArithmeticError(msg)


def _q_exact(x, name: str = "value") -> Q:
    if isinstance(x, bool) or not isinstance(x, (str, int, Q)):
        raise ArithmeticError(
            f"Expected exact rational (str, int, Fraction) for {name}, got {type(x).__name__}: {x!r}"
        )
    return x if isinstance(x, Q) else Q(x)


def _is_exact_int(x) -> bool:
    return isinstance(x, int) and not isinstance(x, bool)


def parse_ell_spec(spec: dict) -> dict:
    _need(isinstance(spec, dict), f"spec must be a dict, got {type(spec).__name__}")
    r_q = _q_exact(spec["r"], "spec.r")
    c_q = _q_exact(spec["c"], "spec.c")
    r0_q = _q_exact(spec["r0"], "spec.r0")
    r1_q = _q_exact(spec["r1"], "spec.r1")
    au_q = _q_exact(spec["au"], "spec.au")
    av_q = _q_exact(spec["av"], "spec.av")
    d_q = _q_exact(spec["d"], "spec.d")
    eps_q = _q_exact(spec["eps"], "spec.eps")
    _need(Q(0) < r_q < r0_q < r1_q < Q(1), f"Need 0 < r < r0 < r1 < 1: {r_q}, {r0_q}, {r1_q}")
    _need(Q(0) < c_q < Q(1), f"Need 0 < c < 1: {c_q}")
    _need(au_q > 0 and av_q > 0 and d_q > 0 and eps_q > 0, "au, av, d, eps must be > 0")
    return {
        "r_q": r_q, "c_q": c_q, "c0_q": Q(1) - c_q,
        "r0_q": r0_q, "r1_q": r1_q, "au_q": au_q, "av_q": av_q, "d_q": d_q, "eps_q": eps_q,
    }


def _m0_q(u: Q, v: Q) -> Q:
    return u + v - 1 if u + v > 1 else Q(0)


def _eval_rho_and_tilde_uv_arb(
    u: arb, v: arb,
    r0_a: arb, delta_a: arb, au_a: arb, av_a: arb, d_a: arb,
    ap_a: arb, am_a: arb,
):
    """Exact cancellation-free arb enclosure of (rho, rx, ry, At, Bt, Ct, K, R) on (u=x+y, v=x-y)."""
    x = (u + v) * HALF
    y = (u - v) * HALF
    q = au_a * u * u + av_a * v * v
    d2 = d_a * d_a
    R2 = q + d2
    R = R2.sqrt()
    R3 = R2 * R
    s = R - d_a
    ex = (-s).exp()
    rho = r0_a + delta_a * ex
    s2 = 1 - rho * rho
    s4 = s2 * s2

    inv_R = arb(1) / R
    inv_R3 = arb(1) / R3
    sx = (au_a * u + av_a * v) * inv_R
    sy = (au_a * u - av_a * v) * inv_R
    # Exact cancellation-free identities:
    #   sxx = (4*au*av*y^2 + (au+av)*d^2) / R^3
    #   syy = (4*au*av*x^2 + (au+av)*d^2) / R^3
    #   sxy = (-4*au*av*x*y + (au-av)*d^2) / R^3
    auav = au_a * av_a
    sxx = (auav * (u - v) * (u - v) + ap_a * d2) * inv_R3
    syy = (auav * (u + v) * (u + v) + ap_a * d2) * inv_R3
    sxy = (auav * (v * v - u * u) + am_a * d2) * inv_R3

    dex = delta_a * ex
    rx = -dex * sx
    ry = -dex * sy
    rxx = dex * (sx * sx - sxx)
    ryy = dex * (sy * sy - syy)
    rxy = dex * (sx * sy - sxy)

    x2_p_y2 = (u * u + v * v) * HALF
    xy = (u * u - v * v) * (HALF * HALF)
    K = (rho * s2 - rho * x2_p_y2 - (1 + rho * rho) * xy) / s4
    inv_s2 = arb(1) / s2
    xp = (x + rho * y) * inv_s2
    yp = (y + rho * x) * inv_s2

    At = r0_a + dex * (1 - (2 * xp - x) * sx - (sx * sx - sxx) - K * dex * sx * sx)
    Bt = r0_a + dex * (1 - (2 * yp - y) * sy - (sy * sy - syy) - K * dex * sy * sy)
    Ct = 1 + dex * (-xp * sy - yp * sx - (sx * sy - sxy) - K * dex * sx * sy)
    return rho, rx, ry, rxx, ryy, rxy, At, Bt, Ct, K, R


def _eval_rho_and_tilde_arb(
    x: arb, y: arb,
    r0_a: arb, delta_a: arb, au_a: arb, av_a: arb, d_a: arb,
    ap_a: arb, am_a: arb,
):
    """Exact cancellation-free arb enclosure of (rho, rx, ry, At, Bt, Ct, K, R) on (x, y)."""
    u = x + y
    v = x - y
    q = au_a * u * u + av_a * v * v
    d2 = d_a * d_a
    R2 = q + d2
    R = R2.sqrt()
    R3 = R2 * R
    s = R - d_a
    ex = (-s).exp()
    rho = r0_a + delta_a * ex
    s2 = 1 - rho * rho
    s4 = s2 * s2

    inv_R = arb(1) / R
    inv_R3 = arb(1) / R3
    sx = (au_a * u + av_a * v) * inv_R
    sy = (au_a * u - av_a * v) * inv_R
    auav4 = 4 * au_a * av_a
    x2, y2, xy = x * x, y * y, x * y
    sxx = (auav4 * y2 + ap_a * d2) * inv_R3
    syy = (auav4 * x2 + ap_a * d2) * inv_R3
    sxy = (-auav4 * xy + am_a * d2) * inv_R3

    dex = delta_a * ex
    rx = -dex * sx
    ry = -dex * sy
    rxx = dex * (sx * sx - sxx)
    ryy = dex * (sy * sy - syy)
    rxy = dex * (sx * sy - sxy)

    K = (rho * s2 - rho * (x2 + y2) - (1 + rho * rho) * xy) / s4
    inv_s2 = arb(1) / s2
    xp = (x + rho * y) * inv_s2
    yp = (y + rho * x) * inv_s2

    At = r0_a + dex * (1 - (2 * xp - x) * sx - (sx * sx - sxx) - K * dex * sx * sx)
    Bt = r0_a + dex * (1 - (2 * yp - y) * sy - (sy * sy - syy) - K * dex * sy * sy)
    Ct = 1 + dex * (-xp * sy - yp * sx - (sx * sy - sxy) - K * dex * sx * sy)
    return rho, rx, ry, rxx, ryy, rxy, At, Bt, Ct, K, R


def verify_ell_global_hess(sp: dict) -> dict:
    """Zero-float flint.arb proof that A_tilde > 0, B_tilde > 0, C_tilde > 0, and
    A_tilde * B_tilde - r^2 * C_tilde^2 > 0 EVERYWHERE on R^2.

    Combines:
      (1) Analytic tail certificate for all R >= R_0 (where R = sqrt(au*(x+y)^2 + av*(x-y)^2 + d^2)),
      (2) Zero-float 2D flint.arb quadtree over the symmetric quarter-domain
          {x <= y, x + y <= 0, R <= R_0} subset [-U_0, 0] x [-V_0, 0] in rotated (u, v) = (x+y, x-y).
    """
    old_dps = ctx.dps
    ctx.dps = 28
    try:
        r_a = M.q_to_arb(sp["r_q"])
        r0_a = M.q_to_arb(sp["r0_q"])
        r1_a = M.q_to_arb(sp["r1_q"])
        au_a = M.q_to_arb(sp["au_q"])
        av_a = M.q_to_arb(sp["av_q"])
        d_a = M.q_to_arb(sp["d_q"])
        delta_a = r1_a - r0_a
        ap_a = au_a + av_a
        am_a = au_a - av_a
        amin_a = au_a if sp["au_q"] <= sp["av_q"] else av_a
        s1_a = ap_a.sqrt()
        smin2 = 1 - r1_a * r1_a
        smin4 = smin2 * smin2
        inv_s2amin = arb(1) / (2 * amin_a).sqrt()
        r2_a = r_a * r_a

        # (1) Analytic tail for R >= R_0
        R0_q = None
        for R0_cand in (Q(12), Q(14), Q(16), Q(20), Q(24), Q(30)):
            if R0_cand < Q(2) or R0_cand <= sp["d_q"]:
                continue
            R0 = M.q_to_arb(R0_cand)
            E0 = (-(R0 - d_a)).exp()
            E0_2 = E0 * E0
            S2 = (abs(am_a) + ap_a) / R0
            T1 = (2 * (1 + r1_a) * delta_a * s1_a * inv_s2amin / smin2) * R0 * E0
            T2 = (delta_a * delta_a * ap_a / smin4) * (
                r1_a * E0_2 + ((2 * r1_a + 1 + r1_a * r1_a) / (4 * amin_a)) * R0 * R0 * E0_2
            )
            T3 = delta_a * (ap_a + ap_a / R0) * E0
            T3c = delta_a * (ap_a + S2) * E0
            T4 = (delta_a * s1_a * inv_s2amin) * R0 * E0
            At_tail = arb((r0_a - (T1 + T2 + T3 + T4)).lower())
            Ct_tail_lo = arb((1 - (T1 + T2 + T3c)).lower())
            Ct_tail_hi = arb((1 + (T1 + T2 + T3c)).upper())
            if (
                bool(At_tail > 0)
                and bool(Ct_tail_lo > 0)
                and bool(At_tail * At_tail > r2_a * Ct_tail_hi * Ct_tail_hi)
            ):
                R0_q = R0_cand
                break
        _need(R0_q is not None, "Global Hessian analytic tail bound failed")

        R0_a = M.q_to_arb(R0_q)
        # Integer box bounds U0 >= R0 / sqrt(au), V0 >= R0 / sqrt(av) in (u=x+y, v=x-y) coordinates!
        U0_arb = R0_a / au_a.sqrt()
        V0_arb = R0_a / av_a.sqrt()
        U0_int = int(math.ceil(M.arb_upper_to_q(U0_arb, bits=4)))
        while not bool(arb(U0_int) >= U0_arb):
            U0_int += 1
        V0_int = int(math.ceil(M.arb_upper_to_q(V0_arb, bits=4)))
        while not bool(arb(V0_int) >= V0_arb):
            V0_int += 1
        U0_q, V0_q = Q(U0_int), Q(V0_int)

        # (2) 2D quadtree on exact rectangle [-U0, 0] x [-V0, 0] (quarter-domain u<=0, v<=0 <=> x<=y, x+y<=0)
        #     Wait: symmetry (u, v) -> (-u, -v) is (x,y)->(-x,-y), and (u,v)->(u,-v) is (x,y)->(y,x)!
        #     So EVERY point (u, v) in R^2 maps into {u <= 0, v <= 0} under the exact 4-element symmetry group!
        stack = [(-U0_q, Q(0), -V0_q, Q(0))]
        nodes = 0
        min_det_lo = None
        while stack:
            nodes += 1
            _need(nodes <= 1000000, f"Global 2D Hessian quadtree exceeded 1000000 nodes (left={len(stack)})")
            ul, uh, vl, vh = stack.pop()
            ui = M.q_to_arb(ul).union(M.q_to_arb(uh))
            vi = M.q_to_arb(vl).union(M.q_to_arb(vh))
            R_box = (au_a * ui * ui + av_a * vi * vi + d_a * d_a).sqrt()
            if bool(arb(R_box.lower()) >= R0_a):
                continue
            _, _, _, _, _, _, At, Bt, Ct, _, _ = _eval_rho_and_tilde_uv_arb(
                ui, vi, r0_a, delta_a, au_a, av_a, d_a, ap_a, am_a
            )
            at_lo = arb(At.lower())
            bt_lo = arb(Bt.lower())
            ct_lo = arb(Ct.lower())
            ct_hi = arb(Ct.upper())
            if bool(at_lo > 0) and bool(bt_lo > 0) and bool(ct_lo > 0):
                det_lo = arb((at_lo * bt_lo - r2_a * ct_hi * ct_hi).lower())
                if bool(det_lo > 0):
                    if min_det_lo is None or bool(det_lo < min_det_lo):
                        min_det_lo = det_lo
                    continue
            if (uh - ul) <= Q(1, 2048) and (vh - vl) <= Q(1, 2048):
                um = M.q_to_arb((ul + uh) / 2)
                vm = M.q_to_arb((vl + vh) / 2)
                _, _, _, _, _, _, Atm, Btm, Ctm, _, _ = _eval_rho_and_tilde_uv_arb(
                    um, vm, r0_a, delta_a, au_a, av_a, d_a, ap_a, am_a
                )
                det_m = Atm * Btm - r2_a * Ctm * Ctm
                if not (Atm.is_finite() and Btm.is_finite() and Ctm.is_finite() and det_m.is_finite()):
                    raise ArithmeticError(f"Global 2D Hessian FAILED: non-finite midpoint at (u={um}, v={vm})")
                if (
                    bool(arb(Atm.upper()) <= 0)
                    or bool(arb(Btm.upper()) <= 0)
                    or bool(arb(Ctm.upper()) <= 0)
                    or bool(arb(det_m.upper()) <= 0)
                ):
                    raise ArithmeticError(
                        f"Global 2D Hessian FAILED at midpoint (u={um}, v={vm}): det={det_m}"
                    )
                if (uh - ul) <= Q(1, 1 << 40) or (vh - vl) <= Q(1, 1 << 40):
                    raise ArithmeticError(
                        f"Global 2D Hessian FAILED: subdivision reached width <= 2^-40 near (u={um}, v={vm})"
                    )
            # Split weighted by sqrt(au) vs sqrt(av)
            if (uh - ul) * sp["au_q"] >= (vh - vl) * sp["av_q"]:
                m = (ul + uh) / 2
                stack.append((ul, m, vl, vh))
                stack.append((m, uh, vl, vh))
            else:
                m = (vl + vh) / 2
                stack.append((ul, uh, vl, m))
                stack.append((ul, uh, m, vh))
        return {
            "R0": str(R0_q), "U0": str(U0_q), "V0": str(V0_q), "nodes": nodes,
            "min_det_lo": float(min_det_lo.lower()) if min_det_lo is not None else 0.0,
        }
    finally:
        ctx.dps = old_dps


def verify_ell_cutoffs(sp: dict):
    """Pure zero-float flint.arb verification of:
      (A) Exact rational boundary cutoff a_cut <= eps / c,
      (B) Strict dictator corner margin (1-r)/4 - c * arccos(r_1) / (2*pi) > 0,
      (C) Certified rational upper bound r_sb_hi_q >= sin(pi * r / 2) with r_1 < r_sb_hi_q < 1,
      (D) Global 2D Hessian positivity on ALL of R^2 (proving monotonicity & convexity & supermodularity).
    """
    ctx.dps = 28
    r_q, c_q, r1_q, eps_q = sp["r_q"], sp["c_q"], sp["r1_q"], sp["eps_q"]
    a_ratio = eps_q / c_q
    a_cut = Q(1, 512)
    while a_cut > a_ratio:
        a_cut = a_cut / 2
    _need(a_cut <= a_ratio, "a_cut exceeds eps / c")

    r_a = M.q_to_arb(r_q)
    c_a = M.q_to_arb(c_q)
    r1_a = M.q_to_arb(r1_q)
    phi_half = c_a * r1_a.acos() / M.TWO_PI
    dict_margin = (1 - r_a) / 4 - phi_half
    _need(bool(arb(dict_margin.lower()) > 0), f"Dictator corner (1/2, 1/2) failed: margin={dict_margin}")

    r_sb_exact = (arb.pi() * r_a / 2).sin()
    r_sb_hi_q = M.arb_upper_to_q(r_sb_exact, bits=20)
    _need(bool(M.q_to_arb(r_sb_hi_q) >= r_sb_exact), "r_sb_hi_q failed upper bound on sin(pi*r/2)")
    _need(r1_q < r_sb_hi_q < Q(1), f"Need r1 < r_sb_hi < 1, got {r1_q}, {r_sb_hi_q}")

    hess_info = verify_ell_global_hess(sp)
    return a_cut, r_sb_hi_q, float(dict_margin.lower()), hess_info


def _make_ell_helpers(sp: dict, r_sb_hi_q: Q, a_hi: Q):
    """Build pure zero-float flint.arb value, gradient, Hessian, and factored-cone helpers."""
    r_q, c_q, c0_q = sp["r_q"], sp["c_q"], sp["c0_q"]
    r0_q, r1_q, au_q, av_q, d_q, eps_q = (
        sp["r0_q"], sp["r1_q"], sp["au_q"], sp["av_q"], sp["d_q"], sp["eps_q"]
    )
    r_a = M.q_to_arb(r_q)
    c_a = M.q_to_arb(c_q)
    c0_a = M.q_to_arb(c0_q)
    r0_a = M.q_to_arb(r0_q)
    r1_a = M.q_to_arb(r1_q)
    delta_a = r1_a - r0_a
    au_a = M.q_to_arb(au_q)
    av_a = M.q_to_arb(av_q)
    d_a = M.q_to_arb(d_q)
    eps_a = M.q_to_arb(eps_q)
    ap_a = au_a + av_a
    am_a = au_a - av_a
    rsb_a = M.q_to_arb(r_sb_hi_q)
    s_sb_a = (1 - rsb_a * rsb_a).sqrt()
    th0_a = r0_a.asin()

    def _make_plackett_var_tier(panels_base: int, panels_extra: int):
        """Rigorous Plackett oracle for F(a, b) = Lambda_{-rho(x, y)}(a, b).
        Splits [0, arcsin(rho)] = [0, arcsin(r0)] (precomputed panels_base)
        + [arcsin(r0), arcsin(rho)] (panels_extra dynamic midpoint panels + exact 2nd-deriv ball)."""
        _, Lam_r0_xy = M.make_plackett_oracle(r0_q, panels=panels_base)
        inv_pe = arb(1) / panels_extra

        def _extra_int(x: arb, y: arb, th1: arb) -> arb:
            # Integrate exp(-(A + B*sin(t))/(2*cos^2(t))) over [th0_a, th1]
            # Dynamic panel count: when dth < 1/128 (everywhere for small a!), 1 panel has remainder < 1e-8!
            dth = th1 - th0_a
            if bool(arb(dth.upper()) <= 0):
                return arb(0)
            pe = 1 if bool(arb(dth.upper()) <= arb(1) / 128) else panels_extra
            h = dth / pe
            h3_24 = (h * h * h) / 24
            A = x * x + y * y
            B = 2 * x * y
            tot = arb(0)
            for k in range(pe):
                t0 = th0_a + h * k
                t1 = th0_a + h * (k + 1)
                tm = (t0 + t1) * HALF
                ti = t0.union(t1)
                sm = tm.sin()
                cm2 = tm.cos() ** 2
                gm = (-(A + B * sm) / (2 * cm2)).exp()
                si = ti.sin()
                ci = ti.cos()
                ci2 = ci * ci
                ci3 = ci2 * ci
                ci4 = ci2 * ci2
                Qi = (A + B * si) / (2 * ci2)
                Qpi = (B * (1 + si * si) + 2 * A * si) / (2 * ci3)
                Qppi = (2 * A * (1 + 2 * si * si) + B * si * (5 + si * si)) / (2 * ci4)
                tot += h * gm + h3_24 * (Qpi * Qpi - Qppi) * (-Qi).exp()
            return tot / M.TWO_PI

        @lru_cache(maxsize=131072)
        def F_pt(u: Q, v: Q) -> arb:
            if u <= 0 or v <= 0:
                return arb(0)
            if u >= 1:
                return M.q_to_arb(v)
            if v >= 1:
                return M.q_to_arb(u)
            if u > v:
                u, v = v, u
            x, y = M.ppf_q(u), M.ppf_q(v)
            up, vp = x + y, x - y
            R = (au_a * up * up + av_a * vp * vp + d_a * d_a).sqrt()
            rho = r0_a + delta_a * (-(R - d_a)).exp()
            base_val = Lam_r0_xy(M.q_to_arb(u), M.q_to_arb(v), x, y)
            extra_val = _extra_int(x, y, rho.asin())
            return base_val - extra_val

        return F_pt

    p_list = ((16, 4), (48, 8), (128, 16)) if a_hi <= Q(1, 1000) else ((6, 3), (16, 4), (48, 8), (128, 16))
    F_tiers = [_make_plackett_var_tier(pb, pe) for pb, pe in p_list]
    sb_panels = (16, 48) if a_hi <= Q(1, 1000) else (6, 16, 48)
    Lsb_tiers = [M.make_plackett_oracle(r_sb_hi_q, panels=p)[0] for p in sb_panels]

    @lru_cache(maxsize=131072)
    def dF_pt(u: Q, v: Q):
        if (u <= 0 and v >= 1) or (u >= 1 and v <= 0):
            raise ValueError("indeterminate corner")
        if u <= 0 or v <= 0:
            return arb(0), arb(0)
        if u >= 1 or v >= 1:
            return arb(1), arb(1)
        x, y = M.ppf_q(u), M.ppf_q(v)
        up, vp = x + y, x - y
        R = (au_a * up * up + av_a * vp * vp + d_a * d_a).sqrt()
        dex = delta_a * (-(R - d_a)).exp()
        rho = r0_a + dex
        sr = (1 - rho * rho).sqrt()
        inv_2R = HALF / R
        rx = -dex * (2 * (au_a * up + av_a * vp)) * inv_2R
        ry = -dex * (2 * (au_a * up - av_a * vp)) * inv_2R
        za = (y + rho * x) / sr
        zb = (x + rho * y) / sr
        fa = M.arb_Phi(za) - (M.arb_phi(za) / sr) * rx
        fb = M.arb_Phi(zb) - (M.arb_phi(zb) / sr) * ry
        return fa, fb

    @lru_cache(maxsize=131072)
    def dLsb_pt(u: Q, v: Q):
        if (u <= 0 and v >= 1) or (u >= 1 and v <= 0):
            raise ValueError("indeterminate corner")
        if u <= 0 or v <= 0:
            return arb(0), arb(0)
        if u >= 1 or v >= 1:
            return arb(1), arb(1)
        x, y = M.ppf_q(u), M.ppf_q(v)
        return M.arb_Phi((y + rsb_a * x) / s_sb_a), M.arb_Phi((x + rsb_a * y) / s_sb_a)

    def dPhi_smooth_pt(u: Q, v: Q):
        fa, fb = dF_pt(u, v)
        return c_a * fa, c_a * fb

    def dPhi_smooth_box(ul: Q, uh: Q, vl: Q, vh: Q):
        """Exact zero-wrapping gradient box using PROVED global F_aa > 0, F_ab > 0, F_bb > 0!"""
        if (ul <= 0 and vh >= 1) or (uh >= 1 and vl <= 0):
            u01 = c_a * arb(0).union(arb(1))
            return u01, u01
        da0, db0 = dF_pt(ul, vl)
        da1, db1 = dF_pt(uh, vh)
        return c_a * da0.union(da1), c_a * db0.union(db1)

    def dLsb_box(ul: Q, uh: Q, vl: Q, vh: Q):
        if (ul <= 0 and vh >= 1) or (uh >= 1 and vl <= 0):
            u01 = arb(0).union(arb(1))
            return u01, u01
        da0, db0 = dLsb_pt(ul, vl)
        da1, db1 = dLsb_pt(uh, vh)
        return da0.union(da1), db0.union(db1)

    def _quad_centered(x_int: arb, y_int: arb, a_c: arb, b_c: arb, g_c: arb) -> arb:
        x0 = arb(x_int.mid())
        y0 = arb(y_int.mid())
        dx = x_int - x0
        dy = y_int - y0
        q0 = a_c * x0 * x0 + b_c * y0 * y0 + g_c * x0 * y0
        gx = 2 * a_c * x0 + g_c * y0
        gy = 2 * b_c * y0 + g_c * x0
        return q0 + gx * dx + gy * dy + a_c * dx * dx + b_c * dy * dy + g_c * dx * dy

    def hess_ell_int(x: arb, y: arb):
        """Exact zero-float arb enclosure of c * (F_aa, F_ab, F_bb) on quantile box (x, y).
        Inlined without unused rx/ry/rxx/ryy/rxy outputs for maximum 4D throughput."""
        u = x + y
        v = x - y
        d2 = d_a * d_a
        R2 = au_a * u * u + av_a * v * v + d2
        R = R2.sqrt()
        dex = delta_a * (-(R - d_a)).exp()
        rho = r0_a + dex
        r2 = rho * rho
        s2 = 1 - r2
        sr = s2.sqrt()
        inv_s2 = arb(1) / s2
        inv_R = arb(1) / R
        inv_R3 = inv_R / R2
        sx = (au_a * u + av_a * v) * inv_R
        sy = (au_a * u - av_a * v) * inv_R
        auav4 = 4 * au_a * av_a
        x2, y2, xy = x * x, y * y, x * y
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
        e_aa = _quad_centered(x, y, k1 * i2s, -i2s, -2 * rho * i2s)
        e_bb = _quad_centered(x, y, -i2s, k1 * i2s, -2 * rho * i2s)
        e_ab = _quad_centered(x, y, -r2 * i2s, -r2 * i2s, -2 * rho * i2s)
        sc = c_a / sr
        return sc * e_aa.exp() * At, sc * e_ab.exp() * Ct, sc * e_bb.exp() * Bt

    def factored_cone_ok(
        x_cone: arb, y_cone: arb, dx_cone: arb, dy_cone: arb, w_opp: arb, w_sam: arb,
        X_box: arb | None = None, Y_box: arb | None = None,
    ) -> bool:
        """Exact zero-wrapping COSH-PAIRED factored-center-exponential 2x2 ray-cone check!
        Absorbs BOTH the fixed-rho linear exponent AND the chain-rule K_c*(rho_x*dx +- rho_y*dy)
        linear exponent into cosh(...) = 1 + O(dx^2), leaving ONLY O(dx^2 + dy^2) remainder in M_rho!
        Uses exact 4-corner bounding box (X_box, Y_box) when provided (eliminates triple-expansion!)."""
        # 1. Enclose midpoint (rho_c, rx_c, ry_c, K_c) on x_cone x y_cone
        rm, rxc, ryc, _, _, _, _, _, _, Kc, _ = _eval_rho_and_tilde_arb(
            x_cone, y_cone, r0_a, delta_a, au_a, av_a, d_a, ap_a, am_a
        )
        rm2 = rm * rm
        sm2 = 1 - rm2
        k1m = 1 - 2 * rm2
        i2m = HALF / sm2
        inv_sm2 = arb(1) / sm2

        # 2. Enclose (At, Bt, Ct, K, rx, ry, rxx, ryy, rxy, rho) over exact 4-corner box X_box x Y_box
        if X_box is None:
            X_box = (x_cone - dx_cone).union(x_cone + dx_cone)
        if Y_box is None:
            Y_box = (y_cone - dy_cone).union(y_cone + dy_cone)
        rho_b, rx_b, ry_b, rxx_b, ryy_b, rxy_b, At_b, Bt_b, Ct_b, K_b, _ = _eval_rho_and_tilde_arb(
            X_box, Y_box, r0_a, delta_a, au_a, av_a, d_a, ap_a, am_a
        )
        at_lo = arb(At_b.lower())
        bt_lo = arb(Bt_b.lower())
        if not (bool(at_lo > 0) and bool(bt_lo > 0)):
            return False

        # Exact O(dx^2 + dy^2) remainder after absorbing K_c*(s1*rx_c*dx + s2*ry_c*dy) into cosh!
        dx_hi = arb(dx_cone.upper())
        dy_hi = arb(dy_cone.upper())
        drho_1 = arb((abs(rx_b) * dx_hi + abs(ry_b) * dy_hi).upper())
        drho_2 = arb((arb(rho_b.upper()) - arb(rho_b.lower())).upper())
        drho = drho_1 if bool(drho_1 <= drho_2) else drho_2
        drho2 = arb((HALF * (abs(rxx_b) * dx_hi * dx_hi + 2 * abs(rxy_b) * dx_hi * dy_hi + abs(ryy_b) * dy_hi * dy_hi)).upper())
        # |K(x, y, t) - K_c| <= max(|K_b.upper() - K_c.lower()|, |K_c.upper() - K_b.lower()|)
        dK1 = arb((arb(K_b.upper()) - arb(Kc.lower())).upper())
        dK2 = arb((arb(Kc.upper()) - arb(K_b.lower())).upper())
        dK = dK1 if bool(dK1 >= dK2) else dK2
        eps2 = arb((abs(Kc) * drho2 + dK * drho).upper())
        # Also compare against simple 1st-order bound and take tighter (handles tiny-drho tails cleanly)
        eps1 = arb((abs(K_b) * drho).upper())
        use_cosh_rho = bool(eps2 < eps1)
        log_m_hi = eps2 if use_cosh_rho else eps1
        M_lo = arb((-log_m_hi).exp().lower())
        M_hi = arb(log_m_hi.exp().upper())

        # 2b. EXACT ZERO-WRAPPING CAUCHY-SCHWARZ RAY-CONE TEST!
        # Since beta_k = phi_2(x_k,y_k;rho_k)/(phi(x_k)*phi(y_k)) = sqrt(alpha_k * gamma_k) identically at
        # every corner k in {1,2,3,4}, Cauchy-Schwarz gives:
        #   sqrt(A*C) >= sqrt(At_lo*Bt_lo) * (w_opp*beta_opp + w_sam*beta_sam),
        #   B         <= Ct_hi*w_opp*beta_opp - Ct_lo*w_sam*beta_sam.
        # Dividing by w_opp*beta_opp > 0, let t = (w_sam*beta_sam)/(w_opp*beta_opp) >= t_lo > 0:
        #   t >= (w_sam/w_opp) * exp(-2*rm*dx*dy/(1-rm^2) - 2*log_m_hi) * cosh(P*dx+Q*dy)/cosh(P*dx-Q*dy).
        ct_lo = arb(Ct_b.lower())
        ct_hi = arb(Ct_b.upper())
        if bool(ct_lo >= 0):
            P_c = -rm * (rm * x_cone + y_cone) * inv_sm2 + (Kc * rxc if use_cosh_rho else arb(0))
            Q_c = -rm * (rm * y_cone + x_cone) * inv_sm2 + (Kc * ryc if use_cosh_rho else arb(0))
            if bool(arb((P_c * Q_c).lower()) >= 0):
                cosh_ratio_lo = arb(1)
            else:
                p_max = arb((abs(P_c) * dx_hi).tanh().upper()) * arb((abs(Q_c) * dy_hi).tanh().upper())
                cosh_ratio_lo = arb(((1 - p_max) / (1 + p_max)).lower())
            if bool(cosh_ratio_lo > 0):
                t_lo = arb(
                    ((w_sam / w_opp) * (-(2 * rm * dx_hi * dy_hi) * inv_sm2 - 2 * log_m_hi).exp() * cosh_ratio_lo).lower()
                )
                if bool(t_lo > 0):
                    rhs_b = arb((ct_hi - ct_lo * t_lo).upper())
                    if bool(rhs_b <= 0) or bool(arb((at_lo * bt_lo * (1 + t_lo) * (1 + t_lo) - rhs_b * rhs_b).lower()) > 0):
                        return True

        # 3. Exact cosh-paired multipliers at midpoint rho = rm (with optional K_c*drho linear shift!)
        dx2, dy2, dxdy = dx_cone * dx_cone, dy_cone * dy_cone, dx_cone * dy_cone
        lin_opp = Kc * (rxc * dx_cone - ryc * dy_cone) if use_cosh_rho else arb(0)
        lin_sam = Kc * (rxc * dx_cone + ryc * dy_cone) if use_cosh_rho else arb(0)
        cA_opp = ((k1m * dx2 - dy2 + 2 * rm * dxdy) * i2m).exp() * abs(
            (k1m * x_cone * dx_cone + y_cone * dy_cone - rm * (y_cone * dx_cone - x_cone * dy_cone)) * inv_sm2 + lin_opp
        ).cosh()
        cA_sam = ((k1m * dx2 - dy2 - 2 * rm * dxdy) * i2m).exp() * abs(
            (k1m * x_cone * dx_cone - y_cone * dy_cone - rm * (y_cone * dx_cone + x_cone * dy_cone)) * inv_sm2 + lin_sam
        ).cosh()
        cC_opp = ((k1m * dy2 - dx2 + 2 * rm * dxdy) * i2m).exp() * abs(
            (-k1m * y_cone * dy_cone - x_cone * dx_cone - rm * (y_cone * dx_cone - x_cone * dy_cone)) * inv_sm2 + lin_opp
        ).cosh()
        cC_sam = ((k1m * dy2 - dx2 - 2 * rm * dxdy) * i2m).exp() * abs(
            (k1m * y_cone * dy_cone - x_cone * dx_cone - rm * (y_cone * dx_cone + x_cone * dy_cone)) * inv_sm2 + lin_sam
        ).cosh()
        cB_opp = (-(rm2 * (dx2 + dy2) - 2 * rm * dxdy) * i2m).exp() * abs(
            (-rm * (dx_cone * (rm * x_cone + y_cone) - dy_cone * (rm * y_cone + x_cone))) * inv_sm2 + lin_opp
        ).cosh()
        cB_sam = (-(rm2 * (dx2 + dy2) + 2 * rm * dxdy) * i2m).exp() * abs(
            (-rm * (dx_cone * (rm * x_cone + y_cone) + dy_cone * (rm * y_cone + x_cone))) * inv_sm2 + lin_sam
        ).cosh()

        A_lo = arb((at_lo * M_lo * (2 * w_opp * cA_opp + 2 * w_sam * cA_sam)).lower())
        C_lo = arb((bt_lo * M_lo * (2 * w_opp * cC_opp + 2 * w_sam * cC_sam)).lower())
        if not (bool(A_lo > 0) and bool(C_lo > 0)):
            return False
        ct_lo = arb(Ct_b.lower())
        ct_hi = arb(Ct_b.upper())
        cm_hi = arb((ct_hi * M_hi).upper()) if bool(ct_hi >= 0) else arb((ct_hi * M_lo).upper())
        cm_lo = arb((ct_lo * M_lo).lower()) if bool(ct_lo >= 0) else arb((ct_lo * M_hi).lower())
        B_hi = arb((cm_hi * (2 * w_opp * cB_opp) - cm_lo * (2 * w_sam * cB_sam)).upper())
        if bool(B_hi <= 0) or bool(A_lo * C_lo > B_hi * B_hi):
            return True

        # Only run Tier-2 Dual2 fallback on moderate/small-step boxes where ray-cone has a chance
        if not (bool(dx_hi <= arb(2) / 5) and bool(dy_hi <= arb(2) / 5)):
            return False

        # Tier-2 fallback: Dual2 O(dx^2) paired ray-cone check (eliminates At/Ct correlation loss & O(dx) At/Bt/Ct loss!)
        xc_m = arb(x_cone.mid())
        yc_m = arb(y_cone.mid())
        rx1 = arb((arb(x_cone.upper()) - xc_m).upper())
        rx2 = arb((xc_m - arb(x_cone.lower())).upper())
        rx_c = rx1 if bool(rx1 >= rx2) else rx2
        ry1 = arb((arb(y_cone.upper()) - yc_m).upper())
        ry2 = arb((yc_m - arb(y_cone.lower())).upper())
        ry_c = ry1 if bool(ry1 >= ry2) else ry2

        r2_a = r_a * r_a
        rho_m, At_m, Bt_m, Ct_m, K_m = _eval_tilde_dual_xy(
            xc_m, yc_m, r0_a, delta_a, au_a, av_a, d_a, ap_a, am_a
        )
        D_m = At_m.v * Bt_m.v - r2_a * Ct_m.v * Ct_m.v
        if not (bool(arb(At_m.v.lower()) > 0) and bool(arb(Bt_m.v.lower()) > 0) and bool(arb(D_m.lower()) > 0)):
            return False

        rho_4, At_4, Bt_4, Ct_4, K_4 = _eval_tilde_dual_xy(
            X_box, Y_box, r0_a, delta_a, au_a, av_a, d_a, ap_a, am_a
        )
        D_4 = At_4 * Bt_4 - r2_a * Ct_4 * Ct_4
        D_c_lo = arb((D_m - abs(D_4.x) * rx_c - abs(D_4.y) * ry_c).lower())
        At_c_lo = arb((At_m.v - abs(At_4.x) * rx_c - abs(At_4.y) * ry_c).lower())
        Bt_c_lo = arb((Bt_m.v - abs(Bt_4.x) * rx_c - abs(Bt_4.y) * ry_c).lower())
        if not (bool(D_c_lo > 0) and bool(At_c_lo > 0) and bool(Bt_c_lo > 0)):
            return False

        def _err_lin(d_m, d_4):
            return arb((abs(d_4.x - d_m.x) * dx_hi + abs(d_4.y - d_m.y) * dy_hi).upper())

        eA = _err_lin(At_m, At_4)
        eB = _err_lin(Bt_m, Bt_4)
        eC = _err_lin(Ct_m, Ct_4)
        erho = _err_lin(rho_m, rho_4)
        drho_d = arb((abs(rho_4.x) * dx_hi + abs(rho_4.y) * dy_hi).upper())
        if bool(drho < drho_d):
            drho_d = drho
        eps2_d = arb((abs(K_m.v) * erho + abs(K_4.v - K_m.v) * drho_d).upper())
        em_hi = arb((eps2_d.exp() - 1).upper())
        e_eps2 = arb(eps2_d.exp().upper())

        # Tight sound enclosure of rho_c = rho(x_c, y_c)
        rm_rad = arb((abs(rho_4.x) * rx_c + abs(rho_4.y) * ry_c).upper())
        rm_l = arb((rho_m.v - rm_rad).lower())
        rm_h = arb((rho_m.v + rm_rad).upper())
        r4_l = arb(rho_4.v.lower())
        r4_h = arb(rho_4.v.upper())
        if bool(r4_l > rm_l): rm_l = r4_l
        if bool(r4_h < rm_h): rm_h = r4_h
        rm_d = rm_l.union(rm_h)
        rm2_d = rm_d * rm_d
        sm2_d = 1 - rm2_d
        k1m_d = 1 - 2 * rm2_d
        i2m_d = HALF / sm2_d
        inv_sm2_d = arb(1) / sm2_d

        lin_o = K_m.v * (rho_m.x * dx_cone - rho_m.y * dy_cone)
        lin_s = K_m.v * (rho_m.x * dx_cone + rho_m.y * dy_cone)

        def _pair_b(Q_o, L_o, Q_s, L_s, g_m, g_4, e_g, sign_s: int):
            eQo = Q_o.exp()
            eQs = Q_s.exp()
            co = L_o.cosh()
            so = L_o.sinh()
            cs = L_s.cosh()
            ss = L_s.sinh()
            ao = g_m.x * dx_cone - g_m.y * dy_cone
            as_ = g_m.x * dx_cone + g_m.y * dy_cone
            fac = 2 * w_opp * eQo * co + sign_s * 2 * w_sam * eQs * cs
            sh = 2 * w_opp * eQo * (ao * so) + sign_s * 2 * w_sam * eQs * (as_ * ss)
            g_abs = arb(abs(g_4.v).upper())
            err = (
                2 * w_opp * eQo * co * ((g_abs + abs(ao)) * em_hi + e_g * e_eps2)
                + 2 * w_sam * eQs * cs * ((g_abs + abs(as_)) * em_hi + e_g * e_eps2)
            )
            return fac, sh, err

        fA, shA, erA = _pair_b(
            (k1m_d * dx2 - dy2 + 2 * rm_d * dxdy) * i2m_d,
            (k1m_d * x_cone * dx_cone + y_cone * dy_cone - rm_d * (y_cone * dx_cone - x_cone * dy_cone)) * inv_sm2_d + lin_o,
            (k1m_d * dx2 - dy2 - 2 * rm_d * dxdy) * i2m_d,
            (k1m_d * x_cone * dx_cone - y_cone * dy_cone - rm_d * (y_cone * dx_cone + x_cone * dy_cone)) * inv_sm2_d + lin_s,
            At_m, At_4, eA, +1,
        )
        fC, shC, erC = _pair_b(
            (k1m_d * dy2 - dx2 + 2 * rm_d * dxdy) * i2m_d,
            (-k1m_d * y_cone * dy_cone - x_cone * dx_cone - rm_d * (y_cone * dx_cone - x_cone * dy_cone)) * inv_sm2_d + lin_o,
            (k1m_d * dy2 - dx2 - 2 * rm_d * dxdy) * i2m_d,
            (k1m_d * y_cone * dy_cone - x_cone * dx_cone - rm_d * (y_cone * dx_cone + x_cone * dy_cone)) * inv_sm2_d + lin_s,
            Bt_m, Bt_4, eB, +1,
        )
        fB, shB, erB = _pair_b(
            -(rm2_d * (dx2 + dy2) - 2 * rm_d * dxdy) * i2m_d,
            (-rm_d * (dx_cone * (rm_d * x_cone + y_cone) - dy_cone * (rm_d * y_cone + x_cone))) * inv_sm2_d + lin_o,
            -(rm2_d * (dx2 + dy2) + 2 * rm_d * dxdy) * i2m_d,
            (-rm_d * (dx_cone * (rm_d * x_cone + y_cone) + dy_cone * (rm_d * y_cone + x_cone))) * inv_sm2_d + lin_s,
            Ct_m, Ct_4, eC, -1,
        )
        fA_lo = arb(fA.lower())
        fC_lo = arb(fC.lower())
        fB_hi = arb(fB.upper())
        dA_lo = arb((shA - erA).lower())
        dC_lo = arb((shC - erC).lower())
        dB_hi = arb((shB + erB).upper())
        if not (
            fA_lo.is_finite() and fC_lo.is_finite() and fB_hi.is_finite()
            and dA_lo.is_finite() and dC_lo.is_finite() and dB_hi.is_finite()
            and At_c_lo.is_finite() and Bt_c_lo.is_finite() and D_c_lo.is_finite()
        ):
            return False
        if not (bool(fA_lo > 0) and bool(fC_lo > 0)):
            return False
        A_min = arb((At_c_lo * fA_lo + dA_lo).lower())
        C_min = arb((Bt_c_lo * fC_lo + dC_lo).lower())
        if not (A_min.is_finite() and C_min.is_finite() and bool(A_min > 0) and bool(C_min > 0)):
            return False
        Ct_c_lo = arb((Ct_m.v - abs(Ct_4.x) * rx_c - abs(Ct_4.y) * ry_c).lower())
        Ct_c_hi = arb((Ct_m.v + abs(Ct_4.x) * rx_c + abs(Ct_4.y) * ry_c).upper())
        if not (Ct_c_lo.is_finite() and Ct_c_hi.is_finite()):
            return False
        B_max = arb((Ct_c_hi * fB_hi + dB_hi).upper()) if bool(fB_hi >= 0) else arb((Ct_c_lo * fB_hi + dB_hi).upper())
        if not B_max.is_finite():
            return False
        if bool(B_max <= 0):
            return True
        dB_pos = arb(0) if bool(dB_hi <= 0) else dB_hi
        if bool(fB_hi <= 0):
            return bool(arb((A_min * C_min - dB_pos * dB_pos).lower()) > 0)
        At_c_hi = arb((At_m.v + abs(At_4.x) * rx_c + abs(At_4.y) * ry_c).upper())
        Bt_c_hi = arb((Bt_m.v + abs(Bt_4.x) * rx_c + abs(Bt_4.y) * ry_c).upper())
        if not (At_c_hi.is_finite() and Bt_c_hi.is_finite()):
            return False
        At_c = At_c_lo.union(At_c_hi)
        Bt_c = Bt_c_lo.union(Bt_c_hi)
        Ct_c = Ct_c_lo.union(Ct_c_hi)
        coef_C2 = fA_lo * fC_lo * r2_a - fB_hi * fB_hi
        if not coef_C2.is_finite():
            return False
        Ct_c_lo_nn = arb(0) if bool(Ct_c_lo <= 0) else Ct_c_lo
        c2_term = (coef_C2 * Ct_c_lo_nn * Ct_c_lo_nn) if bool(arb(coef_C2.lower()) >= 0) else (coef_C2 * Ct_c_hi * Ct_c_hi)
        use_dB = dB_hi if bool(arb((Ct_c_lo * fB_hi + dB_hi).lower()) >= 0) else dB_pos
        rem = (
            fA_lo * fC_lo * D_c_lo + c2_term
            + fA_lo * dC_lo * At_c + fC_lo * dA_lo * Bt_c + dA_lo * dC_lo
            - 2 * fB_hi * use_dB * Ct_c - use_dB * use_dB
        )
        return rem.is_finite() and bool(arb(rem.lower()) > 0)

    def sb_prune_2d(al: Q, ah: Q, bl: Q, bh: Q, fast_only: bool = False) -> bool:
        """Zero-float proof that Phi_hat(a, b) - eps <= Phi_SB(a, b) on ALL of [al, ah] x [bl, bh]."""
        m0_hi = M.q_to_arb(_m0_q(ah, bh))
        if bool(arb((c_a * M.q_to_arb(ah) + c0_a * m0_hi - eps_a).upper()) <= 0):
            return True
        # Fast exact monotonicity bound (PROVED by global F_a, F_b >= 0 and Phi_SB >= 0!):
        # Escalate F_tiers when high r_sb/r0 makes coarse 6-panel Plackett radius exceed eps!
        for idx_t, F_t in enumerate(F_tiers):
            phi_hi_t = c_a * F_t(ah, bh) + c0_a * m0_hi - eps_a
            if bool(arb(phi_hi_t.upper()) <= 0):
                return True
            Lsb_t = Lsb_tiers[min(idx_t, len(Lsb_tiers) - 1)]
            lsb_lo = arb(Lsb_t(al, bl).lower())
            if bool(lsb_lo < 0):
                lsb_lo = arb(0)
            diff_mono = phi_hi_t - lsb_lo
            if bool(arb(diff_mono.upper()) <= 0):
                return True
            # Only escalate if quadrature uncertainty actually straddles 0
            if bool(arb(diff_mono.lower()) > 0):
                break
        if fast_only:
            return False
        # 1st-order MVT around midpoint with tiered Plackett escalation
        am, bm = (al + ah) / 2, (bl + bh) / 2
        ra, rb = M.q_to_arb((ah - al) / 2), M.q_to_arb((bh - bl) / 2)
        da_sm, db_sm = dPhi_smooth_box(al, ah, bl, bh)
        da_sb, db_sb = dLsb_box(al, ah, bl, bh)
        dm0 = arb(0) if ah + bh <= 1 else (arb(1) if al + bl >= 1 else arb(0).union(arb(1)))
        err = abs(da_sm + c0_a * dm0 - da_sb) * ra + abs(db_sm + c0_a * dm0 - db_sb) * rb
        m0_m = M.q_to_arb(_m0_q(am, bm))
        for idx_t, F_t in enumerate(F_tiers):
            Lsb_t = Lsb_tiers[min(idx_t, len(Lsb_tiers) - 1)]
            lsb_m = Lsb_t(am, bm)
            if bool(arb(lsb_m.lower()) < 0):
                lsb_m = arb(0).union(arb(lsb_m.upper()) if bool(arb(lsb_m.upper()) > 0) else arb(0))
            val = c_a * F_t(am, bm) + c0_a * m0_m - lsb_m + err - eps_a
            if bool(arb(val.upper()) <= 0):
                return True
            if not bool(arb(val.lower()) <= 0):
                return False
        return False

    return {
        "r_a": r_a, "c_a": c_a, "c0_a": c0_a, "eps_a": eps_a,
        "F_tiers": F_tiers, "Lsb_tiers": Lsb_tiers,
        "dF_pt": dF_pt, "dPhi_smooth_pt": dPhi_smooth_pt, "dPhi_smooth_box": dPhi_smooth_box,
        "dLsb_box": dLsb_box, "hess_ell_int": hess_ell_int,
        "factored_cone_ok": factored_cone_ok, "sb_prune_2d": sb_prune_2d,
    }


def certify_2d_collar_ell(
    sp: dict, r_sb_hi_q: Q, sign_k: int, a_lo: Q, a_hi: Q, b_lo: Q, b_hi: Q, h1: Q, l1: Q,
    max_nodes: int = 3000, H=None,
) -> bool:
    """Zero-float 2D flint.arb factored-cone + SB-active certification of ALL (a, b, h, l) in Omega with
    a in [a_lo, a_hi], b in [b_lo, b_hi], h in [0, h1], l in [0, l1]."""
    ctx.dps = 20
    if H is None:
        H = _make_ell_helpers(sp, r_sb_hi_q, a_hi)
    r_a = H["r_a"]
    p1 = (1 + r_a) / 4
    p0 = (1 - r_a) / 4
    w_opp = p1 if sign_k == -1 else p0
    w_sam = p0 if sign_k == -1 else p1
    factored_cone_ok = H["factored_cone_ok"]
    sb_prune_2d = H["sb_prune_2d"]

    b0_init = max(a_lo, b_lo)
    b1_init = min(Q(1) - a_lo, b_hi)
    if a_lo > a_hi or b0_init > b1_init:
        return True

    # Fast corner pre-screen
    for ac in (a_lo, a_hi):
        for bc in (b0_init, b1_init):
            if bc < ac or ac + bc > 1:
                continue
            if ac - h1 <= 0 or ac + h1 >= 1 or bc - l1 <= 0 or bc + l1 >= 1:
                return False
            X4 = M.ppf_q(ac - h1).union(M.ppf_q(ac + h1))
            Y4 = M.ppf_q(bc - l1).union(M.ppf_q(bc + l1))
            xc = ((M.ppf_q(ac - h1) + M.ppf_q(ac + h1)) * HALF).union(M.ppf_q(ac)) if ac + h1 <= Q(1, 2) else X4
            yc = ((M.ppf_q(bc - l1) + M.ppf_q(bc + l1)) * HALF).union(M.ppf_q(bc)) if (bc - l1 >= Q(1, 2) or bc + l1 <= Q(1, 2)) else Y4
            dxc = arb(0).union(arb((M.q_to_arb(h1) / M.arb_phi(X4)).upper()))
            dyc = arb(0).union(arb((M.q_to_arb(l1) / M.arb_phi(Y4)).upper()))
            if not factored_cone_ok(xc, yc, dxc, dyc, w_opp, w_sam, X_box=X4, Y_box=Y4):
                if not sb_prune_2d(ac, ac, bc, bc, fast_only=True):
                    return False

    stack = [(a_lo, a_hi, b0_init, b1_init)]
    proc = 0
    while stack:
        proc += 1
        if proc > max_nodes:
            return False
        al, ah, bl, bh = stack.pop()
        if bl < al: bl = al
        if ah > bh: ah = bh
        if ah > 1 - bl: ah = 1 - bl
        if bh > 1 - al: bh = 1 - al
        if al > ah or bl > bh:
            continue
        if al - h1 > 0 and ah + h1 < 1 and bl - l1 > 0 and bh + l1 < 1:
            X4 = M.ppf_q(al - h1).union(M.ppf_q(ah + h1))
            Y4 = M.ppf_q(bl - l1).union(M.ppf_q(bh + l1))
            # Exact midpoint enclosure using concavity of ppf on (0, 1/2] and convexity on [1/2, 1)
            x_cone = ((M.ppf_q(al - h1) + M.ppf_q(al + h1)) * HALF).union(M.ppf_q(ah)) if ah + h1 <= Q(1, 2) else X4
            if bl - l1 >= Q(1, 2):
                y_cone = M.ppf_q(bl).union((M.ppf_q(bh - l1) + M.ppf_q(bh + l1)) * HALF)
            elif bh + l1 <= Q(1, 2):
                y_cone = ((M.ppf_q(bl - l1) + M.ppf_q(bl + l1)) * HALF).union(M.ppf_q(bh))
            else:
                y_cone = Y4
            dx_cone = arb(0).union(arb((M.q_to_arb(h1) / M.arb_phi(X4)).upper()))
            dy_cone = arb(0).union(arb((M.q_to_arb(l1) / M.arb_phi(Y4)).upper()))
            if factored_cone_ok(x_cone, y_cone, dx_cone, dy_cone, w_opp, w_sam, X_box=X4, Y_box=Y4):
                continue
        if sb_prune_2d(al, ah, bl, bh, fast_only=True):
            continue
        if al > 0 and ah < 1 and bl > 0 and bh < 1:
            wx = arb((M.ppf_q(ah) - M.ppf_q(al)).upper())
            wy = arb((M.ppf_q(bh) - M.ppf_q(bl)).upper())
            split_a = bool(wx >= wy)
        else:
            split_a = (ah - al) / a_hi >= (bh - bl) / max(a_hi, b_hi - b_lo)
        if split_a:
            m = (al + ah) / 2
            stack.append((al, m, bl, bh))
            stack.append((m, ah, bl, bh))
        else:
            m = (bl + bh) / 2
            stack.append((al, ah, bl, m))
            stack.append((al, ah, m, bh))
    return True


_W_CACHE = {}


def _get_worker_helpers(spec_json_str: str, r_sb_hi_q: Q, a_hi: Q):
    key = (spec_json_str, r_sb_hi_q, a_hi <= Q(1, 1000))
    if key not in _W_CACHE:
        sp = parse_ell_spec(json.loads(spec_json_str))
        _W_CACHE[key] = (sp, _make_ell_helpers(sp, r_sb_hi_q, a_hi))
    return _W_CACHE[key]


def _worker_certify_shard_ell(args):
    (spec_json_str, r_sb_hi_q, sign_k, a_lo, a_hi, b_lo, b_hi,
     two_h_min, two_h_max, two_l_min, two_l_max, init_box, max_proc, deadline) = args
    ctx.dps = 20
    t0 = time.time()

    sp, H = _get_worker_helpers(spec_json_str, r_sb_hi_q, a_hi)
    r_a, c_a, c0_a, eps_a = H["r_a"], H["c_a"], H["c0_a"], H["eps_a"]
    F_tiers, Lsb_tiers = H["F_tiers"], H["Lsb_tiers"]
    dPhi_smooth_pt = H["dPhi_smooth_pt"]
    dPhi_smooth_box = H["dPhi_smooth_box"]
    hess_ell_int = H["hess_ell_int"]
    factored_cone_ok = H["factored_cone_ok"]
    sb_prune_2d = H["sb_prune_2d"]

    p1 = (1 + r_a) / 4
    p0 = (1 - r_a) / 4
    w_opp = p1 if sign_k == -1 else p0
    w_sam = p0 if sign_k == -1 else p1

    two_a_lo, two_a_hi = 2 * a_lo, 2 * a_hi
    two_b_lo, two_b_hi = 2 * b_lo, 2 * b_hi
    Q2 = Q(2)

    stack = [init_box]
    stats = {"cone": 0, "sb": 0, "t2": 0, "lip": 0, "pruned": 0, "proc": 0}

    while stack:
        if stats["proc"] >= max_proc or (deadline is not None and stats["proc"] % 8 == 0 and time.time() >= deadline):
            break
        upl, uph, uml, umh, vpl, vph, vml, vmh = stack.pop()
        stats["proc"] += 1

        # Exact rational linear constraint propagation (early-exit when fixed point reached!)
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

        # [2] Active-region Sheppard-Borell MVT prune
        if al < Q(10, 100) or bh > Q(80, 100) or (al > Q(35, 100) and bh < Q(65, 100)):
            if sb_prune_2d(al, ah, bl, bh):
                stats["sb"] += 1
                continue

        # [3] & [4] Interior checks (strictly inside (0, 1)^4)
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

            # [3] Factored-center-exponential COSH-PAIRED 2x2 ray-cone check (gated to dx,dy <= 3/4 to save huge-box overhead!)
            if (
                bool(arb(dx_cone.upper()) <= arb(3) / 4)
                and bool(arb(dy_cone.upper()) <= arb(3) / 4)
                and factored_cone_ok(x_cone, y_cone, dx_cone, dy_cone, w_opp, w_sam, X_box=xm.union(xp), Y_box=ym.union(yp))
            ):
                stats["cone"] += 1
                continue

            # [4] 4x4 Cholesky completing-the-square on Delta_r Phi_hat > 0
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

            def _eval_subgrad(a_pp: Q, a_pm: Q, a_mp: Q):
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

            m0_val, t2_lb = _eval_subgrad(a_pp_0, a_pm_0, a_mp_0)
            best_add = m0_val + t2_lb
            if upl + vpl < 1 < uph + vph:
                for a_alt in (Q(1, 2), Q(1) - a_pp_0, Q(1, 4), Q(3, 4)):
                    mv2, t2_2 = _eval_subgrad(a_alt, a_pm_0, a_mp_0)
                    cand = mv2 + t2_2
                    if bool(arb(cand.lower()) > arb(best_add.lower())):
                        best_add = cand
            if upl + vml < 1 < uph + vmh:
                for a_alt in (Q(1, 2), Q(1) - a_pm_0):
                    mv2, t2_2 = _eval_subgrad(a_pp_0, a_alt, a_mp_0)
                    cand = mv2 + t2_2
                    if bool(arb(cand.lower()) > arb(best_add.lower())):
                        best_add = cand
            if uml + vpl < 1 < umh + vph:
                for a_alt in (Q(1, 2), Q(1) - a_mp_0):
                    mv2, t2_2 = _eval_subgrad(a_pp_0, a_pm_0, a_alt)
                    cand = mv2 + t2_2
                    if bool(arb(cand.lower()) > arb(best_add.lower())):
                        best_add = cand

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

        # [5] Baumann-vertex 1st-order MVT + pure-SB corner substitution
        skip_pm = (upl <= 0 and vmh >= 1) or (uph >= 1 and vml <= 0)
        skip_mp = (uml <= 0 and vph >= 1) or (umh >= 1 and vpl <= 0)
        skip_pp = (upl <= 0 and vph >= 1) or (uph >= 1 and vpl <= 0)
        skip_mm = (uml <= 0 and vmh >= 1) or (umh >= 1 and vml <= 0)

        F0_t = F_tiers[0]
        Lsb0 = Lsb_tiers[0]
        def _want_sb(ul: Q, uh: Q, vl: Q, vh: Q) -> bool:
            um, vm = (ul + uh) / 2, (vl + vh) / 2
            ph_m = c_a * F0_t(um, vm) + c0_a * M.q_to_arb(_m0_q(um, vm))
            return bool(arb((Lsb0(ul, vl) + eps_a - ph_m).lower()) > 0)

        sb_pm = _want_sb(upl, uph, vml, vmh)
        sb_mp = _want_sb(uml, umh, vpl, vph)
        sb_pp = _want_sb(upl, uph, vpl, vph)
        sb_mm = _want_sb(uml, umh, vml, vmh)

        is_bdry_box = (uml == 0 or uph == 1 or vml == 0 or vph == 1)
        if is_bdry_box or (sb_pm or sb_mp or sb_pp or sb_mm):
            def _try_lip_with_sb(s_pm: bool, s_mp: bool, s_pp: bool, s_mm: bool) -> bool:
                def _dPhi_or_zero(skip, use_sb, ul, uh, vl, vh):
                    if skip or use_sb:
                        return arb(0), arb(0)
                    return dPhi_smooth_box(ul, uh, vl, vh)

                l_pm_a, l_pm_b = _dPhi_or_zero(skip_pm, s_pm, upl, uph, vml, vmh)
                l_mp_a, l_mp_b = _dPhi_or_zero(skip_mp, s_mp, uml, umh, vpl, vph)
                l_pp_a, l_pp_b = _dPhi_or_zero(skip_pp, s_pp, upl, uph, vpl, vph)
                l_mm_a, l_mm_b = _dPhi_or_zero(skip_mm, s_mm, uml, umh, vml, vmh)
                l_0_a, l_0_b = _dPhi_or_zero(False, False, al, ah, bl, bh)

                g_smooth = [
                    w_opp * l_pm_a + w_sam * l_pp_a - HALF * l_0_a,
                    w_opp * l_mp_a + w_sam * l_mm_a - HALF * l_0_a,
                    w_opp * l_mp_b + w_sam * l_pp_b - HALF * l_0_b,
                    w_opp * l_pm_b + w_sam * l_mm_b - HALF * l_0_b,
                ]
                m0_add = [arb(0), arb(0), arb(0), arb(0)]
                use_pp_m0 = (not s_pp) and (upl + vpl >= 1)
                use_pm_m0 = (not s_pm) and (upl + vml >= 1)
                use_mp_m0 = (not s_mp) and (uml + vpl >= 1)
                if use_pp_m0:
                    m0_add[0] += c0_a * w_sam; m0_add[2] += c0_a * w_sam
                if use_pm_m0:
                    m0_add[0] += c0_a * w_opp; m0_add[3] += c0_a * w_opp
                if use_mp_m0:
                    m0_add[1] += c0_a * w_opp; m0_add[2] += c0_a * w_opp
                g_tot = [g_smooth[j] + m0_add[j] for j in range(4)]

                lo_q = [upl, uml, vpl, vml]
                hi_q = [uph, umh, vph, vmh]
                xc = []
                err_sum = arb(0)
                for j in range(4):
                    glo = arb(g_tot[j].lower())
                    ghi = arb(g_tot[j].upper())
                    w = M.q_to_arb(hi_q[j] - lo_q[j])
                    if bool(glo >= 0):
                        xc.append(lo_q[j])
                    elif bool(ghi <= 0):
                        xc.append(hi_q[j])
                    elif bool(-2 * glo <= ghi):
                        xc.append(lo_q[j])
                        err_sum += -glo * w
                    elif bool(2 * ghi <= -glo):
                        xc.append(hi_q[j])
                        err_sum += ghi * w
                    else:
                        xc.append((lo_q[j] + hi_q[j]) / 2)
                        mg = -glo if bool(-glo > ghi) else ghi
                        err_sum += mg * (w / 2)

                upv, umv, vpv, vmv = xc
                av, bv = (upv + umv) / 2, (vpv + vmv) / 2
                M0v = arb(0)
                if not s_pp:
                    M0v += c0_a * w_sam * M.q_to_arb((upv + vpv - 1) if use_pp_m0 else _m0_q(upl, vpl))
                if not s_pm:
                    M0v += c0_a * w_opp * M.q_to_arb((upv + vmv - 1) if use_pm_m0 else _m0_q(upl, vml))
                if not s_mp:
                    M0v += c0_a * w_opp * M.q_to_arb((umv + vpv - 1) if use_mp_m0 else _m0_q(uml, vpl))

                def _corner_val_lb(skip, use_sb, ul, uh, vl, vh, uv, vv, F_t, Lsb_t):
                    if use_sb:
                        return Lsb_t(ul, vl) + eps_a
                    if not skip:
                        return c_a * F_t(uv, vv)
                    # Exact monotonicity: F(u, v) >= F(ul, vl) everywhere on [ul, uh] x [vl, vh]!
                    return c_a * F_t(ul, vl)

                def _sb_bonus(use_sb, ul: Q, uh: Q, vl: Q, vh: Q, F_t, Lsb_t) -> arb:
                    if use_sb:
                        return arb(0)
                    phi_hi = c_a * F_t(uh, vh) + c0_a * M.q_to_arb(_m0_q(uh, vh)) - eps_a
                    d = Lsb_t(ul, vl) - phi_hi
                    return arb(d.lower()) if bool(arb(d.lower()) > 0) else arb(0)

                for idx_t, F_t in enumerate(F_tiers):
                    Lsb_t = Lsb_tiers[min(idx_t, len(Lsb_tiers) - 1)]
                    t_pm = _corner_val_lb(skip_pm, s_pm, upl, uph, vml, vmh, upv, vmv, F_t, Lsb_t)
                    t_mp = _corner_val_lb(skip_mp, s_mp, uml, umh, vpl, vph, umv, vpv, F_t, Lsb_t)
                    t_pp = _corner_val_lb(skip_pp, s_pp, upl, uph, vpl, vph, upv, vpv, F_t, Lsb_t)
                    t_mm = _corner_val_lb(skip_mm, s_mm, uml, umh, vml, vmh, umv, vmv, F_t, Lsb_t)
                    t_0 = c_a * F_t(av, bv)
                    Lv = w_opp * (t_pm + t_mp) + w_sam * (t_pp + t_mm) - t_0
                    bonus = (
                        w_opp * (_sb_bonus(s_pm, upl, uph, vml, vmh, F_t, Lsb_t) + _sb_bonus(s_mp, uml, umh, vpl, vph, F_t, Lsb_t))
                        + w_sam * (_sb_bonus(s_pp, upl, uph, vpl, vph, F_t, Lsb_t) + _sb_bonus(s_mm, uml, umh, vml, vmh, F_t, Lsb_t))
                    )
                    enc1 = Lv + M0v + bonus - err_sum
                    if bool(arb(enc1.lower()) > 0):
                        return True
                    if not bool(arb(enc1.upper()) > 0):
                        break
                return False

            certified_lip = _try_lip_with_sb(sb_pm, sb_mp, sb_pp, sb_mm)
            if not certified_lip and is_bdry_box:
                b_pm = sb_pm or (upl == 0 or uph == 1 or vml == 0 or vmh == 1)
                b_mp = sb_mp or (uml == 0 or umh == 1 or vpl == 0 or vph == 1)
                b_pp = sb_pp or (upl == 0 or uph == 1 or vpl == 0 or vph == 1)
                b_mm = sb_mm or (uml == 0 or umh == 1 or vml == 0 or vmh == 1)
                if (b_pm, b_mp, b_pp, b_mm) != (sb_pm, sb_mp, sb_pp, sb_mm):
                    certified_lip = _try_lip_with_sb(b_pm, b_mp, b_pp, b_mm)
            if certified_lip:
                stats["lip"] += 1
                continue

        # Adaptive boundary peeling + quantile-space splitting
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
            x_widths = [
                arb(xp.upper()) - arb(xp.lower()), arb(xm.upper()) - arb(xm.lower()),
                arb(yp.upper()) - arb(yp.lower()), arb(ym.upper()) - arb(ym.lower()),
            ]
            ax = 0
            for k in range(1, 4):
                if bool(arb(x_widths[k].upper()) > arb(x_widths[ax].upper())):
                    ax = k
        else:
            u_sc = a_hi
            v_sc = max(a_hi, min(Q(1, 2), max(Q(1) - b_lo, b_hi)))
            widths = [(uph - upl) / u_sc, (umh - uml) / u_sc, (vph - vpl) / v_sc, (vmh - vml) / v_sc]
            ax = max(range(4), key=lambda k: widths[k])
        b1 = [upl, uph, uml, umh, vpl, vph, vml, vmh]
        b2 = b1.copy()
        mid = (b1[2 * ax] + b1[2 * ax + 1]) / 2
        b1[2 * ax + 1] = mid
        b2[2 * ax] = mid
        stack.append(tuple(b1))
        stack.append(tuple(b2))

    return {
        "done": len(stack) == 0,
        "left": len(stack),
        "sec": round(time.time() - t0, 2),
        "left_boxes": stack,
        "bounds": (b_lo, b_hi, two_h_min, two_h_max, two_l_min, two_l_max),
        **stats,
    }


def _make_shards(a_lo: Q, a_hi: Q, b_lo: Q, b_hi: Q, two_h_min: Q, two_h_max: Q, two_l_min: Q, two_l_max: Q, target: int = 128):
    boxes = [(a_lo, min(Q(1), 2 * a_hi), Q(0), a_hi, b_lo, min(Q(1), 2 * b_hi), max(Q(0), 2 * b_lo - Q(1)), b_hi)]
    u_sc = a_hi
    v_sc = max(a_hi, min(Q(1, 2), max(b_hi - b_lo, min(b_lo, Q(1) - b_hi))))
    while len(boxes) < target:
        nxt = []
        for b in boxes:
            upl, uph, uml, umh, vpl, vph, vml, vmh = b
            for _ in range(3):
                if upl < uml + two_h_min: upl = uml + two_h_min
                if umh > uph - two_h_min: umh = uph - two_h_min
                if uph > umh + two_h_max: uph = umh + two_h_max
                if uml < upl - two_h_max: uml = upl - two_h_max
                if vpl < vml + two_l_min: vpl = vml + two_l_min
                if vmh > vph - two_l_min: vmh = vph - two_l_min
                if vph > vmh + two_l_max: vph = vmh + two_l_max
                if vml < vpl - two_l_max: vml = vpl - two_l_max
                if upl < 2 * a_lo - umh: upl = 2 * a_lo - umh
                if uml < 2 * a_lo - uph: uml = 2 * a_lo - uph
                if uph > 2 * a_hi - uml: uph = 2 * a_hi - uml
                if umh > 2 * a_hi - upl: umh = 2 * a_hi - upl
                if vpl < 2 * b_lo - vmh: vpl = 2 * b_lo - vmh
                if vml < 2 * b_lo - vph: vml = 2 * b_lo - vph
                if vph > 2 * b_hi - vml: vph = 2 * b_hi - vml
                if vmh > 2 * b_hi - vpl: vmh = 2 * b_hi - vpl
                if uph > vph + vmh - uml: uph = vph + vmh - uml
                if umh > vph + vmh - upl: umh = vph + vmh - upl
                if vpl < upl + uml - vmh: vpl = upl + uml - vmh
                if vml < upl + uml - vph: vml = upl + uml - vph
                if uph > Q(2) - uml - vpl - vml: uph = Q(2) - uml - vpl - vml
                if umh > Q(2) - upl - vpl - vml: umh = Q(2) - upl - vpl - vml
                if vph > Q(2) - upl - uml - vml: vph = Q(2) - upl - uml - vml
                if vmh > Q(2) - upl - uml - vpl: vmh = Q(2) - upl - uml - vpl
            if upl > uph or uml > umh or vpl > vph or vml > vmh:
                continue
            widths = [(uph - upl) / u_sc, (umh - uml) / u_sc, (vph - vpl) / v_sc, (vmh - vml) / v_sc]
            ax = max(range(4), key=lambda k: widths[k])
            b1 = [upl, uph, uml, umh, vpl, vph, vml, vmh]
            b2 = b1.copy()
            m = (b1[2 * ax] + b1[2 * ax + 1]) / 2
            b1[2 * ax + 1] = m; b2[2 * ax] = m
            nxt.append(tuple(b1)); nxt.append(tuple(b2))
        if not nxt:
            break
        boxes = nxt
    return boxes


def _split_box_scaled(box, u_sc: Q, v_sc: Q):
    upl, uph, uml, umh, vpl, vph, vml, vmh = box
    widths = [(uph - upl) / u_sc, (umh - uml) / u_sc, (vph - vpl) / v_sc, (vmh - vml) / v_sc]
    ax = max(range(4), key=lambda k: widths[k])
    b1 = [upl, uph, uml, umh, vpl, vph, vml, vmh]
    b2 = b1.copy()
    m = (b1[2 * ax] + b1[2 * ax + 1]) / 2
    b1[2 * ax + 1] = m; b2[2 * ax] = m
    return tuple(b1), tuple(b2)


def _symmetric_b_strips(b_lo: Q, b_hi: Q):
    mid_q = Q(1, 2)
    strips = []
    if b_lo < mid_q:
        lo_end = min(b_hi, mid_q)
        cur = b_lo
        while cur < lo_end:
            nxt = min(lo_end, 4 * cur) if (cur > 0 and lo_end > 4 * cur) else lo_end
            strips.append((cur, nxt))
            cur = nxt
    if b_hi > mid_q:
        hi_start = max(b_lo, mid_q)
        top_strips = []
        cur = b_hi
        while cur > hi_start:
            w_top = Q(1) - cur
            nxt = max(hi_start, Q(1) - 4 * w_top) if (w_top > 0 and (Q(1) - hi_start) > 4 * w_top) else hi_start
            top_strips.append((nxt, cur))
            cur = nxt
        top_strips.reverse()
        strips.extend(top_strips)
    _need(strips[0][0] == b_lo and strips[-1][1] == b_hi, "b_strips endpoints mismatch")
    for i in range(len(strips) - 1):
        _need(strips[i][1] == strips[i + 1][0], "b_strips contiguity mismatch")
    return strips


def certify_ell_slab(
    spec: dict, sign_k: int, a_lo: Q, a_hi: Q,
    n_workers: int = 32, max_wall: float = 120.0, max_proc_per_task: int = 800,
    pool=None, cutoffs=None,
):
    t0 = time.time()
    sp = parse_ell_spec(spec)
    if cutoffs is None:
        cutoffs = verify_ell_cutoffs(sp)
    a_cut, r_sb_hi_q, _, _ = cutoffs
    spec_json_str = json.dumps(spec, sort_keys=True)

    orig_a_lo, orig_a_hi = a_lo, a_hi
    b_lo, b_hi = a_lo, Q(1) - a_lo
    H2 = _make_ell_helpers(sp, r_sb_hi_q, a_hi)
    sb2 = H2["sb_prune_2d"]

    # Step 0: Exact 2D SB active-set quadtree
    sb_2d_nodes = 0
    if a_hi <= Q(25, 100):
        st2 = [(a_lo, a_hi, a_lo, Q(1) - a_lo)]
        act_al, act_ah, act_bl, act_bh = Q(1), Q(0), Q(1), Q(0)
        p2 = 0
        a_tol = (a_hi - a_lo) / 16
        while st2 and p2 < 3000:
            al2, ah2, bl2, bh2 = st2.pop(); p2 += 1
            if bl2 < al2: bl2 = al2
            if ah2 > bh2: ah2 = bh2
            if ah2 > 1 - bl2: ah2 = 1 - bl2
            if bh2 > 1 - al2: bh2 = 1 - al2
            if al2 > ah2 or bl2 > bh2: continue
            if sb2(al2, ah2, bl2, bh2): continue
            w_edge = min(bl2, Q(1) - bh2)
            b_tol = min(Q(1, 32), max(Q(1, 8192), w_edge / 3))
            if (ah2 - al2) <= a_tol and (bh2 - bl2) <= b_tol:
                if al2 < act_al: act_al = al2
                if ah2 > act_ah: act_ah = ah2
                if bl2 < act_bl: act_bl = bl2
                if bh2 > act_bh: act_bh = bh2
                continue
            if (ah2 - al2) / a_tol >= (bh2 - bl2) / b_tol:
                m = (al2 + ah2) / 2; st2.append((al2, m, bl2, bh2)); st2.append((m, ah2, bl2, bh2))
            else:
                m = (bl2 + bh2) / 2; st2.append((al2, ah2, bl2, m)); st2.append((al2, ah2, m, bh2))
        sb_2d_nodes = p2
        if not st2:
            if act_al > act_ah:
                return {
                    "done": True, "sign_k": sign_k, "a_lo": str(orig_a_lo), "a_hi": str(orig_a_hi),
                    "active_box": "EMPTY(SB)", "collar": "none", "rounds": 0,
                    "sb_pre": p2, "proc": p2, "sb": p2, "cone": 0, "t2": 0, "lip": 0, "pruned": 0, "left": 0,
                    "wall_sec": round(time.time() - t0, 2),
                }
            a_lo, a_hi, b_lo, b_hi = act_al, act_ah, act_bl, act_bh

    b_strips = _symmetric_b_strips(b_lo, b_hi)
    pending = []
    sb_skipped = sb_2d_nodes
    collar_modes = []
    n_st = len(b_strips)

    for bs_lo, bs_hi in b_strips:
        wb_lo = min(bs_lo, Q(1) - bs_hi)
        h1, l1 = None, None
        for dh, dl in (
            (2, 2), (2, 4), (3, 4), (4, 4), (4, 6), (6, 6), (6, 10),
            (10, 10), (16, 16), (25, 25), (40, 40), (64, 64), (100, 100),
            (160, 160), (256, 256), (512, 512), (1024, 1024),
        ):
            ch = a_lo / dh
            cl = wb_lo / dl
            c_nodes = 2000 if dh < 16 else 12000
            if certify_2d_collar_ell(sp, r_sb_hi_q, sign_k, a_lo, a_hi, bs_lo, bs_hi, ch, cl, max_nodes=c_nodes, H=H2):
                h1, l1 = ch, cl
                break
        _need(h1 is not None, f"2D collar failed on [{a_lo},{a_hi}]x[{bs_lo},{bs_hi}] sign_k={sign_k}")
        th0, tl0 = Q(2) * h1, Q(2) * l1
        collar_modes.append(f"({h1},{l1})")

        def add_group(th_min, th_max, tl_min, tl_max, nsh):
            nonlocal sb_skipped
            shs = _make_shards(a_lo, a_hi, bs_lo, bs_hi, th_min, th_max, tl_min, tl_max, target=nsh)
            bnds = (bs_lo, bs_hi, th_min, th_max, tl_min, tl_max)
            for sh in shs:
                upl, uph, uml, umh, vpl, vph, vml, vmh = sh
                if sb2((upl + uml) / 2, (uph + umh) / 2, (vpl + vml) / 2, (vph + vmh) / 2):
                    sb_skipped += 1
                    continue
                pending.append((bnds, sh))

        add_group(th0, Q(1), Q(0), Q(1), max(32, 128 // n_st))
        add_group(Q(0), th0, tl0, Q(1), max(16, 48 // n_st))

    collar_str = f"{n_st}strips:" + ";".join(collar_modes)
    if not pending:
        return {
            "done": True, "sign_k": sign_k, "a_lo": str(orig_a_lo), "a_hi": str(orig_a_hi),
            "active_box": f"[{a_lo},{a_hi}]x[{b_lo},{b_hi}]", "collar": collar_str, "rounds": 0,
            "sb_pre": sb_skipped, "proc": sb_skipped, "sb": sb_skipped, "cone": 0, "t2": 0, "lip": 0, "pruned": 0,
            "left": 0, "wall_sec": round(time.time() - t0, 2),
        }

    own_pool = pool is None
    if own_pool:
        pool = mp.Pool(processes=min(n_workers, max(1, len(pending))))

    u_sc = a_hi
    totals = {"proc": 0, "sb": 0, "cone": 0, "t2": 0, "lip": 0, "pruned": 0}
    rounds_run = 0
    try:
        while pending and (max_wall <= 0 or (time.time() - t0) < max_wall):
            rounds_run += 1
            split_passes = 0
            while rounds_run > 1 and len(pending) < min(3 * n_workers, 192) and split_passes < 8 and (max_wall <= 0 or (time.time() - t0) < max_wall):
                split_passes += 1
                nxt = []
                for bnds, bx in pending:
                    bs_l, bs_h = bnds[0], bnds[1]
                    v_s = max(a_hi, min(Q(1, 2), max(bs_h - bs_l, min(bs_l, Q(1) - bs_h))))
                    b1, b2 = _split_box_scaled(bx, u_sc, v_s)
                    nxt.append((bnds, b1)); nxt.append((bnds, b2))
                pending = nxt
            # High throughput batching: keep each worker busy for ~1-2s per IPC call instead of 25-box micro-tasks!
            if len(pending) >= 4 * n_workers:
                p_budget = 2500
                chunk_sz = max(1, len(pending) // (6 * n_workers))
            else:
                p_budget = 600
                chunk_sz = 1
            deadline = None if max_wall <= 0 else (t0 + max_wall)
            tasks = [
                (spec_json_str, r_sb_hi_q, sign_k, a_lo, a_hi, bnds[0], bnds[1],
                 bnds[2], bnds[3], bnds[4], bnds[5], bx, p_budget, deadline)
                for bnds, bx in pending
            ]
            results = list(pool.imap_unordered(_worker_certify_shard_ell, tasks, chunksize=chunk_sz))
            next_pending = []
            for res in results:
                for k in totals:
                    totals[k] += res[k]
                if res["left_boxes"]:
                    bnds = res["bounds"]
                    for bx in res["left_boxes"]:
                        next_pending.append((bnds, bx))
            pending = next_pending
    finally:
        if own_pool:
            pool.close()
            pool.join()

    out = {
        "done": len(pending) == 0, "sign_k": sign_k,
        "a_lo": str(orig_a_lo), "a_hi": str(orig_a_hi),
        "active_box": f"[{a_lo},{a_hi}]x[{b_lo},{b_hi}]", "collar": collar_str,
        "rounds": rounds_run, "sb_pre": sb_skipped, **totals,
        "left": len(pending), "wall_sec": round(time.time() - t0, 2),
    }
    if pending:
        out["sample_left"] = [tuple(str(z) for z in bx) for _, bx in pending[:3]]
    return out


# ---------------------------------------------------------------------------
# Zero-float flint.arb Lorenz upper bounds U_ell(tau; mu) & 2D supermodular U_b1_ell(tau; B)
# ---------------------------------------------------------------------------

_U_HELPER_CACHE = {}


def _get_u_ell_helpers(sp: dict, r_sb_hi_q: Q):
    key = (
        sp["r_q"], sp["c_q"], sp["r0_q"], sp["r1_q"], sp["au_q"], sp["av_q"], sp["d_q"], sp["eps_q"], r_sb_hi_q
    )
    if key not in _U_HELPER_CACHE:
        # Build high-accuracy Plackett (panels_base=32, panels_extra=8) + exact gradient
        H = _make_ell_helpers(sp, r_sb_hi_q, Q(1, 2))
        r0_a = M.q_to_arb(sp["r0_q"])
        r1_a = M.q_to_arb(sp["r1_q"])
        delta_a = r1_a - r0_a
        au_a = M.q_to_arb(sp["au_q"])
        av_a = M.q_to_arb(sp["av_q"])
        d_a = M.q_to_arb(sp["d_q"])
        th0_a = r0_a.asin()
        _, Lam_r0_xy = M.make_plackett_oracle(sp["r0_q"], panels=32)
        sb_panels = 96 if r_sb_hi_q >= Q(9, 10) else 32
        Lsb_or = M.make_plackett_oracle(r_sb_hi_q, panels=sb_panels)[0]
        rsb_a = M.q_to_arb(r_sb_hi_q)
        ssb_a = (1 - rsb_a * rsb_a).sqrt()
        inv_pe = arb(1) / 8

        @lru_cache(maxsize=131072)
        def F_u(u: Q, v: Q) -> arb:
            if u <= 0 or v <= 0:
                return arb(0)
            if u >= 1:
                return M.q_to_arb(v)
            if v >= 1:
                return M.q_to_arb(u)
            if u > v:
                u, v = v, u
            x, y = M.ppf_q(u), M.ppf_q(v)
            up, vp = x + y, x - y
            R = (au_a * up * up + av_a * vp * vp + d_a * d_a).sqrt()
            rho = r0_a + delta_a * (-(R - d_a)).exp()
            base_val = Lam_r0_xy(M.q_to_arb(u), M.q_to_arb(v), x, y)
            th1 = rho.asin()
            dth = th1 - th0_a
            if bool(arb(dth.upper()) <= 0):
                return base_val
            h = dth * inv_pe
            h3_24 = (h * h * h) / 24
            A = x * x + y * y
            B = 2 * x * y
            tot = arb(0)
            for k in range(8):
                t0 = th0_a + h * k
                t1 = th0_a + h * (k + 1)
                tm = (t0 + t1) * HALF
                ti = t0.union(t1)
                sm = tm.sin()
                cm2 = tm.cos() ** 2
                gm = (-(A + B * sm) / (2 * cm2)).exp()
                si = ti.sin()
                ci = ti.cos()
                ci2 = ci * ci
                ci3 = ci2 * ci
                ci4 = ci2 * ci2
                Qi = (A + B * si) / (2 * ci2)
                Qpi = (B * (1 + si * si) + 2 * A * si) / (2 * ci3)
                Qppi = (2 * A * (1 + 2 * si * si) + B * si * (5 + si * si)) / (2 * ci4)
                tot += h * gm + h3_24 * (Qpi * Qpi - Qppi) * (-Qi).exp()
            return base_val - tot / M.TWO_PI

        def dLsb_db(a: Q, b: Q) -> arb:
            if a <= 0:
                return arb(0)
            if a >= 1:
                return arb(1)
            if b <= 0:
                return arb(0)
            if b >= 1:
                return arb(1)
            return M.arb_Phi((M.ppf_q(a) + rsb_a * M.ppf_q(b)) / ssb_a)

        _U_HELPER_CACHE[key] = (F_u, Lsb_or, H["dF_pt"], dLsb_db, H["c_a"], H["c0_a"], H["eps_a"])
    return _U_HELPER_CACHE[key]


def certify_U_ell_box_arb(sp: dict, r_sb_hi_q: Q, tau_q: Q, mu_lo: Q, mu_hi: Q, bits: int = 24) -> Q:
    """Zero-float flint.arb certified rational UPPER bound on
       sup_{mu in [mu_lo, mu_hi]} sup_{alpha in [0, 1]} [ (1 - tau) * alpha - Phi_tilde(1 - mu, alpha) ],
    using exact PROVED global monotonicity in first arg and convexity + 2-tangent kink intersection in alpha."""
    _need(mu_lo <= mu_hi and Q(0) <= tau_q <= Q(1), f"Invalid domain for certify_U_ell_box_arb: mu=[{mu_lo}, {mu_hi}], tau={tau_q}")
    ctx.dps = 24
    if mu_hi <= 0:
        return Q(0)
    if mu_lo >= 1:
        return max(Q(0), Q(1) - tau_q)
    a0 = max(Q(0), Q(1) - mu_hi)
    F_u, Lsb_or, dF_pt, dLsb_db, c_a, c0_a, eps_a = _get_u_ell_helpers(sp, r_sb_hi_q)
    omt = M.q_to_arb(Q(1) - tau_q)

    def phi_hat_pt(a: Q, b: Q) -> arb:
        return c_a * F_u(a, b) + c0_a * M.q_to_arb(_m0_q(a, b)) - eps_a

    def phi_pt_hi(a: Q, b: Q) -> arb:
        p_hat = phi_hat_pt(a, b)
        p_sb = Lsb_or(a, b)
        _need(p_hat.is_finite() and p_sb.is_finite(), f"Non-finite phi_pt_hi at ({a}, {b})")
        return arb(p_hat.upper()) if bool(arb(p_hat.upper()) >= arb(p_sb.upper())) else arb(p_sb.upper())

    def eval_pt_lo(al: Q) -> arb:
        val = omt * M.q_to_arb(al) - phi_pt_hi(a0, al)
        _need(val.is_finite(), f"Non-finite eval_pt_lo at al={al}")
        return val

    def eval_box_hi(al: Q, ah: Q) -> arb:
        w = M.q_to_arb(ah - al)
        al_a, ah_a = M.q_to_arb(al), M.q_to_arb(ah)
        ph_l = arb(phi_hat_pt(a0, al).lower())
        ph_h = arb(phi_hat_pt(a0, ah).lower())
        ps_l = arb(Lsb_or(a0, al).lower())
        ps_h = arb(Lsb_or(a0, ah).lower())
        # Proved global convexity in b: dF_db is increasing in b, exact subgradients at al and ah!
        # Guard indeterminate corners (a0=0, ah=1) or (a0=1, al=0)
        if (a0 <= 0 and al >= 1) or (a0 >= 1 and al <= 0):
            dh_l = arb(0)
        else:
            dh_l = arb((c_a * dF_pt(a0, al)[1] + (c0_a if a0 + al >= 1 else arb(0))).lower())
        if (a0 <= 0 and ah >= 1) or (a0 >= 1 and ah <= 0):
            dh_h = arb(1)
        else:
            dh_h = arb((c_a * dF_pt(a0, ah)[1] + (c0_a if a0 + ah > 1 else arb(0))).upper())
        ds_l = arb(dLsb_db(a0, al).lower())
        ds_h = arb(dLsb_db(a0, ah).upper())
        for _xv in (ph_l, ph_h, ps_l, ps_h, dh_l, dh_h, ds_l, ds_h):
            _need(_xv.is_finite(), f"Non-finite enclosure in certify_U_ell_box_arb on [{al}, {ah}]")

        rem_hl = omt - dh_l
        rem_hh = dh_h - omt
        u1 = arb((omt * al_a - ph_l + (arb(0) if bool(arb(rem_hl.upper()) <= 0) else rem_hl * w)).upper())
        u2 = arb((omt * ah_a - ph_h + (arb(0) if bool(arb(rem_hh.upper()) <= 0) else rem_hh * w)).upper())
        _need(u1.is_finite() and u2.is_finite(), "Non-finite u1/u2 in certify_U_ell_box_arb")
        best = u1 if bool(u1 < u2) else u2
        rem_sl = omt - ds_l
        rem_sh = ds_h - omt
        u3 = arb((omt * al_a - ps_l + (arb(0) if bool(arb(rem_sl.upper()) <= 0) else rem_sl * w)).upper())
        u4 = arb((omt * ah_a - ps_h + (arb(0) if bool(arb(rem_sh.upper()) <= 0) else rem_sh * w)).upper())
        _need(u3.is_finite() and u4.is_finite(), "Non-finite u3/u4 in certify_U_ell_box_arb")
        if bool(u3 < best): best = u3
        if bool(u4 < best): best = u4

        for pl, sl in ((ph_l, dh_l), (ps_l, ds_l)):
            if not bool(sl < omt):
                continue
            for ph, sh in ((ph_h, dh_h), (ps_h, ds_h)):
                if not bool(sh > omt):
                    continue
                denom = sh - sl
                if bool(arb(denom.lower()) > 0):
                    d_int = (pl - ph + sh * w) / denom
                    _need(d_int.is_finite(), "Non-finite d_int in certify_U_ell_box_arb")
                    if bool(arb(d_int.upper()) <= 0):
                        u_k = arb((omt * al_a - pl).upper())
                    elif bool(arb(d_int.lower()) >= w):
                        u_k = arb((omt * ah_a - ph).upper())
                    else:
                        d_hi = arb(d_int.upper())
                        if bool(d_hi > w): d_hi = w
                        u_k = arb((omt * al_a - pl + (omt - sl) * d_hi).upper())
                    _need(u_k.is_finite(), "Non-finite u_k in certify_U_ell_box_arb")
                    if bool(u_k < best):
                        best = u_k
        _need(best.is_finite(), "Non-finite best in certify_U_ell_box_arb")
        return best

    best_lo = arb(0)
    ml_c = max(Q(0), min(Q(1), mu_lo))
    mh_c = max(Q(0), min(Q(1), mu_hi))
    seeds = sorted(set([Q(0), Q(1, 100), Q(1, 20), Q(1, 5), ml_c, mh_c, Q(1)]))
    for pt in seeds:
        v = arb(eval_pt_lo(pt).lower())
        _need(v.is_finite(), f"Non-finite seed eval at {pt}")
        if bool(v > best_lo):
            best_lo = v
    stack = [(seeds[i], seeds[i + 1]) for i in range(len(seeds) - 1) if seeds[i] < seeds[i + 1]]
    tol = arb(1) / (1 << 17)
    global_hi = arb(0)
    while stack:
        al, ah = stack.pop()
        hi = eval_box_hi(al, ah)
        _need(hi.is_finite(), f"Non-finite hi in certify_U_ell_box_arb on [{al}, {ah}]")
        if bool(hi <= best_lo):
            continue
        al_m = (al + ah) / 2
        vm = arb(eval_pt_lo(al_m).lower())
        _need(vm.is_finite(), f"Non-finite midpoint eval at {al_m}")
        if bool(vm > best_lo):
            best_lo = vm
        if bool(hi - best_lo <= tol) or (ah - al) <= Q(1, 1 << 20):
            if bool(hi > global_hi):
                global_hi = hi
            continue
        stack.append((al, al_m))
        stack.append((al_m, ah))
    if bool(best_lo > global_hi):
        global_hi = best_lo
    _need(global_hi.is_finite(), "Non-finite global_hi in certify_U_ell_box_arb")
    return M.arb_upper_to_q(global_hi, bits=bits)


def certify_U_b1_ell_arb(sp: dict, r_sb_hi_q: Q, tau_q: Q, B_lo: Q, B_hi: Q, bits: int = 24) -> Q:
    """Zero-float flint.arb certified rational UPPER bound on the separable 1-step beta-refined
    Lorenz functional U_b1(tau; B) uniformly over B in [B_lo, B_hi].

    Soundness relies strictly on two globally proved properties of both pieces of Phi_tilde(a, alpha):
      1. Separate (coordinatewise) convexity in a and in alpha (proved by global A_tilde > 0,
         B_tilde > 0, plus separate convexity of M_0 and Phi_SB).
      2. Supermodularity F_{a,alpha} >= 0 (proved by global C_tilde > 0, plus supermodularity of
         M_0 and Phi_SB).
    Together, (1) and (2) imply EXACT affine lower bounds on every rectangle [a0, a1] x [al, ah]
    from BOTH its lower-left corner (a0, al) and its upper-right corner (a1, ah), with ZERO
    2D joint-convexity assumption:
      Psi(a, alpha) >= Psi(a0, al) + Psi_a^+(a0, al)*(a - a0) + Psi_alpha^+(a0, al)*(alpha - al),
      Psi(a, alpha) >= Psi(a1, ah) - Psi_a^-(a1, ah)*(a1 - a) - Psi_alpha^-(a1, ah)*(ah - alpha).
    Applying these to m+(beta) = (1+beta)/2 and m-(beta) = (1-beta)/2 yields valid affine upper
    bounds A_L, A_H (and convex combinations (1-lam)*A_L + lam*A_H) on the objective over
    [b0, b1] x [al, ah] with second-order O((b1-b0)^2 + (b1-b0)*(ah-al) + (ah-al)^2) tightness.
    """
    _need(
        Q(0) <= B_lo <= B_hi <= Q(1) and Q(0) <= tau_q <= Q(1),
        f"Invalid domain for certify_U_b1_ell_arb: B=[{B_lo}, {B_hi}], tau={tau_q}",
    )
    ctx.dps = 24
    r_q = sp["r_q"]
    F_u, Lsb_or, dF_pt, dLsb_db, c_a, c0_a, eps_a = _get_u_ell_helpers(sp, r_sb_hi_q)
    w1 = M.q_to_arb((Q(1) + r_q) / 4)
    w0 = M.q_to_arb((Q(1) - r_q) / 4)
    omt_half = M.q_to_arb((Q(1) - tau_q) / 2)

    # Local per-call cache of exact point-arb enclosures at (a, alpha):
    #   (ph_lo, dha_r, dhb_r, dha_l, dhb_l, ps_lo, dsa_r, dsb_r, dsa_l, dsb_l, phi_hi)
    # where *_r are LOWER bounds on right-hand partials (used going UP-RIGHT from (a0, al))
    # and *_l are UPPER bounds on left-hand partials (used going DOWN-LEFT from (a1, ah)).
    pt_cache: dict[tuple[Q, Q], tuple[arb, ...]] = {}

    def eval_pt_all(a: Q, al: Q):
        key = (a, al)
        cached = pt_cache.get(key)
        if cached is not None:
            return cached
        ph = c_a * F_u(a, al) + c0_a * M.q_to_arb(_m0_q(a, al)) - eps_a
        ps = Lsb_or(a, al)
        ph_lo, ph_hi = arb(ph.lower()), arb(ph.upper())
        ps_lo, ps_hi = arb(ps.lower()), arb(ps.upper())
        phi_hi = ph_hi if bool(ph_hi >= ps_hi) else ps_hi
        if (a <= 0 and al >= 1) or (a >= 1 and al <= 0):
            dha_r = dhb_r = arb(0)
            dha_l = dhb_l = arb(1)
            dsa_r = dsb_r = arb(0)
            dsa_l = dsb_l = arb(1)
        else:
            dfa, dfb = dF_pt(a, al)
            dm0_r = c0_a if (a + al >= 1) else arb(0)
            dm0_l = c0_a if (a + al > 1) else arb(0)
            dha_r = arb((c_a * dfa + dm0_r).lower())
            dhb_r = arb((c_a * dfb + dm0_r).lower())
            dha_l = arb((c_a * dfa + dm0_l).upper())
            dhb_l = arb((c_a * dfb + dm0_l).upper())
            dsa = dLsb_db(al, a)
            dsb = dLsb_db(a, al)
            dsa_r, dsa_l = arb(dsa.lower()), arb(dsa.upper())
            dsb_r, dsb_l = arb(dsb.lower()), arb(dsb.upper())
        res = (ph_lo, dha_r, dhb_r, dha_l, dhb_l, ps_lo, dsa_r, dsb_r, dsa_l, dsb_l, phi_hi)
        _need(
            all(x.is_finite() for x in res),
            f"Non-finite arb enclosure in certify_U_b1_ell_arb at (a={a}, al={al})",
        )
        pt_cache[key] = res
        return res

    def _max4_upper(c00: arb, c10: arb, c01: arb, c11: arb) -> arb:
        u00, u10, u01, u11 = arb(c00.upper()), arb(c10.upper()), arb(c01.upper()), arb(c11.upper())
        m = u00 if bool(u00 >= u10) else u10
        if bool(u01 > m):
            m = u01
        if bool(u11 > m):
            m = u11
        return m

    def solve_branch(wa: arb, wb: arb) -> arb:
        def pt_lo(bv: Q, al: Q) -> arb:
            mhi, mlo = (Q(1) + bv) / 2, (Q(1) - bv) / 2
            p1_hi = eval_pt_all(mhi, al)[10]
            p2_hi = eval_pt_all(mlo, al)[10]
            val = arb((omt_half * M.q_to_arb(al) - (wa * p1_hi + wb * p2_hi)).lower())
            _need(val.is_finite(), "Non-finite pt_lo in certify_U_b1_ell_arb")
            return val

        def box_hi_2d(b0: Q, b1: Q, al: Q, ah: Q) -> arb:
            """Rigorous 2nd-order upper bound over [b0, b1] x [al, ah] via separately-convex +
            supermodular corner planes (NO 2D joint-convexity assumption)."""
            mp0, mp1 = (Q(1) + b0) / 2, (Q(1) + b1) / 2
            mm0, mm1 = (Q(1) - b1) / 2, (Q(1) - b0) / 2
            al_a, ah_a = M.q_to_arb(al), M.q_to_arb(ah)
            da_w = M.q_to_arb(ah - al)
            hdb = M.q_to_arb(b1 - b0) * HALF

            e_p0l = eval_pt_all(mp0, al)
            e_m0l = eval_pt_all(mm0, al)
            e_p1h = eval_pt_all(mp1, ah)
            e_m1h = eval_pt_all(mm1, ah)

            l1_opts = ((e_p0l[0], e_p0l[1], e_p0l[2]), (e_p0l[5], e_p0l[6], e_p0l[7]))
            l2_opts = ((e_m0l[0], e_m0l[1], e_m0l[2]), (e_m0l[5], e_m0l[6], e_m0l[7]))
            h1_opts = ((e_p1h[0], e_p1h[3], e_p1h[4]), (e_p1h[5], e_p1h[8], e_p1h[9]))
            h2_opts = ((e_m1h[0], e_m1h[3], e_m1h[4]), (e_m1h[5], e_m1h[8], e_m1h[9]))

            best = None
            left_planes = []
            for p1, ga1, gb1 in l1_opts:
                for p2, ga2, gb2 in l2_opts:
                    v00 = omt_half * al_a - (wa * p1 + wb * (p2 + ga2 * hdb))
                    v10 = omt_half * al_a - (wa * (p1 + ga1 * hdb) + wb * p2)
                    v01 = omt_half * ah_a - (wa * (p1 + gb1 * da_w) + wb * (p2 + ga2 * hdb + gb2 * da_w))
                    v11 = omt_half * ah_a - (wa * (p1 + ga1 * hdb + gb1 * da_w) + wb * (p2 + gb2 * da_w))
                    ql = omt_half - (wa * gb1 + wb * gb2)
                    pl = HALF * (wb * ga2 - wa * ga1)
                    left_planes.append((v00, v10, v01, v11, pl, ql))
                    ub = _max4_upper(v00, v10, v01, v11)
                    if best is None or bool(ub < best):
                        best = ub

            right_planes = []
            for p1, ga1, gb1 in h1_opts:
                for p2, ga2, gb2 in h2_opts:
                    u00 = omt_half * al_a - (wa * (p1 - ga1 * hdb - gb1 * da_w) + wb * (p2 - gb2 * da_w))
                    u10 = omt_half * al_a - (wa * (p1 - gb1 * da_w) + wb * (p2 - ga2 * hdb - gb2 * da_w))
                    u01 = omt_half * ah_a - (wa * (p1 - ga1 * hdb) + wb * p2)
                    u11 = omt_half * ah_a - (wa * p1 + wb * (p2 - ga2 * hdb))
                    qh = omt_half - (wa * gb1 + wb * gb2)
                    ph = HALF * (wb * ga2 - wa * ga1)
                    right_planes.append((u00, u10, u01, u11, ph, qh))
                    ub = _max4_upper(u00, u10, u01, u11)
                    if bool(ub < best):
                        best = ub

            # Convex combinations (1-lam)*A_L + lam*A_H (exact point arb lam in (0, 1))
            for v00, v10, v01, v11, pl, ql in left_planes:
                for u00, u10, u01, u11, ph, qh in right_planes:
                    # Cancel alpha-slope when ql > 0 > qh
                    if bool(arb(ql.lower()) > 0) and bool(arb(qh.upper()) < 0):
                        lam = arb((ql / (ql - qh)).mid())
                        if bool(lam > 0) and bool(lam < 1):
                            oml = arb(1) - lam
                            ub = _max4_upper(
                                oml * v00 + lam * u00,
                                oml * v10 + lam * u10,
                                oml * v01 + lam * u01,
                                oml * v11 + lam * u11,
                            )
                            if bool(ub < best):
                                best = ub
                    # Cancel beta-slope when pl and ph have opposite signs
                    if (bool(arb(pl.lower()) > 0) and bool(arb(ph.upper()) < 0)) or (
                        bool(arb(pl.upper()) < 0) and bool(arb(ph.lower()) > 0)
                    ):
                        lam = arb((pl / (pl - ph)).mid())
                        if bool(lam > 0) and bool(lam < 1):
                            oml = arb(1) - lam
                            ub = _max4_upper(
                                oml * v00 + lam * u00,
                                oml * v10 + lam * u10,
                                oml * v01 + lam * u01,
                                oml * v11 + lam * u11,
                            )
                            if bool(ub < best):
                                best = ub

            _need(best is not None and best.is_finite(), "Non-finite box_hi_2d in certify_U_b1_ell_arb")
            return best

        ml0_g, mh1_g = (Q(1) - B_hi) / 2, (Q(1) + B_hi) / 2
        seeds = sorted(set([Q(0), Q(1, 200), Q(1, 50), Q(1, 20), Q(1, 5), ml0_g, mh1_g, Q(1)]))
        best_lo = arb(0)
        b_seeds = (B_lo, (B_lo + B_hi) / 2, B_hi) if B_lo < B_hi else (B_lo,)
        for pt in seeds:
            for b_try in b_seeds:
                v = pt_lo(b_try, pt)
                if bool(v > best_lo):
                    best_lo = v

        # Fast 1D coordinate-ascent seed at B_lo and B_hi so best_lo starts near the true max
        for b_end in ((B_lo, B_hi) if B_lo < B_hi else (B_lo,)):
            best_al = Q(0)
            best_v = arb(-1)
            for pt in seeds:
                v = pt_lo(b_end, pt)
                if bool(v > best_v):
                    best_v, best_al = v, pt
            idx_s = seeds.index(best_al)
            s_l = seeds[max(0, idx_s - 1)]
            s_h = seeds[min(len(seeds) - 1, idx_s + 1)]
            for _ in range(8):
                if s_h - s_l <= Q(1, 1 << 16):
                    break
                m1 = (2 * s_l + s_h) / 3
                m2 = (s_l + 2 * s_h) / 3
                v1 = pt_lo(b_end, m1)
                v2 = pt_lo(b_end, m2)
                if bool(v1 > best_lo):
                    best_lo = v1
                if bool(v2 > best_lo):
                    best_lo = v2
                if bool(v1 >= v2):
                    s_h = m2
                else:
                    s_l = m1

        stack = [(B_lo, B_hi, seeds[i], seeds[i + 1]) for i in range(len(seeds) - 1) if seeds[i] < seeds[i + 1]]
        tol = arb(1) / (1 << 17)
        g_hi = arb(0)
        while stack:
            b0, b1, al, ah = stack.pop()
            hi = box_hi_2d(b0, b1, al, ah)
            if bool(hi <= best_lo):
                continue
            bm, alm = (b0 + b1) / 2, (al + ah) / 2
            vm = pt_lo(bm, alm)
            if bool(vm > best_lo):
                best_lo = vm
            if b0 < b1:
                v_l = pt_lo(b0, alm)
                v_r = pt_lo(b1, alm)
                if bool(v_l > best_lo):
                    best_lo = v_l
                if bool(v_r > best_lo):
                    best_lo = v_r
            if bool(hi <= best_lo):
                continue
            can_split_b = (b1 - b0) > Q(1, 1 << 11)
            can_split_al = (ah - al) > Q(1, 1 << 13)
            if bool(hi - best_lo <= tol) or (not can_split_b and not can_split_al):
                if bool(hi > g_hi):
                    g_hi = hi
                continue
            if can_split_b and (not can_split_al or (b1 - b0) >= (ah - al)):
                stack.append((b0, bm, al, ah))
                stack.append((bm, b1, al, ah))
            else:
                stack.append((b0, b1, al, alm))
                stack.append((b0, b1, alm, ah))
        return best_lo if bool(best_lo > g_hi) else g_hi

    tot = solve_branch(w1, w0) + solve_branch(w0, w1)
    return M.arb_upper_to_q(tot, bits=bits)


# ---------------------------------------------------------------------------
# Certificate verification & end-to-end anchor certification
# ---------------------------------------------------------------------------

def verify_ell_cert_json(cert_path: Path, *, require_done: bool = True) -> bool:
    """Verify anchor metadata, exact rational cutoffs, dictator corner, global 2D factored
    Hessian on R^2, and recorded 4D slab coverage summary.

    NOTE: This validates the recorded offline 4D slab summary and re-verifies all 0D/2D
    analytic & quadtree prerequisites in zero-float flint.arb; it does NOT replay the
    offline 4D [0, 1]^4 branch-and-bound boxes (use certify_ell_anchor /
    certify_q9.py --recertify-anchors for full 4D replay).
    """
    cert = json.loads(cert_path.read_text())
    _need(isinstance(cert, dict), f"Anchor JSON must be a dict: {cert_path}")
    _need(cert.get("type") == "ell_exp", f"Expected type=ell_exp, got {cert.get('type')}")
    if require_done:
        _need(cert.get("done") is True, f"Anchor JSON top-level done is not True: {cert.get('done')!r}")
    sp = parse_ell_spec(cert.get("spec"))
    a_cut, r_sb_hi_q, dict_margin_lo, hess_info = verify_ell_cutoffs(sp)

    params = cert.get("params")
    _need(isinstance(params, dict), "Missing or invalid params dict in anchor JSON")
    _need(_q_exact(params.get("r"), "params.r") == sp["r_q"], "params.r != spec.r")
    a_cut_stored = _q_exact(params.get("a_cut"), "params.a_cut")
    _need(Q(0) < a_cut_stored <= a_cut, f"Stored a_cut={a_cut_stored} outside (0, {a_cut}]")
    r_sb_stored = _q_exact(params.get("r_sb_hi"), "params.r_sb_hi")
    _need(r_sb_stored == r_sb_hi_q and r_sb_stored < Q(1), f"Stored r_sb_hi={r_sb_stored} != verified {r_sb_hi_q}")
    dm_p = params.get("dict_margin")
    _need(
        isinstance(dm_p, (int, float)) and not isinstance(dm_p, bool) and math.isfinite(dm_p)
        and dm_p > 0 and abs(dm_p - dict_margin_lo) <= 1e-12 * max(1.0, abs(dict_margin_lo)),
        f"Stored params.dict_margin={dm_p!r} != verified {dict_margin_lo!r}",
    )
    gh = params.get("global_hess")
    _need(isinstance(gh, dict), "Missing params.global_hess in anchor JSON")
    _need(
        _is_exact_int(gh.get("nodes")) and gh["nodes"] == hess_info["nodes"],
        f"Stored params.global_hess.nodes={gh.get('nodes')!r} != verified {hess_info['nodes']}",
    )
    for k_gh in ("R0", "U0", "V0"):
        _need(
            _q_exact(gh.get(k_gh), f"params.global_hess.{k_gh}") == _q_exact(hess_info[k_gh], f"hess_info.{k_gh}"),
            f"Stored params.global_hess.{k_gh}={gh.get(k_gh)!r} != verified {hess_info[k_gh]!r}",
        )
    md_gh = gh.get("min_det_lo")
    _need(
        isinstance(md_gh, (int, float)) and not isinstance(md_gh, bool) and math.isfinite(md_gh)
        and md_gh > 0 and abs(md_gh - hess_info["min_det_lo"]) <= 1e-12 * max(1.0, abs(hess_info["min_det_lo"])),
        f"Stored params.global_hess.min_det_lo={md_gh!r} != verified {hess_info['min_det_lo']!r}",
    )
    if "certifier_sha256" in cert:
        csh = cert["certifier_sha256"]
        _need(
            isinstance(csh, str) and len(csh) == 64 and all(ch in "0123456789abcdef" for ch in csh),
            f"Invalid certifier_sha256 metadata: {csh!r}",
        )

    slabs_all = cert.get("slabs")
    _need(isinstance(slabs_all, list) and len(slabs_all) > 0, "Missing or empty slabs list")
    sum_proc = 0
    for idx_s, s in enumerate(slabs_all):
        _need(isinstance(s, dict), f"Slab {idx_s} is not a dict")
        _need(s.get("sign_k") in (-1, +1) and _is_exact_int(s.get("sign_k")), f"Slab {idx_s} bad sign_k: {s.get('sign_k')!r}")
        _need(s.get("done") is True and _is_exact_int(s.get("left")) and s["left"] == 0, f"Slab {idx_s} incomplete")
        _need(_is_exact_int(s.get("proc")) and s["proc"] > 0, f"Slab {idx_s} non-positive proc: {s.get('proc')!r}")
        a_lo_s = _q_exact(s.get("a_lo"), f"slabs[{idx_s}].a_lo")
        a_hi_s = _q_exact(s.get("a_hi"), f"slabs[{idx_s}].a_hi")
        _need(Q(0) < a_lo_s < a_hi_s <= Q(1, 2), f"Slab {idx_s} invalid interval [{a_lo_s}, {a_hi_s}]")
        sum_proc += s["proc"]

    _need(
        _is_exact_int(cert.get("total_left")) and cert["total_left"] == 0,
        f"Top-level total_left != 0: {cert.get('total_left')!r}",
    )
    _need(
        _is_exact_int(cert.get("total_proc")) and cert["total_proc"] == sum_proc and sum_proc > 0,
        f"Top-level total_proc={cert.get('total_proc')!r} != sum(slab.proc)={sum_proc}",
    )

    for sk in (-1, +1):
        slabs = sorted([s for s in slabs_all if s["sign_k"] == sk], key=lambda s: _q_exact(s["a_lo"]))
        _need(len(slabs) > 0, f"No slabs recorded for sign_k={sk}")
        _need(_q_exact(slabs[0]["a_lo"]) <= a_cut, f"sign_k={sk}: gap below first slab {slabs[0]['a_lo']} > {a_cut}")
        _need(_q_exact(slabs[-1]["a_hi"]) == Q(1, 2), f"sign_k={sk}: top slab {slabs[-1]['a_hi']} != 1/2")
        for i in range(len(slabs) - 1):
            _need(
                _q_exact(slabs[i]["a_hi"]) == _q_exact(slabs[i + 1]["a_lo"]),
                f"sign_k={sk} gap between slab {i} and {i+1}",
            )
    return True


def certify_ell_anchor(
    spec: dict,
    cert_path: Path,
    n_workers: int = 32,
    max_wall_slab: float = 0.0,
    max_bisect_depth: int = 6,
    pool=None,
):
    t_all = time.time()
    sp = parse_ell_spec(spec)
    cutoffs = verify_ell_cutoffs(sp)
    a_cut, r_sb_hi_q, d_marg, hess_info = cutoffs
    print(
        f"ELL_EXP CUTOFFS + GLOBAL 2D HESSIAN VERIFIED (r={sp['r_q']}): a_cut={a_cut}, "
        f"r_sb_hi={r_sb_hi_q}, dict_margin={d_marg:.2e}, 2D_hess={hess_info}",
        flush=True,
    )

    cuts_neg = [
        a_cut, Q(1, 16384), Q(1, 8192), Q(1, 4096), Q(1, 2048), Q(1, 1024),
        Q(1, 512), Q(1, 256), Q(1, 128), Q(1, 64), Q(3, 128), Q(1, 32),
        Q(3, 64), Q(1, 16), Q(3, 32), Q(1, 8), Q(5, 32), Q(3, 16), Q(1, 4), Q(5, 16), Q(3, 8), Q(1, 2),
    ]
    cuts_neg = sorted(set(c for c in cuts_neg if c >= a_cut))
    if cuts_neg[0] > a_cut:
        cuts_neg = [a_cut] + cuts_neg
    cuts_pos = [a_cut, Q(1, 1024), Q(1, 256), Q(1, 64), Q(1, 16), Q(1, 4), Q(1, 2)]
    cuts_pos = sorted(set(c for c in cuts_pos if c >= a_cut))
    if cuts_pos[0] > a_cut:
        cuts_pos = [a_cut] + cuts_pos

    schedule = [(-1, cuts_neg[i], cuts_neg[i + 1]) for i in range(len(cuts_neg) - 1)] + [
        (+1, cuts_pos[i], cuts_pos[i + 1]) for i in range(len(cuts_pos) - 1)
    ]

    own_pool = pool is None
    if own_pool:
        pool = mp.Pool(processes=n_workers)
    slabs = []

    def _run_slab_rec(sign_k: int, a_lo: Q, a_hi: Q, depth: int = 0):
        res = certify_ell_slab(
            spec, sign_k, a_lo, a_hi, n_workers=n_workers, max_wall=max_wall_slab,
            pool=pool, cutoffs=cutoffs,
        )
        if res["done"] or depth >= max_bisect_depth:
            slabs.append(res)
            tag = "  " * depth + ("Slab" if depth == 0 else f"Sub{depth}-slab")
            print(
                f"  {tag} sign_k={sign_k:+d} [{a_lo}, {a_hi}]: done={res['done']} rnd={res['rounds']} "
                f"proc={res['proc']} t2={res['t2']} cone={res['cone']} lip={res['lip']} "
                f"sb={res['sb']}+{res['sb_pre']} left={res['left']} ({res['wall_sec']}s)", flush=True,
            )
        else:
            am = (a_lo + a_hi) / 2
            print(f"  {'  '*depth}Bisecting incomplete slab sign_k={sign_k:+d} [{a_lo}, {a_hi}] (left={res['left']}) at {am}...", flush=True)
            _run_slab_rec(sign_k, a_lo, am, depth + 1)
            _run_slab_rec(sign_k, am, a_hi, depth + 1)

    try:
        for sign_k, a_lo, a_hi in schedule:
            if a_lo >= a_hi:
                continue
            _run_slab_rec(sign_k, a_lo, a_hi, 0)
    finally:
        if own_pool:
            pool.close()
            pool.join()

    cert = {
        "done": False,
        "type": "ell_exp",
        "certifier_sha256": hashlib.sha256(Path(__file__).resolve().read_bytes()).hexdigest(),
        "spec": spec,
        "params": {
            "r": str(sp["r_q"]), "a_cut": str(a_cut), "r_sb_hi": str(r_sb_hi_q),
            "dict_margin": d_marg, "global_hess": hess_info,
        },
        "total_proc": sum(s["proc"] for s in slabs),
        "total_left": sum(s["left"] for s in slabs),
        "total_wall_sec": round(time.time() - t_all, 2),
        "slabs": slabs,
    }
    cert_path.write_text(json.dumps(cert, indent=2) + "\n")
    try:
        cert["done"] = verify_ell_cert_json(cert_path, require_done=False)
    except (AssertionError, ArithmeticError) as e:
        print(f"VERIFICATION FAILED: {e}", flush=True)
        cert["done"] = False
    cert_path.write_text(json.dumps(cert, indent=2) + "\n")
    print(
        f"ANCHOR DONE ({cert_path.name}) in {cert['total_wall_sec']}s: "
        f"proc={cert['total_proc']}, left={cert['total_left']}, VERIFIED={cert['done']}",
        flush=True,
    )
    return cert


if __name__ == "__main__":
    if len(sys.argv) >= 3 and sys.argv[1] == "--verify":
        p = Path(sys.argv[2]).resolve()
        ok = verify_ell_cert_json(p)
        print(f"ELL_EXP METADATA + CUTOFFS + 2D HESSIAN VERIFIED ({p.name}): {ok}")
    elif len(sys.argv) >= 4 and sys.argv[1] == "--certify-spec":
        spec = json.loads(Path(sys.argv[2]).resolve().read_text())
        cert_path = Path(sys.argv[3]).resolve()
        n_w = int(sys.argv[4]) if len(sys.argv) >= 5 else 32
        max_w = float(sys.argv[5]) if len(sys.argv) >= 6 else 0.0
        certify_ell_anchor(spec, cert_path, n_workers=n_w, max_wall_slab=max_w)
    elif len(sys.argv) >= 2 and sys.argv[1] == "--test-r062":
        # Benchmark production test on r = 0.62 ell_exp anchor!
        # r1 = cos(2*pi*((1-0.62)/4 - 0.0002)/0.82) = 0.74759... let's pick exact rational r1 slightly above!
        # Wait: arccos(r1)/(2*pi) * 0.82 < (1-0.62)/4 = 0.095 => arccos(r1) < 2*pi*0.095/0.82 = 0.727928 => cos = 0.74655
        spec_62 = {
            "r": "31/50",
            "c": "22/25",
            "r0": "13/20",
            "r1": "3899/5000",
            "au": "2",
            "av": "7/20",
            "d": "2/25",
            "eps": "1/20000",
        }
        cert_p = BUNDLE_DIR / "phi_ell_cert_r062.json"
        certify_ell_anchor(spec_62, cert_p, n_workers=56, max_wall_slab=120.0)
        sp = parse_ell_spec(spec_62)
        _, r_sb_hi_q, _, _ = verify_ell_cutoffs(sp)
        t_u = time.time()
        u90 = certify_U_ell_box_arb(sp, r_sb_hi_q, Q(90, 100), Q(40, 100), Q(40, 100))
        ub1 = certify_U_b1_ell_arb(sp, r_sb_hi_q, Q(94, 100), Q(20, 100), Q(20, 100))
        print(
            f"Certified zero-float arb U_ell(0.90, 0.40) <= {float(u90):.6f} | "
            f"U_b1_ell(0.94, B=0.20) <= {float(ub1):.6f} ({time.time()-t_u:.2f}s)",
            flush=True,
        )
    else:
        print("Usage: --test-r062 | --certify-spec <spec.json> <cert.json> [workers] [max_wall] | --verify <cert.json>")
