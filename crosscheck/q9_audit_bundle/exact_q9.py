# Copyright 2026 Google LLC
# Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
"""Standalone ZERO-FLOAT exact rational + flint.arb verifier for Conjecture 1.4 at q = 9.

Spline-free exact architecture (zero unproved lemmas, zero Hellinger, zero external q<=8 deps, zero float casts):
  - Rows 0..96:    Active non-Hellinger base rows of exact_stein97.py (evaluated at q = 9);
                   biased/balanced Hellinger rows (38, 39, 67), banked q=7 (68), and unused/unproved
                   affine Khintchine rows (69..75) are permanently disabled and hard-forbidden,
  - Row 97:        Permanently disabled and hard-forbidden (formerly banked Q8 stability row; zero active leaves),
  - Row 98:        Exact box-uniform W_1(d) spectral row on b^2 certified in flint.arb by exact_fourier_w1d.py,
  - Rows 99..102:  Exact Borell sqrt-RHC rows (q_r = 1/2) handled natively via supporting rational tangents,
  - Rows 103..114: Exact Bonami-Beckner complement HC (1-b, v1/v2) + f1/f2 HC rows,
  - Row 115:       Exact W_1(d) spectral tilt on b^2 - r0^2 * d * b (valid for all r in [0, r0]),
  - Row 116:       Exact W_1(d) spectral tilt on d * b (valid for all r in [0, r0]),
  - Row 117:       Exact Fourier-Khintchine Y^4 cap: E[Y^4 - 3(vl+vh)Y^2] <= -3*vl*vh - d0_min,
  - Rows 118..132: Exact coupled (W_1(d), E[Y^4]) rows across 5 slopes (2/5, 4/5, 7/5, 11/5, 7/2)
                   substituted into (b^2 - r0^2*db, b^2, d*b), certified by exact_fourier_w1d.py,
  - Eaton-Pinelis: Exact cubic Rademacher tail bounds E[(|Y| - t)_+^3] <= E[(|Z| - t)_+^3]
                   (Pinelis 1994 Thm 2.5 / Eaton 1970), verified with ZERO relaxation by pre-splitting
                   [0, K] at all active thresholds 0 < t_1 < ... < t_m < K and folding exact cubics
                   into each segment and into the unbounded Y >= K tail,
  - Active Lorenz: Exact box-uniform U_tilde / separable 1-step U_b1 upper bounds certified in zero-float
                   flint.arb against verified closed-form elliptic-cone Gaussian (+ M0) subsolutions
                   (certify_phi_ell_global.py, type "ell_exp").

Zero float casts occur anywhere inside the verification path. All bundle paths resolve relative to Path(__file__).
"""

from __future__ import annotations

if not __debug__:
    raise SystemExit("REFUSED: exact q=9 verification requires nonoptimized Python (no -O)")

import json
import sys
import time
from fractions import Fraction as Q
from functools import lru_cache
from math import isqrt, lcm
from pathlib import Path

from flint import arb, ctx

BASE_DIR = Path(__file__).resolve().parent
Q8_MODS = BASE_DIR / "base_modules"
for _p in (str(BASE_DIR), str(Q8_MODS)):
    if _p not in sys.path:
        sys.path.insert(0, _p)

import accelerate_exact as ACC
ACC.install()
import bnb_gmp_loader as BNB_GMP
import exact_coupled as C
import exact_fourier_w1d as W1D
import exact_refined as REF
import exact_stein97 as S97
import island_exclusion as ISL
import certify_phi_ell_global as CPE
import certify_phi_subsolution as M
from exact_biased import bern_pad, powupper, sqrtlo
from exact_coupled import F, P, variable

N_FIXED_LAM = 133
FORBIDDEN_ROWS = (38, 39, 67, 68, 69, 70, 71, 72, 73, 74, 75, 97)
LEGAL_EXCLUSIONS = (
    "w1_range", "source_parseval", "island_khintchine",
    "refined", "stein97", "fourier_w1d",
)


def _q_exact(x, name: str = "value") -> Q:
    """Parse exact rational from str, int, or Fraction; strictly reject floats and bools."""
    if isinstance(x, bool) or not isinstance(x, (str, int, Q)):
        raise ArithmeticError(
            f"Expected exact rational (str, int, Fraction) for {name}, got {type(x).__name__}: {x!r}"
        )
    return x if isinstance(x, Q) else Q(x)


def _pair_exact(seq, name: str) -> tuple[Q, Q]:
    if not isinstance(seq, (list, tuple)) or len(seq) != 2:
        raise ArithmeticError(f"Expected 2-element exact rational interval for {name}, got {seq!r}")
    return _q_exact(seq[0], f"{name}[0]"), _q_exact(seq[1], f"{name}[1]")


def _reject_json_float(s: str):
    raise ArithmeticError(f"Raw JSON float rejected in exact_q9: {s!r}")

# Optional C/GMP pure-integer BnB backend switch (default: C/GMP with automatic pure-Python fallback;
# set to False via set_bnb_backend("reference") for strict pure-Python reference verification).
USE_GMP_BNB: bool = True

# Read-only pre-fork caches populated strictly from first-principles flint.arb computations
# within the same verification process (never loaded from external cache files).
_PREVERIFIED_ELL_ANCHORS: dict[str, tuple[dict, Q]] = {}
_PRECOMPUTED_LORENZ: dict[tuple[str, str, str, str, str, str], Q] = {}


def set_bnb_backend(mode: str) -> str:
    """Select BnB backend: 'gmp' (optional C/GMP for not-has_rad with auto Python fallback)
    or 'reference' (strict pure-Python exact_q9 reference kernel)."""
    global USE_GMP_BNB
    if mode == "reference":
        USE_GMP_BNB = False
        return "reference (pure Python)"
    if mode == "gmp":
        lib = BNB_GMP.load_bnb_gmp()
        USE_GMP_BNB = (lib is not None)
        if USE_GMP_BNB:
            return f"gmp ({BNB_GMP.gmp_status()})"
        return f"reference fallback ({BNB_GMP.gmp_status()})"
    raise ValueError(f"Unknown BnB backend mode: {mode!r}")


# ---------------------------------------------------------------------------
# 1. Exact rational lower power enclosure (for concave mu^e, e in (0, 1))
# ---------------------------------------------------------------------------

@lru_cache(None)
def rootpower_lo(mu: Q, j: int, res: int = 256, bits: int = 48) -> Q:
    """Exact rational LOWER bound z <= mu^(j/res) for mu in [0, 1], 0 <= j <= res."""
    mu = Q(mu)
    if not (0 <= mu <= 1) or not (0 <= j <= res):
        raise ArithmeticError("rootpower_lo parameters out of range")
    if j == 0:
        return Q(1)
    if mu == 0:
        return Q(0)
    if mu == 1:
        return Q(1)
    if j == res:
        return mu
    N = mu.numerator ** j
    D = mu.denominator ** j
    target = N << (bits * res)
    lo, hi = 0, 1 << bits
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if (mid ** res) * D <= target:
            lo = mid
        else:
            hi = mid
    z = Q(lo, 1 << bits)
    if z ** res > mu ** j:
        raise ArithmeticError("rational lower power enclosure failed")
    return z


@lru_cache(None)
def powlower_arb(mu: Q, e: Q, bits: int = 28) -> Q:
    """Zero-float flint.arb exact rational LOWER bound z <= mu^e for mu in [0, 1], e > 0."""
    mu, e = Q(mu), Q(e)
    if not (0 <= mu <= 1) or e <= 0:
        raise ArithmeticError(f"powlower_arb invalid args: mu={mu}, e={e}")
    if mu == 0:
        return Q(0)
    if mu == 1:
        return Q(1)
    old_dps = ctx.dps
    ctx.dps = 40
    try:
        val = M.q_to_arb(mu) ** M.q_to_arb(e)
        if not val.is_finite():
            raise ArithmeticError(f"Non-finite arb value in powlower_arb: {val}")
        val_lo = arb(val.lower())
        if bool(val_lo <= 0):
            return Q(0)
        return _arb_lower_to_q_safe(val_lo, bits=bits)
    finally:
        ctx.dps = old_dps


@lru_cache(None)
def powupper_arb(mu: Q, e: Q, bits: int = 28) -> Q:
    """Zero-float flint.arb exact rational UPPER bound z >= mu^e for mu in [0, 1], e > 0."""
    mu, e = Q(mu), Q(e)
    if not (0 <= mu <= 1) or e <= 0:
        raise ArithmeticError(f"powupper_arb invalid args: mu={mu}, e={e}")
    if mu == 0:
        return Q(0)
    if mu == 1:
        return Q(1)
    old_dps = ctx.dps
    ctx.dps = 40
    try:
        val = M.q_to_arb(mu) ** M.q_to_arb(e)
        if not val.is_finite():
            raise ArithmeticError(f"Non-finite arb value in powupper_arb: {val}")
        return _arb_upper_to_q_safe(val, bits=bits)
    finally:
        ctx.dps = old_dps


def powlower(mu: Q, e: Q, res: int = 256) -> Q:
    """Zero-float flint.arb exact rational LOWER bound on mu^e (1000x tighter than res=256)."""
    return powlower_arb(mu, e, bits=28)


def powupper(mu: Q, e: Q, res: int = 256) -> Q:
    """Zero-float flint.arb exact rational UPPER bound on mu^e (1000x tighter than res=256)."""
    return powupper_arb(mu, e, bits=28)


# ---------------------------------------------------------------------------
# 2. Zero-float flint.arb Eaton-Pinelis cubic Rademacher tail bound
# ---------------------------------------------------------------------------

@lru_cache(None)
def ep3_rhs_arb(t_s: str, vh_s: str, bits: int = 28) -> Q:
    """Exact zero-float flint.arb certified rational UPPER bound on
        E[(|Z| - t)_+^3] = 2 * V^(3/2) * ((u^2 + 2)*phi(u) - u*(u^2 + 3)*Phi(-u)),
    where u = t / sqrt(V) and Z ~ N(0, V), evaluated at V = vh (increasing in V >= 0).
    By Eaton (1970) / Pinelis (1994, Thm 2.5), E[(|Y| - t)_+^3] <= E[(|Z| - t)_+^3]
    for every Rademacher sum Y = sum a_i x_i with sum a_i^2 = V <= vh.
    """
    t_q, vh_q = Q(t_s), Q(vh_s)
    if t_q <= 0 or vh_q < 0:
        raise ArithmeticError(f"Invalid Eaton-Pinelis parameters: t={t_q}, vh={vh_q}")
    if vh_q == 0:
        return Q(0)
    old_dps = ctx.dps
    ctx.dps = 50
    try:
        t_a = M.q_to_arb(t_q)
        vh_a = M.q_to_arb(vh_q)
        sv = vh_a.sqrt()
        u = t_a / sv
        u2 = u * u
        phi_u = (-u2 / 2).exp() / (arb(2) * arb.pi()).sqrt()
        Phi_neg_u = (u / arb(2).sqrt()).erfc() / 2
        tail_int = (u2 + 2) * phi_u - u * (u2 + 3) * Phi_neg_u
        val = 2 * vh_a * sv * tail_int
        if not val.is_finite():
            raise ArithmeticError(f"Non-finite arb value in ep3_rhs_arb: {val}")
        if bool(arb(val.upper()) <= 0):
            return Q(0)
        return _arb_upper_to_q_safe(val, bits=bits)
    finally:
        ctx.dps = old_dps


# ---------------------------------------------------------------------------
# 2b. Zero-float flint.arb exact even-degree spectral cap W_even(f_0)
# ---------------------------------------------------------------------------

@lru_cache(None)
def weven_rhs_arb(bl_s: str, bh_s: str, vl_s: str, vh_s: str, sigma_s: str, s_s: str, bits: int = 28) -> Q:
    """Exact zero-float flint.arb certified rational UPPER bound on
        W_even(f_0) = sum_{|S|>=2 even} f_0_hat(S)^2 = E[(f_0^even)^2]
    uniformly over all balanced Boolean f with B in [bl, bh] and V in [vl, vh].

    4-line analytic proof:
      1. For f_0 in {-1, 0, +1}, I := (f_0^even)^2 in {0, 1/4, 1} satisfies I + |f_0^odd| <= 1
         across all 9 pairs (f_0(x'), f_0(-x')), giving E[I |Y|] <= E[|Y|] - V.
      2. For all u >= 0, 1 - e^{-u^2/2} <= u/2 (trivial for u>=2; 1-e^{-x}<=x on [0,1];
         strict convexity on [1,2] with min (u_*-1)^2/(2 u_*) > 0), hence for every sigma > 0
         and I in [0, 1]: I <= I*|Y|/(2*sigma) + e^{-Y^2/(2*sigma^2)}.
      3. By Hubbard-Stratonovich and cos(x) <= e^{-x^2/2} on [0, pi/2] (tan x >= x):
         E[e^{-Y^2/(2*sigma^2)}] <= sigma/sqrt(sigma^2 + vl) + 2*Phi(-pi*sigma/(2*bh)).
      4. By the 5-line Gaussian-smoothed Fourier Khintchine theorem (exact_fourier_w1d.py),
         E[|Y|] <= alpha_max * sqrt(V) with alpha_max = sqrt(2/pi) + A_free(d, s) + d^2*M_free(d, s)
         at d = bh / sqrt(vl), and E[|Y|] - V <= max_{V in [vl, vh]} (alpha_max*sqrt(V) - V).
    """
    bl, bh = Q(bl_s), Q(bh_s)
    vl, vh = Q(vl_s), Q(vh_s)
    sigma_q, s_q = Q(sigma_s), Q(s_s)
    if not (0 <= bl <= bh <= Q(1) and 0 <= vl <= vh <= Q(1) and sigma_q > 0 and s_q > 0):
        raise ArithmeticError(f"Invalid weven_rhs_arb args: B=({bl},{bh}), V=({vl},{vh}), sigma={sigma_q}, s={s_q}")
    triv = Q(1) - bl - vl
    if triv <= 0:
        return Q(0)
    if vl == 0:
        return triv
    old_prec = ctx.prec
    ctx.prec = max(old_prec, 96)
    try:
        vl_a = W1D.q_to_arb(vl)
        vh_a = W1D.q_to_arb(vh)
        bh_a = W1D.q_to_arb(bh)
        sig_a = W1D.q_to_arb(sigma_q)
        s_a = W1D.q_to_arb(s_q)
        if bh == 0:
            alpha_a = W1D.A0_A
            tail_a = arb(0)
        else:
            d_max = arb((bh_a / vl_a.sqrt()).upper())
            if bool(d_max >= arb(9) / 10):
                alpha_a = arb(1)
            else:
                A_f = W1D.A_free_arb(d_max, s_a)
                M_f = W1D.M_free_arb(d_max, s_a)
                alpha_a = arb((W1D.A0_A + A_f + d_max * d_max * M_f).upper())
                if bool(alpha_a > 1):
                    alpha_a = arb(1)
            arg = arb((-(W1D.HALF_PI_A * sig_a / bh_a)).upper())
            tail_a = arb((2 * M.arb_Phi(arg)).upper())
            if bool(tail_a < 0):
                tail_a = arb(0)

        v_star = (alpha_a * alpha_a) / 4
        if bool(arb(vl_a.lower()) >= arb(v_star.upper())):
            g_max = alpha_a * vl_a.sqrt() - vl_a
        elif bool(arb(vh_a.upper()) <= arb(v_star.lower())):
            g_max = alpha_a * vh_a.sqrt() - vh_a
        else:
            g_max = v_star
        if bool(arb(g_max.upper()) <= 0):
            g_max = arb(0)

        bound_a = g_max / (2 * sig_a) + sig_a / (sig_a * sig_a + vl_a).sqrt() + tail_a
        if not bound_a.is_finite():
            raise ArithmeticError(f"Non-finite arb value in weven_rhs_arb: {bound_a}")
        if bool(arb(bound_a.upper()) <= 0):
            return Q(0)
        ub_q = _arb_upper_to_q_safe(bound_a, bits=bits)
        return ub_q if ub_q < triv else triv
    finally:
        ctx.prec = old_prec


# ---------------------------------------------------------------------------
# 2c. Zero-float flint.arb low-beta cuts: exp(-g*y^2) and linear erf(beta*y)
# ---------------------------------------------------------------------------

def _arb_upper_to_q_safe(x: arb, bits: int = 32) -> Q:
    """Strict zero-float rational UPPER bound q >= x using dyadic outward rounding."""
    if not x.is_finite():
        raise ArithmeticError(f"Non-finite arb value in _arb_upper_to_q_safe: {x}")
    u = arb(x.upper())
    scale = 1 << bits
    m, e = (u * arb(scale)).ceil().mid().man_exp()
    mi, ei = int(m), int(e)
    n = (mi << ei) if ei >= 0 else ((mi >> (-ei)) + 1)
    while not bool(arb(n) / arb(scale) >= u):
        n += 1
    while bool(arb(n - 1) / arb(scale) >= u):
        n -= 1
    out = Q(n, scale)
    if not bool(M.q_to_arb(out) >= u):
        raise ArithmeticError("Rational upper bound check failed")
    return out


def _arb_lower_to_q_safe(x: arb, bits: int = 32) -> Q:
    """Strict zero-float rational LOWER bound q <= x using dyadic outward rounding."""
    if not x.is_finite():
        raise ArithmeticError(f"Non-finite arb value in _arb_lower_to_q_safe: {x}")
    lo = arb(x.lower())
    scale = 1 << bits
    m, e = (lo * arb(scale)).floor().mid().man_exp()
    mi, ei = int(m), int(e)
    n = (mi << ei) if ei >= 0 else ((mi >> (-ei)) - 1)
    while not bool(arb(n) / arb(scale) <= lo):
        n -= 1
    while bool(arb(n + 1) / arb(scale) <= lo):
        n += 1
    out = Q(n, scale)
    if not bool(M.q_to_arb(out) <= lo):
        raise ArithmeticError("Rational lower bound check failed")
    return out


def _arb_mid_to_q(x: arb, bits: int = 16) -> Q:
    """Zero-float dyadic midpoint rational approximation (used only when exact arb error is absorbed)."""
    if not x.is_finite():
        raise ArithmeticError(f"Non-finite arb value in _arb_mid_to_q: {x}")
    scale = 1 << bits
    m, e = (x.mid() * arb(scale)).floor().mid().man_exp()
    mi, ei = int(m), int(e)
    n = (mi << ei) if ei >= 0 else (mi >> (-ei))
    return Q(n, scale)


@lru_cache(None)
def exp_gy2_bounds_arb(g_s: str, alpha_s: str, vl_s: str, vh_s: str, bits: int = 32) -> tuple[Q, Q]:
    """Exact zero-float flint.arb certified two-sided rational bounds (lb_q, ub_q) on
        E[exp(-g * Y^2)]
    for Y = sum a_j z_j with sum a_j^2 = v in [vl, vh] and max_j |a_j| <= alpha.
    Includes exact alpha == 0 Gaussian-limit / Y == 0 branch."""
    g_q, alpha_q, vl_q, vh_q = Q(g_s), Q(alpha_s), Q(vl_s), Q(vh_s)
    if g_q <= 0 or alpha_q < 0 or vl_q < 0 or vh_q < vl_q:
        raise ArithmeticError(f"Invalid exp_gy2_bounds_arb args: g={g_q}, alpha={alpha_q}, V=({vl_q},{vh_q})")
    old_dps = ctx.dps
    ctx.dps = 40
    try:
        half = arb(1) / arb(2)
        g = M.q_to_arb(g_q)
        al = M.q_to_arb(alpha_q)
        vl = M.q_to_arb(vl_q)
        vh = M.q_to_arb(vh_q)
        if alpha_q == 0:
            ub_q = min(Q(1), _arb_upper_to_q_safe((arb(1) + arb(2) * g * vl).rsqrt(), bits=bits))
            lb_q = max(Q(0), _arb_lower_to_q_safe((arb(1) + arb(2) * g * vh).rsqrt(), bits=bits))
            return lb_q, ub_q
        ub_a = (arb(1) + arb(2) * g * vl).rsqrt() + (arb.pi() / (arb(4) * al * g.sqrt())).erfc()
        ub_q = min(Q(1), _arb_upper_to_q_safe(ub_a, bits=bits))

        u0 = M.q_to_arb(Q(5, 4))
        cc = (-(u0.cos().log()) - u0 * u0 * half) / (u0 ** 4)
        v_peak_q = min(vh_q, max(vl_q, Q(1) / (Q(3) * g_q)))
        h_max = arb(0)
        for vc_q in (vl_q, vh_q, v_peak_q):
            vc = M.q_to_arb(vc_q)
            hv = vc / ((arb(1) + arb(2) * g * vc) ** (arb(5) / arb(2)))
            hv_hi = arb(hv.upper())
            if not hv_hi.is_finite():
                raise ArithmeticError(f"Non-finite arb value in exp_gy2_bounds_arb: {hv}")
            if bool(hv_hi > h_max):
                h_max = hv_hi
        lb_main = (arb(1) + arb(2) * g * vh).rsqrt() - arb(3) * cc * (al * al) * ((arb(2) * g) ** 2) * h_max
        tail = arb(2) * (u0 / (arb(2) * al * g.sqrt())).erfc()
        lb_a = lb_main - tail
        if not lb_a.is_finite():
            raise ArithmeticError(f"Non-finite arb lower bound in exp_gy2_bounds_arb: {lb_a}")
        lb_q = Q(0) if bool(arb(lb_a.lower()) <= 0) else max(Q(0), _arb_lower_to_q_safe(lb_a, bits=bits))
        return lb_q, ub_q
    finally:
        ctx.dps = old_dps


def closed_form_u6_consts_arb(r_lo_q: Q, r_hi_q: Q, u1_q: Q = Q(11, 10)) -> tuple[arb, arb]:
    """Rigorous zero-float flint.arb u^6 remainder constants (KA, KB) valid uniformly for ALL r in [r_lo, r_hi]
    and u in [0, u1]. Caller must set ctx.dps >= 40."""
    if not (Q(0) <= r_lo_q <= r_hi_q <= Q(1) and u1_q > 0):
        raise ArithmeticError(f"Invalid domain for closed_form_u6_consts_arb: R=[{r_lo_q}, {r_hi_q}], u1={u1_q}")
    half = arb(1) / arb(2)
    r_iv = M.q_to_arb(r_lo_q).union(M.q_to_arb(r_hi_q))
    r2 = r_iv * r_iv
    om = arb(1) - r2
    u1 = M.q_to_arb(u1_q)
    u1_2 = u1 * u1
    if not bool(arb(1) - u1_2 / arb(3) > 0):
        raise ArithmeticError("u1 too large for closed_form_u6_consts_arb")
    ka0 = om * (u1_2 / arb(315) - arb(2) / arb(45)) + om * om / arb(3) - (om ** 3) / arb(3) * ((arb(1) - u1_2 / arb(3)) ** 3)
    ka_hi = arb(ka0.upper())
    if not ka_hi.is_finite():
        raise ArithmeticError(f"Non-finite KA in closed_form_u6_consts_arb: {ka0}")
    KA = arb(0) if bool(ka_hi <= 0) else ka_hi
    a2 = om * half
    a4 = om * (arb(1) + arb(3) * r2) / arb(24)
    a6 = om * (arb(1) + arb(10) * r2 + arb(5) * r2 * r2) / arb(720)
    y_hi = a2 * u1_2
    # Equivalent to a4 >= a6 * u1^2 without om interval dependency:
    if not (bool(arb(30) * (arb(1) + arb(3) * r2) >= (arb(1) + arb(10) * r2 + arb(5) * r2 * r2) * u1_2) and bool(y_hi < arb(1))):
        raise ArithmeticError("Alternating series validity condition failed in closed_form_u6_consts_arb")
    kb0 = a6 - a2 * a4 + half * (a4 * a4 + arb(2) * a2 * a6) * u1_2 + half * a6 * a6 * (u1_2 ** 3) + (a2 ** 3) / (arb(3) * (arb(1) - y_hi))
    kb_hi = arb(kb0.upper())
    if not kb_hi.is_finite():
        raise ArithmeticError(f"Non-finite KB in closed_form_u6_consts_arb: {kb0}")
    KB = arb(0) if bool(kb_hi <= 0) else kb_hi
    return KA, KB


def erf_beta_star_arb(beta_q: Q, r_lo_q: Q, r_hi_q: Q, vl_q: Q, vh_q: Q) -> arb:
    """Exact geometric-mean matched erf scale beta_* = (gamma_min * gamma_max)^(1/2)
    uniformly centering [r_lo, r_hi] x [vl, vh] to halve Frullani shift error."""
    be = M.q_to_arb(beta_q)
    be2 = be * be
    r_lo = M.q_to_arb(r_lo_q)
    r_hi = M.q_to_arb(r_hi_q)
    vl = M.q_to_arb(vl_q)
    vh = M.q_to_arb(vh_q)
    g_min2 = (be2 * r_lo * r_lo) / (arb(1) + arb(2) * be2 * (arb(1) - r_lo * r_lo) * vh)
    g_max2 = (be2 * r_hi * r_hi) / (arb(1) + arb(2) * be2 * (arb(1) - r_hi * r_hi) * vl)
    return (g_min2 * g_max2).sqrt().sqrt()


@lru_cache(None)
def erf_lin_err_arb(
    beta_s: str, r_lo_s: str, r_hi_s: str, bl_s: str, bh_s: str, vl_s: str, vh_s: str, bits: int = 32
) -> Q:
    """Zero-float flint.arb certified rational UPPER bound on
        |E[a * erf(beta * Y) - c * erf(beta_* * Y)]| <= ||c||_2 * ||T_r[erf(beta * Y)] - erf(beta_* * Y)||_2
    uniformly over ALL (r, beta, v) in [r_lo, r_hi] x [bl, bh] x [vl, vh], with exact alpha == 0 branch."""
    beta_q = Q(beta_s)
    r_lo_q, r_hi_q = Q(r_lo_s), Q(r_hi_s)
    bl_q, alpha_q = Q(bl_s), Q(bh_s)
    vl_q, vh_q = Q(vl_s), Q(vh_s)
    if not (beta_q > 0 and Q(0) < r_lo_q <= r_hi_q < Q(1) and Q(0) <= bl_q <= alpha_q <= Q(1) and Q(0) <= vl_q <= vh_q <= Q(1)):
        raise ArithmeticError(
            f"Invalid erf_lin_err_arb args: beta={beta_q}, R=({r_lo_q},{r_hi_q}), B=({bl_q},{alpha_q}), V=({vl_q},{vh_q})"
        )
    old_dps = ctx.dps
    ctx.dps = 40
    try:
        half = arb(1) / arb(2)
        be = M.q_to_arb(beta_q)
        be2 = be * be
        r_lo = M.q_to_arb(r_lo_q)
        r_hi = M.q_to_arb(r_hi_q)
        al = M.q_to_arb(alpha_q)
        vl = M.q_to_arb(vl_q)
        vh = M.q_to_arb(vh_q)
        c_norm = (arb(1) - M.q_to_arb(bl_q)).sqrt()

        # 1. Exact Frullani (r, v)-shift error around geometric-mean scale beta_* = (g_min * g_max)^(1/2)
        g_min2 = (be2 * r_lo * r_lo) / (arb(1) + arb(2) * be2 * (arb(1) - r_lo * r_lo) * vh)
        g_max2 = (be2 * r_hi * r_hi) / (arb(1) + arb(2) * be2 * (arb(1) - r_hi * r_hi) * vl)
        log_ratio = (g_max2 / g_min2).log()
        inv_sqrt2 = arb(2).rsqrt()
        err_shift_plain = log_ratio / (arb(2) * arb.pi())
        if alpha_q == 0:
            err_shift = inv_sqrt2 * err_shift_plain
            return _arb_upper_to_q_safe(c_norm * err_shift, bits=bits)
        # ||sin(w Y)||_2 <= 1/sqrt(2) on w <= pi/(4*alpha) since cos(2 w a_j) >= 0; tail w > Omega_s bounded by e^{-A0 Omega_s^2}/(A0 Omega_s^2)
        omega_s = arb.pi() / (arb(4) * al)
        A0_om2 = (omega_s * omega_s) / (arb(4) * g_max2)
        shift_tail = (arb(1) - inv_sqrt2) * ((-A0_om2).exp() / (arb.pi() * A0_om2))
        err_shift_ref = inv_sqrt2 * err_shift_plain + shift_tail
        if not (err_shift_ref.is_finite() and err_shift_plain.is_finite()):
            raise ArithmeticError(f"Non-finite shift error in erf_lin_err_arb: {err_shift_ref}, {err_shift_plain}")
        err_shift = (
            arb(err_shift_ref.upper())
            if bool(arb(err_shift_ref.upper()) < arb(err_shift_plain.upper()))
            else arb(err_shift_plain.upper())
        )

        # 2. Discretization error ||T_r[erf(beta Y)] - erf(beta_{r,v} Y)||_2 uniformly over r in [r_lo, r_hi]
        u1_q = Q(11, 10)
        KA, KB = closed_form_u6_consts_arb(r_lo_q, r_hi_q, u1_q=u1_q)
        W1_q = u1_q / alpha_q
        W1 = M.q_to_arb(W1_q)
        r_iv = r_lo.union(r_hi)
        om_iv = arb(1) - r_iv * r_iv
        om_min = arb(1) - r_hi * r_hi
        cA4_abs = arb(abs(om_iv * (arb(3) * r_iv * r_iv - arb(1)) / arb(6)).upper())

        W_mid_q = min(W1_q, Q(15))
        panels = [(i * W_mid_q / 64, (i + 1) * W_mid_q / 64) for i in range(64)]
        if W1_q > W_mid_q:
            panels += [(W_mid_q + i * (W1_q - W_mid_q) / 32, W_mid_q + (i + 1) * (W1_q - W_mid_q) / 32) for i in range(32)]
        acc = arb(0)
        al2 = al * al
        al4 = al2 * al2
        for idx, (wa_q, wb_q) in enumerate(panels):
            wa = M.q_to_arb(wa_q)
            wb = M.q_to_arb(wb_q)
            dw = wb - wa
            w2 = wb * wb
            S4_w = vh * al2 * (w2 * wb)
            x4 = half * cA4_abs * S4_w * wb
            EA = KA * vh * al4 * (w2 * w2 * w2)
            gw = (-wa * wa / (arb(4) * be2)).exp()
            if idx > 0 and bool(arb((arb(2) * x4 + EA).upper()) > arb(25)):
                ratio_hi = arb(2) / wa
            else:
                t1 = (half * cA4_abs * S4_w * x4.exp()) ** 2
                t2 = (arb(2) * x4 + EA).exp() * (KA * vh * al4 * (w2 * w2))
                t3 = arb(2) * x4.exp() * (KB * vh * al4 * (w2 * w2))
                e0 = (-om_min * vl * wa * wa).exp()
                rad_hi = arb((e0 * (t1 + t2 + t3)).upper())
                if not rad_hi.is_finite():
                    raise ArithmeticError(f"Non-finite radicand in erf_lin_err_arb: {rad_hi}")
                ratio_hi = arb(0) if bool(rad_hi <= 0) else rad_hi.sqrt()
                if not ratio_hi.is_finite():
                    raise ArithmeticError(f"Non-finite ratio_hi in erf_lin_err_arb: {ratio_hi}")
                if idx > 0:
                    cap = arb(2) / wa
                    if not cap.is_finite():
                        raise ArithmeticError(f"Non-finite cap in erf_lin_err_arb: {cap}")
                    if bool(arb(cap.upper()) < arb(ratio_hi.upper())):
                        ratio_hi = cap
            acc += arb(ratio_hi.upper()) * arb(gw.upper()) * arb(dw.upper())
        err_disc = (arb(2) / arb.pi()) * acc

        # 3. High-frequency tail w > W1
        err_tail = (arb(8) * be2 / (arb.pi() * W1 * W1)) * (-W1 * W1 / (arb(4) * be2)).exp()
        return _arb_upper_to_q_safe(c_norm * (err_shift + err_disc + err_tail), bits=bits)
    finally:
        ctx.dps = old_dps


def taylor3_lower_on_seg_arb(
    ya_q: Q, yb_q: Q, c_val: int, exp_terms, erf_terms, r_lo_q: Q, r_hi_q: Q, vl_q: Q, vh_q: Q
):
    """Zero-float flint.arb exact degree-3 Taylor polynomials (q_1d(y), p_a(y)) around midpoint ym
    and certified rational remainder delta_q >= 0 such that for ALL y in [ya, yb] and ALL a in [-1, 1]:
        S_exp(y) - c * E_c(y) + a * E_a(y) >= q_1d(y) + a * p_a(y) - delta_q."""
    if not (Q(0) <= ya_q < yb_q):
        raise ArithmeticError(f"Invalid y-segment for taylor3_lower_on_seg_arb: [{ya_q}, {yb_q}]")
    old_dps = ctx.dps
    ctx.dps = 40
    try:
        half = arb(1) / arb(2)
        ya = M.q_to_arb(ya_q)
        yb = M.q_to_arb(yb_q)
        ym_q = (ya_q + yb_q) / 2
        ym = M.q_to_arb(ym_q)
        h = (yb - ya) * half
        iv = ya.union(yb)

        def exp_jets(g_a: arb, z: arb):
            gz2 = g_a * z * z
            e = (-gz2).exp()
            d0 = e
            d1 = -arb(2) * g_a * z * e
            d2 = (arb(4) * g_a * gz2 - arb(2) * g_a) * e
            d3 = (arb(12) * g_a * g_a * z - arb(8) * g_a * g_a * g_a * z * z * z) * e
            return d0, d1, d2 / arb(2), d3 / arb(6)

        def exp_d4_abs(g_a: arb, iv_a: arb) -> arb:
            gz2 = g_a * iv_a * iv_a
            return abs(g_a * g_a * (arb(12) - arb(48) * gz2 + arb(16) * gz2 * gz2) * (-gz2).exp())

        def erf_jets(b_a: arb, z: arb):
            bz = b_a * z
            e = (-bz * bz).exp()
            sc = arb(2) * b_a / arb.pi().sqrt()
            d0 = bz.erf()
            d1 = sc * e
            d2 = sc * (-arb(2) * b_a * bz) * e
            d3 = sc * (b_a * b_a) * (arb(4) * bz * bz - arb(2)) * e
            return d0, d1, d2 / arb(2), d3 / arb(6)

        def erf_d4_abs(b_a: arb, iv_a: arb) -> arb:
            bz = b_a * iv_a
            sc = arb(2) * b_a / arb.pi().sqrt()
            return abs(sc * (b_a ** 3) * (arb(12) * bz - arb(8) * (bz ** 3)) * (-bz * bz).exp())

        c1d = [arb(0)] * 4
        ca = [arb(0)] * 4
        rem1d = arb(0)
        rema = arb(0)
        h4_24 = (h ** 4) / arb(24)

        for g_q, w_net_q in exp_terms:
            if w_net_q == 0:
                continue
            g_a = M.q_to_arb(g_q)
            w_a = M.q_to_arb(w_net_q)
            js = exp_jets(g_a, ym)
            for k in range(4):
                c1d[k] += w_a * js[k]
            rem1d += abs(w_a) * arb(exp_d4_abs(g_a, iv).upper()) * h4_24

        for b_q, w_net_q in erf_terms:
            if w_net_q == 0:
                continue
            b_a = M.q_to_arb(b_q)
            w_a = M.q_to_arb(w_net_q)
            js_a = erf_jets(b_a, ym)
            for k in range(4):
                ca[k] += w_a * js_a[k]
            rema += abs(w_a) * arb(erf_d4_abs(b_a, iv).upper()) * h4_24
            if c_val != 0:
                br_a = erf_beta_star_arb(b_q, r_lo_q, r_hi_q, vl_q, vh_q)
                js_c = erf_jets(br_a, ym)
                wc = -arb(c_val) * w_a
                for k in range(4):
                    c1d[k] += wc * js_c[k]
                rem1d += abs(wc) * arb(erf_d4_abs(br_a, iv).upper()) * h4_24

        q1d_cs = []
        qa_cs = []
        hk = arb(1)
        for k in range(4):
            q1 = _arb_mid_to_q(c1d[k], bits=16)
            q1d_cs.append(q1)
            rem1d += abs(c1d[k] - M.q_to_arb(q1)) * hk
            qa = _arb_mid_to_q(ca[k], bits=16)
            qa_cs.append(qa)
            rema += abs(ca[k] - M.q_to_arb(qa)) * hk
            hk *= h
        delta_q = _arb_upper_to_q_safe(rem1d + rema, bits=24)
        return ym_q, q1d_cs, qa_cs, delta_q
    finally:
        ctx.dps = old_dps


# ---------------------------------------------------------------------------
# 3. Certified zero-float arb anchor verification & box-uniform Lorenz bounds
# ---------------------------------------------------------------------------

@lru_cache(None)
def _load_verified_ell_anchor(cert_path_str: str):
    pre = _PREVERIFIED_ELL_ANCHORS.get(cert_path_str)
    if pre is not None:
        return pre
    cert_path = Path(cert_path_str)
    if cert_path.is_absolute():
        raise ArithmeticError(f"Non-portable absolute anchor path rejected: {cert_path_str!r}")
    cert_path = (BASE_DIR / cert_path).resolve()
    if BASE_DIR not in cert_path.parents or not cert_path.exists():
        raise ArithmeticError(f"Anchor path escapes bundle directory or does not exist: {cert_path_str!r}")
    ok = CPE.verify_ell_cert_json(cert_path)
    if not ok:
        raise ArithmeticError(f"Ell-exp Phi_tilde certificate failed verification: {cert_path}")
    cert = json.loads(cert_path.read_text())
    sp = CPE.parse_ell_spec(cert["spec"])
    _, r_sb_hi_q, _, _ = CPE.verify_ell_cutoffs(sp)
    return sp, r_sb_hi_q


@lru_cache(None)
def certify_U_ell_cached(cert_path_str: str, tau_s: str, mu_lo_s: str, mu_hi_s: str, bits: int = 24) -> Q:
    sp, r_sb_hi_q = _load_verified_ell_anchor(cert_path_str)
    return CPE.certify_U_ell_box_arb(sp, r_sb_hi_q, Q(tau_s), Q(mu_lo_s), Q(mu_hi_s), bits=bits)


@lru_cache(None)
def certify_U_b1_ell_cached(cert_path_str: str, tau_s: str, bl_s: str, bh_s: str, bits: int = 24) -> Q:
    sp, r_sb_hi_q = _load_verified_ell_anchor(cert_path_str)
    return CPE.certify_U_b1_ell_arb(sp, r_sb_hi_q, Q(tau_s), Q(bl_s), Q(bh_s), bits=bits)


def anchor_r_verified(anchor: dict) -> Q:
    """Return the exact rational correlation r_anchor certified by this ell_exp anchor."""
    atype = anchor["type"]
    cpath = anchor["cert"]
    if atype == "ell_exp":
        sp, _ = _load_verified_ell_anchor(cpath)
        return sp["r_q"]
    raise ArithmeticError(f"Unsupported anchor type (only ell_exp is supported): {atype}")


def lorenz_rhs_arb(anchor: dict, channel: str, tau_q: Q, B_lo: Q, B_hi: Q) -> Q:
    """Zero-float flint.arb certified rational UPPER bound for Lorenz channel on B in [B_lo, B_hi]."""
    atype = anchor["type"]
    if atype != "ell_exp":
        raise ArithmeticError(f"Unsupported anchor type (only ell_exp is supported): {atype}")
    cpath = anchor["cert"]
    if _PRECOMPUTED_LORENZ:
        pre = _PRECOMPUTED_LORENZ.get((atype, cpath, channel, str(tau_q), str(B_lo), str(B_hi)))
        if pre is not None:
            return pre
    if channel == "b":
        mu_lo, mu_hi = B_lo, B_hi
    elif channel == "1-b":
        mu_lo, mu_hi = Q(1) - B_hi, Q(1) - B_lo
    elif channel == "u":
        mu_lo, mu_hi = (Q(1) - B_hi) / 2, (Q(1) - B_lo) / 2
    elif channel == "v":
        mu_lo, mu_hi = (Q(1) + B_lo) / 2, (Q(1) + B_hi) / 2
    elif channel == "f":
        u_plain = certify_U_ell_cached(cpath, str(tau_q), "1/2", "1/2")
        u_b1 = certify_U_b1_ell_cached(cpath, str(tau_q), str(B_lo), str(B_hi))
        return u_b1 if u_b1 < u_plain else u_plain
    else:
        raise ArithmeticError(f"Unknown Lorenz channel: {channel}")
    return certify_U_ell_cached(cpath, str(tau_q), str(mu_lo), str(mu_hi))


# ---------------------------------------------------------------------------
# 4. Exact q=9 extra row builder (rows 97..132 + Eaton-Pinelis + Lorenz)
# ---------------------------------------------------------------------------

def _sec_linear(bl: Q, bh: Q, g):
    """Exact secant upper bound g(beta) <= m*beta + z for convex g on [bl, bh]."""
    if bl == bh:
        return Q(0), g(bl)
    m = (g(bh) - g(bl)) / (bh - bl)
    return m, g(bl) - m * bl


def _w1d_tilt_exact(raw) -> int:
    """Strictly validate w1d_tilt mode: integer (or legacy bool) in {0, 1, 2, 3, 4}."""
    if not isinstance(raw, (int, bool)):
        raise ArithmeticError(f"Invalid w1d_tilt type: {type(raw).__name__} ({raw!r})")
    wt = int(raw)
    if not (0 <= wt <= 4):
        raise ArithmeticError(f"Invalid w1d_tilt mode {wt}: expected integer in 0..4")
    return wt


@lru_cache(None)
def q9_extra_params(
    BB: tuple[str, str], VV: tuple[str, str], r0_s: str,
    need_w1d: bool = True, w1d_tilt: int | bool = False,
):
    """Precompute exact rational box-uniform parameters for rows 97..132.
    When need_w1d=False (caller verified all W1D/EY4 multipliers lam[98,115..132] == 0),
    skips exact_fourier_w1d completely for 10x faster verification of outer/easy boxes.
    When w1d_tilt is truthy (1/True or 2), uses the zero-float tilted (tilde_x, dw0) envelope with
    exact linear L(beta, v) = 2*bl*(beta - bl) + (v - vl) sharpening; when int(w1d_tilt) >= 2,
    also enables the zero-float Cosine-Lattice 2*S_4(c) lower bound & exclusion."""
    wt_mode = _w1d_tilt_exact(w1d_tilt)
    bl, bh = Q(BB[0]), Q(BB[1])
    vl, vh = Q(VV[0]), Q(VV[1])
    r0 = Q(r0_s)
    r0_2 = r0 * r0
    r0_4 = r0_2 * r0_2

    if need_w1d:
        if wt_mode == 4:
            w1d_ub, g_w1d, d0_min, g_d0, ey4_specs = W1D.certify_ey4_w1d_tilted_v3_arb(BB, VV)
            if w1d_ub < 0:
                raise ArithmeticError(f"Empty box {BB} x {VV} must use excluded='fourier_w1d'")
            if len(ey4_specs) != len(W1D.EY4_SLOPES):
                raise ArithmeticError(f"Unexpected tilted_lines_2d length: {len(ey4_specs)}")
        elif wt_mode == 3:
            w1d_ub, g_w1d, d0_min, g_d0, ey4_specs = W1D.certify_ey4_w1d_tilted_v2_arb(BB, VV)
            if w1d_ub < 0:
                raise ArithmeticError(f"Empty box {BB} x {VV} must use excluded='fourier_w1d'")
            if len(ey4_specs) != len(W1D.EY4_SLOPES):
                raise ArithmeticError(f"Unexpected tilted_lines_2d length: {len(ey4_specs)}")
        elif wt_mode in (1, 2):
            w1d_ub, gw_1d, d0_min, gd_1d, tilted_lines = W1D.certify_ey4_w1d_tilted_arb(
                BB, VV, use_cos2pi=(wt_mode == 2),
            )
            if w1d_ub < 0:
                raise ArithmeticError(f"Empty box {BB} x {VV} must use excluded='fourier_w1d'")
            if len(tilted_lines) != len(W1D.EY4_SLOPES):
                raise ArithmeticError(f"Unexpected tilted_lines length: {len(tilted_lines)}")
            g_w1d = (Q(2) * bl * gw_1d, gw_1d)
            g_d0 = (Q(2) * bl * gd_1d, gd_1d)
            ey4_specs = tuple((m_s, B_s, Q(2) * bl * g_s, g_s) for m_s, B_s, g_s in tilted_lines)
        else:
            w1d_ub, d0_min, ey4_lines = W1D.certify_ey4_w1d_envelope_arb(BB, VV)
            if w1d_ub < 0:
                raise ArithmeticError(f"Empty box {BB} x {VV} must use excluded='fourier_w1d'")
            if len(ey4_lines) != len(W1D.EY4_SLOPES):
                raise ArithmeticError(f"Unexpected ey4_lines length: {len(ey4_lines)}")
            g_w1d = (Q(0), Q(0))
            g_d0 = (Q(0), Q(0))
            ey4_specs = tuple((m_s, B_s, Q(0), Q(0)) for m_s, B_s in ey4_lines)

        gBw, gVw = g_w1d
        shift_w = gBw * bl + gVw * vl
        gBd, gVd = g_d0
        shift_d = gBd * bl + gVd * vl

        # Row 98 (W_1(d) spectral on b^2): b^2 - m_w * d + (r0^2-r0^4)*(gBw*d + gVw*y^2) <= z_w
        m_w = (Q(1) - r0_4) * (bl + bh) + r0_4
        z_w = (r0_2 - r0_4) * (w1d_ub + shift_w) - (Q(1) - r0_4) * bl * bh

        # Row 115 (W_1(d) spectral tilt on b^2 - r0^2 * d * b, valid for all r in [0, r0])
        m_tilt = (Q(1) - r0_2) * (bl + bh)
        z_tilt = -(Q(1) - r0_2) * bl * bh + r0_2 * (Q(1) - r0) * (w1d_ub + shift_w)

        # Row 116 (W_1(d) spectral tilt on d * b, valid for all r in [0, r0])
        m_db = (Q(1) - r0_2) * (bl + bh) + r0_2
        z_db = -(Q(1) - r0_2) * bl * bh + (r0 - r0_2) * (w1d_ub + shift_w)

        # Row 117 (Pure Fourier-Khintchine Y^4 cap): y^4 - 3(vl+vh)y^2 + gBd*d + gVd*y^2 <= -3*vl*vh - d0_min + shift_d
        z_y4 = -Q(3) * vl * vh - d0_min + shift_d

        # Rows 118..132 (Coupled (W_1(d), Y^4) rows for each (m_s, B_s, gB_s, gV_s) in ey4_specs)
        coupled_ey4 = []
        for m_s, B_s, gB_s, gV_s in ey4_specs:
            rhs_y4_base = B_s - Q(3) * vl * vh + (gB_s * bl + gV_s * vl)
            c1 = r0_2 * (Q(1) - r0) / m_s
            z1 = -(Q(1) - r0_2) * bl * bh + c1 * rhs_y4_base
            c2 = (r0_2 - r0_4) / m_s
            z2 = -(Q(1) - r0_4) * bl * bh + c2 * rhs_y4_base
            c3 = (r0 - r0_2) / m_s
            z3 = -(Q(1) - r0_2) * bl * bh + c3 * rhs_y4_base
            coupled_ey4.append((c1, z1, c2, z2, c3, z3, (gB_s, gV_s)))
    else:
        w1d_ub = d0_min = Q(0)
        g_w1d = g_d0 = (Q(0), Q(0))
        m_w = z_w = m_tilt = z_tilt = m_db = z_db = z_y4 = Q(0)
        coupled_ey4 = [(Q(0), Q(0), Q(0), Q(0), Q(0), Q(0), (Q(0), Q(0))) for _ in W1D.EY4_SLOPES]

    # Rows 99..102 (sqrt-RHC, e_rhc = 1 / (2 - r0^2) in (1/2, 1))
    e_rhc = Q(1) / (Q(2) - r0_2)
    rhc_u = _sec_linear(bl, bh, lambda be: -powlower((Q(1) - be) / 2, e_rhc))
    rhc_b = _sec_linear(bl, bh, lambda be: -powlower(be, e_rhc))
    rhc_ob = _sec_linear(bl, bh, lambda be: -powlower(Q(1) - be, e_rhc))
    rhc_v = _sec_linear(bl, bh, lambda be: -powlower((Q(1) + be) / 2, e_rhc))

    # Rows 103..114 (Complement HC k=2,3,4,6 on 1-b, v1/v2; HC k=3,4,6,8 on f1/f2)
    hc_ob = []
    hc_v = []
    for k in (2, 3, 4, 6):
        ek = Q(k) / (Q(1) + (k - 1) * r0_2)
        hc_ob.append((k, *_sec_linear(bl, bh, lambda be, e=ek: powupper(Q(1) - be, e))))
        hc_v.append((k, *_sec_linear(bl, bh, lambda be, e=ek: powupper((Q(1) + be) / 2, e))))
    hc_f = []
    for k in (3, 4, 6, 8):
        ek = Q(k) / (Q(1) + (k - 1) * r0_2)
        hc_f.append((k, powupper(Q(1, 2), ek)))

    return (
        w1d_ub, d0_min, g_w1d, g_d0,
        (m_w, z_w), (m_tilt, z_tilt), (m_db, z_db), z_y4,
        tuple(coupled_ey4),
        (rhc_u, rhc_b, rhc_ob, rhc_v),
        tuple(hc_ob), tuple(hc_v), tuple(hc_f),
    )


def split_cert_q9(cert: dict):
    """Validate certificate structure and extract base97 cert + extra rational multipliers."""
    if type(cert.get("q")) is not int or cert.get("q") != 9:
        raise ArithmeticError("exact_q9 requires integer q == 9")
    _w1d_tilt_exact(cert.get("w1d_tilt", 0))
    if "h" in cert:
        for i_h, hv in enumerate(cert["h"]):
            _q_exact(hv, f"h[{i_h}]")
    la = [_q_exact(v, f"lam[{i}]") for i, v in enumerate(cert["lam"])]
    if len(la) != N_FIXED_LAM or min(la) < 0:
        raise ArithmeticError(f"exact_q9 requires {N_FIXED_LAM} nonnegative multipliers, got {len(la)}")
    for forb_j in FORBIDDEN_ROWS:
        if la[forb_j] != 0:
            raise ArithmeticError(
                f"Forbidden Hellinger/banked/disabled row lam[{forb_j}]={la[forb_j]} != 0 (permanently disabled)"
            )
    base = cert.copy()
    base["lam"] = cert["lam"][:97]
    lorenz = []
    for item in cert.get("lorenz", []):
        ch = item["ch"]
        tau = _q_exact(item["tau"], "lorenz.tau")
        wt = _q_exact(item["w"], "lorenz.w")
        if wt < 0 or not (Q(0) < tau < Q(1)):
            raise ArithmeticError(f"Invalid Lorenz item: {item}")
        if wt > 0:
            lorenz.append((ch, tau, wt))
    K = _q_exact(cert.get("Y", 6), "Y")
    ep3 = []
    for item in cert.get("ep3", []):
        t_q = _q_exact(item["t"], "ep3.t")
        wt = _q_exact(item["w"], "ep3.w")
        if wt < 0 or not (Q(0) < t_q < K):
            raise ArithmeticError(f"Invalid Eaton-Pinelis item (need 0 < t < Y={K}, w >= 0): {item}")
        if wt > 0:
            ep3.append((t_q, wt))
    weven_raw = cert.get("weven")
    weven = None
    if weven_raw is not None:
        sig_q = _q_exact(weven_raw["sigma"], "weven.sigma")
        s_q = _q_exact(weven_raw["s"], "weven.s")
        ws_q = tuple(_q_exact(x, f"weven.w[{i}]") for i, x in enumerate(weven_raw["w"]))
        if sig_q <= 0 or s_q <= 0 or len(ws_q) != 3 or min(ws_q) < 0:
            raise ArithmeticError(f"Invalid weven item: {weven_raw}")
        if any(ws_q):
            weven = (sig_q, s_q, ws_q)
    exp_y = []
    for item in cert.get("exp_y", []):
        g_q = _q_exact(item["g"], "exp_y.g")
        wp_q = _q_exact(item.get("w_pos", "0"), "exp_y.w_pos")
        wn_q = _q_exact(item.get("w_neg", "0"), "exp_y.w_neg")
        if g_q <= 0 or wp_q < 0 or wn_q < 0:
            raise ArithmeticError(f"Invalid exp_y item: {item}")
        if wp_q > 0 or wn_q > 0:
            exp_y.append((g_q, wp_q, wn_q))
    erf_lin = []
    for item in cert.get("erf_lin", []):
        b_q = _q_exact(item["beta"], "erf_lin.beta")
        wp_q = _q_exact(item.get("w_pos", "0"), "erf_lin.w_pos")
        wn_q = _q_exact(item.get("w_neg", "0"), "erf_lin.w_neg")
        if b_q <= 0 or wp_q < 0 or wn_q < 0:
            raise ArithmeticError(f"Invalid erf_lin item: {item}")
        if wp_q > 0 or wn_q > 0:
            erf_lin.append((b_q, wp_q, wn_q))
    return base, la, tuple(lorenz), tuple(ep3), weven, tuple(exp_y), tuple(erf_lin)


def combined_q9(cert: dict, c: int):
    """Assemble exact rational polynomial pp, expectation bound bd, Hellinger weights,
    sqrt-RHC weights, Lorenz hinges, Eaton-Pinelis cubic tails, and optional exp_y/erf_lin cuts
    for source state c in {-1, 0, +1}."""
    base, la, lorenz, ep3, weven, exp_y, erf_lin = split_cert_q9(cert)
    pp, bd, hel_weights = S97.combined(base, c)
    R_q = _pair_exact(cert["R"], "R")
    B_q = _pair_exact(cert["B"], "B")
    V_q = _pair_exact(cert["V"], "V")
    RR = (str(R_q[0]), str(R_q[1]))
    BB = (str(B_q[0]), str(B_q[1]))
    VV = (str(V_q[0]), str(V_q[1]))
    bl = B_q[0]
    vl, vh = V_q[0], V_q[1]
    r0 = _q_exact(cert["r0"], "r0")
    need_w1d = bool(la[98] or la[115] or la[116] or la[117] or any(la[118:133]))
    w1d_tilt = _w1d_tilt_exact(cert.get("w1d_tilt", 0))
    (
        w1d_ub, d0_min, g_w1d, g_d0,
        (m_w, z_w), (m_tilt, z_tilt), (m_db, z_db), z_y4,
        coupled_ey4,
        (rhc_u, rhc_b, rhc_ob, rhc_v),
        hc_ob, hc_v, hc_f,
    ) = q9_extra_params(BB, VV, str(r0), need_w1d=need_w1d, w1d_tilt=w1d_tilt)

    t, b, y, r = [variable(i) for i in range(4)]
    d = 1 - c * c
    a = (2 * t - 1) * (1 - b)
    u1 = (1 + a - b) / 2
    u2 = (1 - a - b) / 2
    v1 = (1 + a + b) / 2
    v2 = (1 - a + b) / 2
    f1 = (1 + a + r0 * b) / 2
    f2 = (1 + a - r0 * b) / 2
    om_b = 1 - b
    r0_2 = r0 * r0
    r0_4 = r0_2 * r0_2
    y2_poly = y * y
    y4_poly = y ** 4 - Q(3) * (vl + vh) * y2_poly

    def _tilt_poly(gb: Q, gv: Q) -> P:
        out = P()
        if gb and d:
            out += P(gb * d)
        if gv:
            out += gv * y2_poly
        return out

    tilt_w = _tilt_poly(*g_w1d)
    tilt_d0 = _tilt_poly(*g_d0)

    # Row 97: Banked Q8
    if la[97]:
        pp += la[97] * (F(a + r0 * b, 8) + F(a - r0 * b, 8)) / 254
        bd += la[97] * F(r0, 8) / 127

    # Row 98: W_1(d) spectral on b^2
    if la[98]:
        row98 = b * b - m_w * d + ((r0_2 - r0_4) * tilt_w if (g_w1d[0] or g_w1d[1]) else P())
        pp += la[98] * row98
        bd += la[98] * z_w

    # Rows 99..102: sqrt-RHC (polynomial secant tilt -m*d in pp; -sqrt(X) in rhc_specs)
    rhc_specs = []
    for idx, (m_r, z_r), terms in (
        (99, rhc_u, ((u1, Q(1, 2)), (u2, Q(1, 2)))),
        (100, rhc_b, ((b, Q(1)),)),
        (101, rhc_ob, ((om_b, Q(1)),)),
        (102, rhc_v, ((v1, Q(1, 2)), (v2, Q(1, 2)))),
    ):
        if la[idx]:
            pp += la[idx] * (-m_r * d)
            bd += la[idx] * z_r
            for X_poly, fac in terms:
                rhc_specs.append((X_poly, la[idx] * fac))

    # Rows 103..106: Complement HC on 1-b
    for off, (k, m_k, z_k) in enumerate(hc_ob):
        w_k = la[103 + off]
        if w_k:
            pp += w_k * (om_b ** k - m_k * d)
            bd += w_k * z_k

    # Rows 107..110: Complement HC on (v1^k + v2^k)/2
    for off, (k, m_k, z_k) in enumerate(hc_v):
        w_k = la[107 + off]
        if w_k:
            pp += w_k * ((v1 ** k + v2 ** k) / 2 - m_k * d)
            bd += w_k * z_k

    # Rows 111..114: HC on f1, 1-f1, f2, 1-f2
    for off, (k, z_k) in enumerate(hc_f):
        w_k = la[111 + off]
        if w_k:
            pp += w_k * ((f1 ** k + (1 - f1) ** k + f2 ** k + (1 - f2) ** k) / 4)
            bd += w_k * z_k

    # Row 115: W_1(d) spectral tilt on b^2 - r0^2 * d * b
    if la[115]:
        pp += la[115] * (b * b - r0_2 * d * b - m_tilt * d + (r0_2 * (Q(1) - r0) * tilt_w if (g_w1d[0] or g_w1d[1]) else P()))
        bd += la[115] * z_tilt

    # Row 116: W_1(d) spectral tilt on d * b
    if la[116]:
        pp += la[116] * (d * b - m_db * d + ((r0 - r0_2) * tilt_w if (g_w1d[0] or g_w1d[1]) else P()))
        bd += la[116] * z_db

    # Row 117: Pure Fourier-Khintchine Y^4 cap
    if la[117]:
        pp += la[117] * (y4_poly + tilt_d0)
        bd += la[117] * z_y4

    # Rows 118..132: Coupled (W_1(d), Y^4) rows
    for k_s, (c1, z1, c2, z2, c3, z3, g_s) in enumerate(coupled_ey4):
        base_idx = 118 + 3 * k_s
        y4_eff = y4_poly + _tilt_poly(*g_s) if (g_s[0] or g_s[1]) else y4_poly
        if la[base_idx]:
            pp += la[base_idx] * (b * b - r0_2 * d * b - m_tilt * d + c1 * y4_eff)
            bd += la[base_idx] * z1
        if la[base_idx + 1]:
            pp += la[base_idx + 1] * (b * b - m_w * d + c2 * y4_eff)
            bd += la[base_idx + 1] * z2
        if la[base_idx + 2]:
            pp += la[base_idx + 2] * (d * b - m_db * d + c3 * y4_eff)
            bd += la[base_idx + 2] * z3

    # Eaton-Pinelis cubic Rademacher tail bounds (polynomial terms added per y-segment in verify())
    for t_q, wt in ep3:
        bd += wt * ep3_rhs_arb(str(t_q), VV[1])

    # Optional even-degree spectral cap W_even(f_0) (pure degree-2 polynomials in a, c, y, d)
    if weven is not None:
        sig_q, s_q, (w1, w2, w3) = weven
        wev_ub = weven_rhs_arb(BB[0], BB[1], VV[0], VV[1], str(sig_q), str(s_q))
        r0_3 = r0_2 * r0
        r0_4 = r0_2 * r0_2
        r0_5 = r0_4 * r0
        r0_6 = r0_4 * r0_2
        if w1:
            pp += w1 * (a * a + r0_6 * d - (r0_2 - r0_6) * (y * y))
            bd += w1 * (r0_6 + (r0_4 - r0_6) * wev_ub)
        if w2:
            pp += w2 * (c * a + r0_3 * d - (r0 - r0_3) * (y * y))
            bd += w2 * (r0_3 + (r0_2 - r0_3) * wev_ub)
        if w3:
            pp += w3 * (a * a - r0_3 * c * a - (r0_2 - r0_4) * (y * y))
            bd += w3 * ((r0_4 - r0_5) * wev_ub)

    # Active Lorenz cuts
    hinge_specs = []
    if lorenz:
        anchor = cert["anchor"]
        r_anc = anchor_r_verified(anchor)
        if r_anc < r0:
            raise ArithmeticError(f"Anchor correlation {r_anc} < box r0 {r0}")
        bl, bh = Q(BB[0]), Q(BB[1])
        ch_map = {
            "b": ((b, Q(1)),),
            "1-b": ((om_b, Q(1)),),
            "u": ((u1, Q(1, 2)), (u2, Q(1, 2))),
            "v": ((v1, Q(1, 2)), (v2, Q(1, 2))),
            "f": ((f1, Q(1, 4)), (1 - f1, Q(1, 4)), (f2, Q(1, 4)), (1 - f2, Q(1, 4))),
        }
        for ch, tau, wt in lorenz:
            u_rhs = lorenz_rhs_arb(anchor, ch, tau, bl, bh)
            bd += wt * u_rhs
            for X_poly, fac in ch_map[ch]:
                hinge_specs.append((X_poly, tau, wt * fac))

    for g_q, wp_q, wn_q in exp_y:
        lb_q, ub_q = exp_gy2_bounds_arb(str(g_q), BB[1], VV[0], VV[1])
        bd += wp_q * ub_q - wn_q * lb_q
    for b_q, wp_q, wn_q in erf_lin:
        err_q = erf_lin_err_arb(str(b_q), RR[0], RR[1], BB[0], BB[1], VV[0], VV[1])
        bd += (wp_q + wn_q) * err_q

    return pp, bd, tuple(hel_weights), tuple(rhc_specs), tuple(hinge_specs), ep3, exp_y, erf_lin


def anchor_expectation_q9(cert: dict) -> dict:
    """Exact rational expectation gap upper bound uniformly over R x B x V."""
    base, la, lorenz, ep3, weven, exp_y, erf_lin = split_cert_q9(cert)
    z = S97.anchor_expectation(base)
    if "upper_gap" not in z:
        return z
    R_q = _pair_exact(cert["R"], "R")
    B_q = _pair_exact(cert["B"], "B")
    V_q = _pair_exact(cert["V"], "V")
    RR = (str(R_q[0]), str(R_q[1]))
    BB = (str(B_q[0]), str(B_q[1]))
    VV = (str(V_q[0]), str(V_q[1]))
    r0 = _q_exact(cert["r0"], "r0")
    need_w1d = bool(la[98] or la[115] or la[116] or la[117] or any(la[118:133]))
    w1d_tilt = _w1d_tilt_exact(cert.get("w1d_tilt", 0))
    (
        w1d_ub, d0_min, g_w1d, g_d0,
        (_, z_w), (_, z_tilt), (_, z_db), z_y4,
        coupled_ey4,
        (rhc_u, rhc_b, rhc_ob, rhc_v),
        hc_ob, hc_v, hc_f,
    ) = q9_extra_params(BB, VV, str(r0), need_w1d=need_w1d, w1d_tilt=w1d_tilt)

    gap = Q(z["upper_gap"])
    gap += la[97] * F(r0, 8) / 127
    gap += la[98] * z_w
    gap += la[99] * rhc_u[1] + la[100] * rhc_b[1] + la[101] * rhc_ob[1] + la[102] * rhc_v[1]
    for off, (_, _, z_k) in enumerate(hc_ob):
        gap += la[103 + off] * z_k
    for off, (_, _, z_k) in enumerate(hc_v):
        gap += la[107 + off] * z_k
    for off, (_, z_k) in enumerate(hc_f):
        gap += la[111 + off] * z_k
    gap += la[115] * z_tilt
    gap += la[116] * z_db
    gap += la[117] * z_y4
    for k_s, (_, z1, _, z2, _, z3, _) in enumerate(coupled_ey4):
        base_idx = 118 + 3 * k_s
        gap += la[base_idx] * z1 + la[base_idx + 1] * z2 + la[base_idx + 2] * z3
    for t_q, wt in ep3:
        gap += wt * ep3_rhs_arb(str(t_q), VV[1])
    if weven is not None:
        sig_q, s_q, (w1, w2, w3) = weven
        wev_ub = weven_rhs_arb(BB[0], BB[1], VV[0], VV[1], str(sig_q), str(s_q))
        r0_2 = r0 * r0
        r0_3 = r0_2 * r0
        r0_4 = r0_2 * r0_2
        r0_5 = r0_4 * r0
        r0_6 = r0_4 * r0_2
        gap += w1 * (r0_6 + (r0_4 - r0_6) * wev_ub)
        gap += w2 * (r0_3 + (r0_2 - r0_3) * wev_ub)
        gap += w3 * ((r0_4 - r0_5) * wev_ub)
    if lorenz:
        anchor = cert["anchor"]
        r_anc = anchor_r_verified(anchor)
        if r_anc < r0:
            raise ArithmeticError(f"Anchor correlation {r_anc} < box r0 {r0}")
        bl, bh = Q(BB[0]), Q(BB[1])
        for ch, tau, wt in lorenz:
            gap += wt * lorenz_rhs_arb(anchor, ch, tau, bl, bh)
    for g_q, wp_q, wn_q in exp_y:
        lb_q, ub_q = exp_gy2_bounds_arb(str(g_q), BB[1], VV[0], VV[1])
        gap += wp_q * ub_q - wn_q * lb_q
    for b_q, wp_q, wn_q in erf_lin:
        err_q = erf_lin_err_arb(str(b_q), RR[0], RR[1], BB[0], BB[1], VV[0], VV[1])
        gap += (wp_q + wn_q) * err_q

    return {
        "pass": gap < 0,
        "upper_gap": str(gap),
        "w1d_ub": str(w1d_ub),
        "d0_min": str(d0_min),
        "method": "exact q=9 source upper anchor + Fourier (W_1(d), Y^4) + W1D-spec + EP3 + sqrt-RHC + HC + arb-certified Lorenz",
    }


# ---------------------------------------------------------------------------
# 5. Exact Bernstein + Hellinger + sqrt-RHC + Lorenz-hinge positivity prover
# ---------------------------------------------------------------------------

def _fast_split_3d(a: list[int], nt: int, nb: int, ny: int, ax: int):
    """Exact integer de Casteljau Bernstein bisection on shape (nt, nb, ny) along ax in {0, 1, 2}.
    Mathematically identical to exact_coupled.split(a, (nt, nb, ny, 1), ax), without per-fiber index allocations."""
    N = len(a)
    left = [0] * N
    right = [0] * N
    if ax == 2:
        n = ny - 1
        for start in range(0, N, ny):
            v = a[start:start + ny]
            left[start] = v[0] << n
            right[start + n] = v[-1] << n
            for k in range(1, ny):
                v = [v[i] + v[i + 1] for i in range(ny - k)]
                sh = n - k
                left[start + k] = v[0] << sh
                right[start + n - k] = v[-1] << sh
    elif ax == 1:
        n = nb - 1
        chunk = nb * ny
        for start in range(0, N, chunk):
            for off in range(ny):
                s0 = start + off
                v = a[s0:s0 + chunk:ny]
                left[s0] = v[0] << n
                right[s0 + n * ny] = v[-1] << n
                for k in range(1, nb):
                    v = [v[i] + v[i + 1] for i in range(nb - k)]
                    sh = n - k
                    left[s0 + k * ny] = v[0] << sh
                    right[s0 + (n - k) * ny] = v[-1] << sh
    else:
        n = nt - 1
        s = nb * ny
        for off in range(s):
            v = a[off::s]
            left[off] = v[0] << n
            right[off + n * s] = v[-1] << n
            for k in range(1, nt):
                v = [v[i] + v[i + 1] for i in range(nt - k)]
                sh = n - k
                left[off + k * s] = v[0] << sh
                right[off + (n - k) * s] = v[-1] << sh
    return left, right


def positive_q9(
    pp: P,
    hel_args,
    hel_weights,
    rhc_specs,
    hinge_specs,
    bounds,
    maxnodes: int = 40000,
    maxdepth: int = 56,
) -> dict:
    """Zero-float exact rational/integer proof that for all (t, b, y) in [0,1] x [0,1] x [y_a, y_b]:
        pp(t, b, y, r0)
        + sum_{(X, tau, w)} w * max(0, X(t, b) - tau)
        - sum_{(x, w)} w * sqrt(1 - x(t, b)^2)
        - sum_{(X, w)} w * sqrt(X(t, b)) >= 0.
    Uses exact 4-corner bilinear representation for RHC/Lorenz terms and folds/drops resolved
    Lorenz hinges (lo >= 0 or hi <= 0) identically on each sub-box."""
    hel_pairs = [(arg, w) for arg, w in zip(hel_args, hel_weights) if w]
    rhc_pairs = [(X, w) for X, w in rhc_specs if w]
    hinge_pairs = [(X, tau, w) for X, tau, w in hinge_specs if w]
    if not hel_pairs and not rhc_pairs and not hinge_pairs:
        return C.positive(pp, bounds, maxnodes=maxnodes, maxdepth=maxdepth)

    r0 = Q(bounds[3][0])
    pp = C.substitute_ranges(pp, [(0, 1), (0, 1), (0, 1), bounds[3]])
    ns = (max((k[0] for k in pp.p), default=0), max((k[1] for k in pp.p), default=0), max((k[2] for k in pp.p), default=0), 0)
    ns = (max(ns[0], 2), max(ns[1], 2), ns[2], 0)
    tb_deg = (ns[0], ns[1], 0, 0)

    # Validate bilinear output-only arguments (zero y/r dependence, deg <= 1 in t, b)
    for arg, _ in hel_pairs:
        if any(k[0] > 1 or k[1] > 1 or k[2] or k[3] for k in arg.p):
            raise ArithmeticError("Hellinger argument must be output-only bilinear")
    for X, _ in rhc_pairs:
        if any(k[0] > 1 or k[1] > 1 or k[2] or k[3] for k in X.p):
            raise ArithmeticError("RHC argument must be output-only bilinear")
    for X, _, _ in hinge_pairs:
        if any(k[0] > 1 or k[1] > 1 or k[2] or k[3] for k in X.p):
            raise ArithmeticError("Lorenz hinge argument must be output-only bilinear")

    aa0, shape, d_aa = bern_pad(pp, [(0, 1), (0, 1), bounds[2], (0, 0)], ns)
    nt, nb, ny, _ = shape
    dt, db, dy = nt - 1, nb - 1, ny - 1
    ntb = nt * nb
    dtdb = dt * db
    ashape = (nt, nb, 1, 1)

    hel_data = [bern_pad(arg * arg, [(0, 1), (0, 1), (0, 0), (0, 0)], tb_deg) for arg, _ in hel_pairs]
    c_pts0 = ((Q(0), Q(0)), (Q(0), Q(1)), (Q(1), Q(0)), (Q(1), Q(1)))
    hel_cvals = [[arg.at([tt, bv, Q(0), r0]) for tt, bv in c_pts0] for arg, _ in hel_pairs]
    rhc_cvals = [[X.at([tt, bv, Q(0), r0]) for tt, bv in c_pts0] for X, _ in rhc_pairs]
    hng_cvals = [[X.at([tt, bv, Q(0), r0]) - tau for tt, bv in c_pts0] for X, tau, _ in hinge_pairs]

    dens = [d_aa]
    dens.extend(dd for _, _, dd in hel_data)
    for cv in hel_cvals:
        dens.extend(v.denominator for v in cv)
    for cv in rhc_cvals:
        dens.extend(v.denominator for v in cv)
    for cv in hng_cvals:
        dens.extend(v.denominator for v in cv)
    common = lcm(*dens)

    W_den = lcm(*(w.denominator for _, _, w in hinge_pairs)) if hinge_pairs else 1
    scale_aa = dtdb * W_den
    AA = [v * ((common // d_aa) * scale_aa) for v in aa0]
    HEL0 = [[v * (common // dd) for v in arr] for arr, _, dd in hel_data]
    HELC0 = [tuple(int(v * common) for v in cv) for cv in hel_cvals]
    RHC0 = [tuple(int(v * common) for v in cv) for cv in rhc_cvals]
    HNG0 = [(int(w * W_den), *(int(v * common) for v in cv)) for (_, _, w), cv in zip(hinge_pairs, hng_cvals)]

    box0 = ((Q(0), Q(1)), (Q(0), Q(1)), tuple(map(Q, bounds[2])), (r0, r0))
    axes = tuple(ax for ax in (2, 0, 1) if shape[ax] > 1)
    corner_specs = ((0, 0, 0), (0, db, 1), (dt, 0, 2), (dt, db, 3))
    has_rad = bool(hel_pairs or rhc_pairs)
    # Precompute bilinear elevation weights ((dt-it)*(db-ib), (dt-it)*ib, it*(db-ib), it*ib)
    elev_w = [((dt - it) * (db - ib), (dt - it) * ib, it * (db - ib), it * ib, (it * nb + ib) * ny)
              for it in range(nt) for ib in range(nb)]

    def _run_bnb(aa_init, hel_init, helc_init, rhc_init, hng_init, D_init, box_init, ny_cur: int, elev_cur, axes_cur, maxn: int, maxd: int):
        if USE_GMP_BNB and not has_rad:
            c_res = BNB_GMP.run_bnb_norad_gmp(
                aa_init, hng_init, box_init, r0, nt, nb, ny_cur, shape, axes_cur, maxn, maxd
            )
            if c_res is not None:
                return c_res
        dy_cur = ny_cur - 1
        n_ax_cur = len(axes_cur)
        iy_corners = (0,) if dy_cur == 0 else (0, dy_cur)
        stack = [(aa_init, hel_init, helc_init, rhc_init, hng_init, D_init, box_init, 0)]
        nodes = deep = 0
        while stack:
            aa, hel_rows, helc_rows, rhc_rows, hng_rows, D, box, dep = stack.pop()
            nodes += 1

            # 1) Classify Lorenz hinges: drop inactive (hi <= 0), fold always-active (lo >= 0) directly into aa!
            F0 = F1 = F2 = F3 = 0
            next_hng = []
            H0 = H1 = H2 = H3 = 0
            h_err = ht_span = hb_span = 0
            for h in hng_rows:
                w_i, v0, v1, v2, v3 = h
                lo_i = v0 if v0 < v1 else v1
                if v2 < lo_i: lo_i = v2
                if v3 < lo_i: lo_i = v3
                hi_i = v0 if v0 > v1 else v1
                if v2 > hi_i: hi_i = v2
                if v3 > hi_i: hi_i = v3
                if hi_i <= 0:
                    continue
                if lo_i >= 0:
                    F0 += w_i * v0; F1 += w_i * v1; F2 += w_i * v2; F3 += w_i * v3
                    continue
                next_hng.append(h)
                an = (hi_i << 8) // (hi_i - lo_i)
                wa = w_i * an
                H0 += wa * v0; H1 += wa * v1; H2 += wa * v2; H3 += wa * v3
                h_err += wa * (-lo_i)
                ht_span += w_i * (abs(v2 - v0) + abs(v3 - v1))
                hb_span += w_i * (abs(v1 - v0) + abs(v3 - v2))

            if F0 or F1 or F2 or F3:
                if ny_cur == 1:
                    for w00, w01, w10, w11, base in elev_cur:
                        delta = w00 * F0 + w01 * F1 + w10 * F2 + w11 * F3
                        if delta:
                            aa[base] += delta
                else:
                    for w00, w01, w10, w11, base in elev_cur:
                        delta = w00 * F0 + w01 * F1 + w10 * F2 + w11 * F3
                        if delta:
                            for idx in range(base, base + ny_cur):
                                aa[idx] += delta

            # 2) Positivity check (zero-Fraction pure-integer fast path when no radicals!)
            hinge_only_fail = False
            if not has_rad:
                if not next_hng:
                    if min(aa) >= 0:
                        deep = max(deep, dep)
                        continue
                else:
                    all_ok = True
                    if ny_cur == 1:
                        for w00, w01, w10, w11, base in elev_cur:
                            hj = w00 * H0 + w01 * H1 + w10 * H2 + w11 * H3
                            if (aa[base] << 8) + hj < 0:
                                hinge_only_fail = (aa[base] >= 0)
                                all_ok = False
                                break
                    else:
                        for w00, w01, w10, w11, base in elev_cur:
                            hj = w00 * H0 + w01 * H1 + w10 * H2 + w11 * H3
                            mn_y = min(aa[base:base + ny_cur])
                            if (mn_y << 8) + hj < 0:
                                hinge_only_fail = (mn_y >= 0)
                                all_ok = False
                                break
                    if all_ok:
                        deep = max(deep, dep)
                        continue

                # Exact integer corner upper-bound falsification check (zero Fractions, zero gcds!)
                for it_c, ib_c, c_idx in corner_specs:
                    jj = (it_c * nb + ib_c) * ny_cur
                    l_add = 0
                    for h in next_hng:
                        vc = h[1 + c_idx]
                        if vc > 0:
                            l_add += h[0] * vc
                    l_add *= dtdb
                    for iy in iy_corners:
                        if aa[jj + iy] + l_add < 0:
                            pt = [box[0][int(it_c > 0)], box[1][int(ib_c > 0)], box[2][int(iy > 0)], r0]
                            return {
                                "pass": False, "reason": "negative vertex",
                                "point": list(map(str, pt)), "nodes": nodes, "depth": dep,
                            }
            else:
                # General path with Hellinger and/or sqrt-RHC radicals (pure integer corner bounds + isqrt!)
                ks_hel = []
                ks_rhc = []
                const = Q(0)
                s_bits = 10 if dep < 12 else 16
                s_shift2 = 2 * s_bits
                s_den = 1 << s_bits

                if hel_pairs:
                    D2 = D * D
                    q_hel = 2 * D2
                    for (_, w), (v0, v1, v2, v3) in zip(hel_pairs, helc_rows):
                        lo_i = v0 if v0 < v1 else v1
                        if v2 < lo_i: lo_i = v2
                        if v3 < lo_i: lo_i = v3
                        hi_i = v0 if v0 > v1 else v1
                        if v2 > hi_i: hi_i = v2
                        if v3 > hi_i: hi_i = v3
                        lo2 = lo_i * lo_i
                        hi2 = hi_i * hi_i
                        low_sq = 0 if lo_i <= 0 <= hi_i else (lo2 if lo2 < hi2 else hi2)
                        high_sq = hi2 if hi2 > lo2 else lo2
                        mid_num = q_hel - (low_sq + high_sq)
                        if mid_num > 0:
                            p_sh = mid_num << s_shift2
                            m = isqrt(p_sh // q_hel)
                            if q_hel * m * m < p_sh:
                                m += 1
                            s = Q(m, s_den)
                        else:
                            s = Q(1, s_den)
                        ks_hel.append(w / (2 * s))
                        const += w * (1 + s * s) / (2 * s)

                for (_, w), (v0, v1, v2, v3) in zip(rhc_pairs, rhc_rows):
                    lo_i = v0 if v0 < v1 else v1
                    if v2 < lo_i: lo_i = v2
                    if v3 < lo_i: lo_i = v3
                    hi_i = v0 if v0 > v1 else v1
                    if v2 > hi_i: hi_i = v2
                    if v3 > hi_i: hi_i = v3
                    if hi_i <= 0:
                        ks_rhc.append(Q(0))
                    else:
                        mid_i = lo_i + hi_i
                        p_num, q_den = (mid_i, 2 * D) if mid_i > 0 else (hi_i, D)
                        p_sh = p_num << s_shift2
                        m = isqrt(p_sh // q_den)
                        if q_den * m * m < p_sh:
                            m += 1
                        s = Q(m, s_den)
                        ks_rhc.append(-w / (2 * s))
                        const += w * s / 2

                L_rad = lcm(
                    const.denominator,
                    *(k.denominator for k in ks_hel),
                    *(k.denominator for k in ks_rhc),
                    256 if next_hng else 1,
                )
                const_term = int(const * L_rad) * scale_aa * D
                kh_i = [int(k * L_rad) * scale_aa for k in ks_hel]
                B0 = B1 = B2 = B3 = 0
                for k, (v0, v1, v2, v3) in zip(ks_rhc, rhc_rows):
                    if k:
                        kr = int(k * L_rad) * W_den
                        B0 += kr * v0; B1 += kr * v1; B2 += kr * v2; B3 += kr * v3
                if next_hng:
                    hm = L_rad >> 8
                    B0 += hm * H0; B1 += hm * H1; B2 += hm * H2; B3 += hm * H3

                all_ok = True
                for j, (w00, w01, w10, w11, base) in enumerate(elev_cur):
                    hj = w00 * B0 + w01 * B1 + w10 * B2 + w11 * B3 - const_term
                    if kh_i:
                        for ki, hrow in zip(kh_i, hel_rows):
                            hj += ki * hrow[j]
                    mn_val = aa[base] if ny_cur == 1 else min(aa[base:base + ny_cur])
                    if mn_val * L_rad + hj < 0:
                        hinge_only_fail = (mn_val >= 0 and not has_rad)
                        all_ok = False
                        break
                if all_ok:
                    deep = max(deep, dep)
                    continue

                # Exact corner falsification check: skip any corner whose affine lower bound is already >= 0!
                D_aa = D * scale_aa
                B_corners = (B0, B1, B2, B3)
                for it_c, ib_c, c_idx in corner_specs:
                    jj = it_c * nb + ib_c
                    base = jj * ny_cur
                    hj_c = dtdb * B_corners[c_idx] - const_term
                    if kh_i:
                        for ki, hrow in zip(kh_i, hel_rows):
                            hj_c += ki * hrow[jj]
                    if all(aa[base + iy] * L_rad + hj_c >= 0 for iy in iy_corners):
                        continue
                    h_sub = sum(
                        (w * sqrtlo(max(Q(0), Q(1) - Q(row[jj], D)), bits=60) for (_, w), row in zip(hel_pairs, hel_rows)),
                        Q(0),
                    )
                    r_sub = sum(
                        (w * sqrtlo(max(Q(0), Q(rc[c_idx], D)), bits=60) for (_, w), rc in zip(rhc_pairs, rhc_rows)),
                        Q(0),
                    )
                    l_add_i = 0
                    for h in next_hng:
                        vc = h[1 + c_idx]
                        if vc > 0:
                            l_add_i += h[0] * vc
                    l_add = Q(l_add_i, D * W_den) if l_add_i else Q(0)
                    for iy in iy_corners:
                        if aa[base + iy] * L_rad + hj_c >= 0:
                            continue
                        upper = Q(aa[base + iy], D_aa) + l_add - h_sub - r_sub
                        if upper < 0:
                            pt = [box[0][int(it_c > 0)], box[1][int(ib_c > 0)], box[2][int(iy > 0)], r0]
                            return {
                                "pass": False, "reason": "negative vertex",
                                "point": list(map(str, pt)), "nodes": nodes, "depth": dep,
                            }

            if dep >= maxd or nodes >= maxn:
                cand = [sum(box[j]) / 2 for j in range(3)] + [r0]
                return {
                    "pass": False, "reason": "subdivision limit",
                    "nodes": nodes, "depth": dep, "candidate_point": list(map(str, cand)),
                }

            if hinge_only_fail and next_hng and (dep & 3) != 3:
                if ht_span > hb_span and shape[0] > 1:
                    ax = 0
                elif hb_span > ht_span and shape[1] > 1:
                    ax = 1
                elif shape[0] > 1 and shape[1] > 1:
                    ax = 0 if (dep & 1) == 0 else 1
                else:
                    ax = axes_cur[dep % n_ax_cur]
            else:
                ax = axes_cur[dep % n_ax_cur]
            power = shape[ax] - 1
            al, ar = _fast_split_3d(aa, nt, nb, ny_cur, ax)

            # Split Hellinger rows (if any)
            hel_l, hel_r = [], []
            helc_l, helc_r = [], []
            if hel_rows:
                if ax == 2:
                    for row in hel_rows:
                        zz = [v << power for v in row]
                        hel_l.append(zz); hel_r.append(zz)
                    for v0, v1, v2, v3 in helc_rows:
                        zc = (v0 << power, v1 << power, v2 << power, v3 << power)
                        helc_l.append(zc); helc_r.append(zc)
                elif ax == 0:
                    sh = power - 1
                    for row in hel_rows:
                        ll, rr = C.split(row, ashape, ax)
                        hel_l.append(ll); hel_r.append(rr)
                    for v0, v1, v2, v3 in helc_rows:
                        m0 = (v0 + v2) << sh; m1 = (v1 + v3) << sh
                        helc_l.append((v0 << power, v1 << power, m0, m1))
                        helc_r.append((m0, m1, v2 << power, v3 << power))
                else:
                    sh = power - 1
                    for row in hel_rows:
                        ll, rr = C.split(row, ashape, ax)
                        hel_l.append(ll); hel_r.append(rr)
                    for v0, v1, v2, v3 in helc_rows:
                        m0 = (v0 + v1) << sh; m1 = (v2 + v3) << sh
                        helc_l.append((v0 << power, m0, v2 << power, m1))
                        helc_r.append((m0, v1 << power, m1, v3 << power))

            # Split bilinear 4-tuples for RHC and surviving crossing Lorenz hinges (2 adds + 4 shifts!)
            rhc_l, rhc_r = [], []
            hng_l, hng_r = [], []
            if ax == 2:
                if rhc_rows:
                    for v0, v1, v2, v3 in rhc_rows:
                        z = (v0 << power, v1 << power, v2 << power, v3 << power)
                        rhc_l.append(z); rhc_r.append(z)
                if next_hng:
                    for w_i, v0, v1, v2, v3 in next_hng:
                        z = (w_i, v0 << power, v1 << power, v2 << power, v3 << power)
                        hng_l.append(z); hng_r.append(z)
            elif ax == 0:
                sh = power - 1
                for v0, v1, v2, v3 in rhc_rows:
                    m0 = (v0 + v2) << sh; m1 = (v1 + v3) << sh
                    rhc_l.append((v0 << power, v1 << power, m0, m1))
                    rhc_r.append((m0, m1, v2 << power, v3 << power))
                for w_i, v0, v1, v2, v3 in next_hng:
                    m0 = (v0 + v2) << sh; m1 = (v1 + v3) << sh
                    hng_l.append((w_i, v0 << power, v1 << power, m0, m1))
                    hng_r.append((w_i, m0, m1, v2 << power, v3 << power))
            else:
                sh = power - 1
                for v0, v1, v2, v3 in rhc_rows:
                    m0 = (v0 + v1) << sh; m1 = (v2 + v3) << sh
                    rhc_l.append((v0 << power, m0, v2 << power, m1))
                    rhc_r.append((m0, v1 << power, m1, v3 << power))
                for w_i, v0, v1, v2, v3 in next_hng:
                    m0 = (v0 + v1) << sh; m1 = (v2 + v3) << sh
                    hng_l.append((w_i, v0 << power, m0, v2 << power, m1))
                    hng_r.append((w_i, m0, v1 << power, m1, v3 << power))

            mid = sum(box[ax]) / 2
            D_next = D << power
            bx_l = list(box); bx_l[ax] = (box[ax][0], mid)
            bx_r = list(box); bx_r[ax] = (mid, box[ax][1])
            stack.append((al, hel_l, helc_l, rhc_l, hng_l, D_next, tuple(bx_l), dep + 1))
            stack.append((ar, hel_r, helc_r, rhc_r, hng_r, D_next, tuple(bx_r), dep + 1))

        return {"pass": True, "depth": deep, "nodes": nodes, "shape": shape}

    # Exact 2D y-Bernstein projection fast path (up to 2 pure y-bisections): only on narrow non-radical
    # y-segments (e.g. Taylor-3 segments for exp_y/erf_lin) where y-variation is small; closes ~90% of
    # narrow segments in 2D without hurting wide-y or radical segments!
    if ny > 1 and not has_rad and (box0[2][1] - box0[2][0]) <= Q(1, 2):
        axes_2d = tuple(ax for ax in (0, 1) if shape[ax] > 1)
        if axes_2d:
            elev_2d = [(w00, w01, w10, w11, j) for j, (w00, w01, w10, w11, _) in enumerate(elev_w)]

            def _try_2d_proj(aa_c, hel_c, helc_c, rhc_c, hng_c, D_c, box_c, y_dep: int):
                aa_2d = [min(aa_c[base:base + ny]) for _, _, _, _, base in elev_w]
                r2d = _run_bnb(aa_2d, hel_c, helc_c, rhc_c, hng_c, D_c, box_c, 1, elev_2d, axes_2d, min(maxnodes, 2500), min(maxdepth, 26))
                if r2d["pass"]:
                    return r2d["nodes"], r2d["depth"], (r2d.get("bnb_engine") == "gmp")
                if y_dep >= 2:
                    return None
                al_y, ar_y = _fast_split_3d(aa_c, nt, nb, ny, 2)
                hel_s = [[v << dy for v in row] for row in hel_c] if hel_c else []
                helc_s = [(v0 << dy, v1 << dy, v2 << dy, v3 << dy) for v0, v1, v2, v3 in helc_c] if helc_c else []
                rhc_s = [(v0 << dy, v1 << dy, v2 << dy, v3 << dy) for v0, v1, v2, v3 in rhc_c] if rhc_c else []
                hng_s = [(w_i, v0 << dy, v1 << dy, v2 << dy, v3 << dy) for w_i, v0, v1, v2, v3 in hng_c] if hng_c else []
                D_s = D_c << dy
                ym = (box_c[2][0] + box_c[2][1]) / 2
                bx_l = (box_c[0], box_c[1], (box_c[2][0], ym), box_c[3])
                bx_r = (box_c[0], box_c[1], (ym, box_c[2][1]), box_c[3])
                res_l = _try_2d_proj(al_y, hel_s, helc_s, rhc_s, hng_s, D_s, bx_l, y_dep + 1)
                if res_l is None:
                    return None
                res_r = _try_2d_proj(ar_y, hel_s, helc_s, rhc_s, hng_s, D_s, bx_r, y_dep + 1)
                if res_r is None:
                    return None
                return res_l[0] + res_r[0], max(res_l[1], res_r[1]), (res_l[2] or res_r[2])

            p2d = _try_2d_proj(AA, HEL0, HELC0, RHC0, HNG0, common, box0, 0)
            if p2d is not None:
                out2d = {"pass": True, "depth": p2d[1], "nodes": p2d[0], "shape": shape, "proj_2d": True}
                if p2d[2]:
                    out2d["bnb_engine"] = "gmp"
                return out2d

    return _run_bnb(AA, HEL0, HELC0, RHC0, HNG0, common, box0, ny, elev_w, axes, maxnodes, maxdepth)


# ---------------------------------------------------------------------------
# 6. Full box verifier API
# ---------------------------------------------------------------------------

def verify(cert: dict, maxnodes: int = 40000, c_order: tuple[int, ...] = (-1, 0, 1)) -> dict:
    """Zero-float standalone verification of one exact q=9 box certificate."""
    if type(cert.get("q")) is not int or cert.get("q") != 9:
        raise ArithmeticError(f"exact_q9.verify requires integer q == 9, got {cert.get('q')!r}")
    if set(c_order) != {-1, 0, 1} or len(c_order) != 3:
        raise ArithmeticError(f"Invalid c_order: {c_order}")
    R = list(_pair_exact(cert["R"], "R"))
    BB = list(_pair_exact(cert["B"], "B"))
    VV = list(_pair_exact(cert["V"], "V"))
    r0 = _q_exact(cert["r0"], "r0")
    K = _q_exact(cert.get("Y", 6), "Y")
    if not (Q(3, 20) <= R[0] <= R[1] <= r0 <= Q(99, 100)):
        raise ArithmeticError(f"Invalid rho box: {R}, r0={r0}")
    if not (0 <= BB[0] <= BB[1] <= Q(15, 16) and 0 <= VV[0] <= VV[1] <= Q(29, 32) and K > 0):
        raise ArithmeticError(f"Invalid source box: B={BB}, V={VV}, Y={K}")

    # Check exact box exclusion first (w1_range, source_parseval, island_khintchine, refined, stein97, fourier_w1d)
    if "excluded" in cert:
        excl = cert["excluded"]
        if excl not in LEGAL_EXCLUSIONS:
            raise ArithmeticError(f"Unknown exclusion class: {excl!r}")
    else:
        excl = None
    B_str = (str(BB[0]), str(BB[1]))
    V_str = (str(VV[0]), str(VV[1]))
    if excl == "w1_range":
        if not (BB[1] * BB[1] + VV[1] < Q(2, 5) or BB[0] * BB[0] + VV[0] > Q(29, 32)):
            return {"pass": False, "reason": "false w1_range exclusion"}
        return {"pass": True, "excluded": "w1_range"}
    if excl == "source_parseval":
        if not (BB[0] + VV[0] > Q(1)):
            return {"pass": False, "reason": "false source_parseval exclusion"}
        return {"pass": True, "excluded": "source_parseval"}
    if excl == "island_khintchine":
        if ISL.exclusion(B_str, V_str) is None:
            return {"pass": False, "reason": "false island_khintchine exclusion"}
        return {"pass": True, "excluded": "island_khintchine"}
    if excl == "refined":
        if not REF.exclusion(B_str, V_str):
            return {"pass": False, "reason": "false refined exclusion"}
        return {"pass": True, "excluded": "refined"}
    if excl == "stein97":
        if not S97.exclusion(B_str, V_str):
            return {"pass": False, "reason": "false stein97 exclusion"}
        return {"pass": True, "excluded": "stein97"}
    if excl == "fourier_w1d":
        b_t, v_t = B_str, V_str
        wt_mode = _w1d_tilt_exact(cert.get("w1d_tilt", 0))
        if wt_mode == 4:
            ok_excl = W1D.certify_ey4_w1d_tilted_v3_arb(b_t, v_t)[0] < 0
        elif wt_mode == 3:
            ok_excl = W1D.certify_ey4_w1d_tilted_v2_arb(b_t, v_t)[0] < 0
        elif wt_mode in (1, 2):
            ok_excl = W1D.certify_ey4_w1d_tilted_arb(b_t, v_t, use_cos2pi=(wt_mode == 2))[0] < 0
        else:
            ok_excl = W1D.certify_w1d_box_arb(b_t, v_t) < 0
        if not ok_excl:
            return {"pass": False, "reason": "false fourier_w1d exclusion"}
        return {"pass": True, "excluded": "fourier_w1d"}

    expectation = anchor_expectation_q9(cert)
    if not expectation["pass"]:
        return dict(expectation, reason="anchored expectation gap")

    t, b, y, r = [variable(i) for i in range(4)]
    a = (2 * t - 1) * (1 - b)
    hel_args = [a - b, a + b, 2 * b - 1, a - r0 * b, a + r0 * b]

    start = time.time()
    proofs = []
    for c in c_order:
        pp, bd, hel_weights, rhc_specs, hinge_specs, ep3, exp_y, erf_lin = combined_q9(cert, c)
        # Pre-split [0, K] at exact active Eaton-Pinelis thresholds so every segment is exact polynomial!
        base_knots = sorted(set([Q(0), K] + [t_q for t_q, _ in ep3]))
        has_smooth = bool(exp_y or erf_lin)
        if not has_smooth:
            seg_proofs = []
            for s_idx in range(len(base_knots) - 1):
                ya, yb = base_knots[s_idx], base_knots[s_idx + 1]
                pp_seg = pp
                for t_q, wt in ep3:
                    if t_q <= ya:
                        pp_seg += wt * ((y - t_q) ** 3)
                bounds = [(0, 1), (0, 1), (ya, yb), (r0, r0)]
                zz = positive_q9(pp_seg, hel_args, hel_weights, rhc_specs, hinge_specs, bounds, maxnodes=maxnodes)
                if not zz["pass"]:
                    return dict(zz, source=c, part=f"compact[{ya},{yb}]", seconds=time.time() - start)
                seg_proofs.append({"y_range": [str(ya), str(yb)], **zz})

            # Unbounded Y >= K tail: all active t_q < K, so (y - t_q)_+^3 == (y - t_q)^3 identically!
            pp_tail = pp
            for t_q, wt in ep3:
                pp_tail += wt * ((y - t_q) ** 3)
            tail = []
            max_dy = max((k[2] for k in pp_tail.p), default=0)
            for j in range(1, max_dy + 1):
                zt = C.positive(C.tail_coeff(pp_tail, K, j), [(0, 1), (0, 1), (0, 0), (r0, r0)], axes=(0, 1), maxnodes=maxnodes)
                if not zt["pass"]:
                    return dict(zt, source=c, part=f"tail{j}", seconds=time.time() - start)
                tail.append(zt)
            proofs.append({"compact": seg_proofs, "tail": tail})
        else:
            # Smooth exp(-g*y^2) and linear self-adjoint erf(beta*y) cuts via adaptive exact Taylor-3 + arb remainder!
            exp_terms = tuple((g_q, wp_q - wn_q) for g_q, wp_q, wn_q in exp_y if wp_q != wn_q)
            erf_terms = tuple((b_q, wp_q - wn_q) for b_q, wp_q, wn_q in erf_lin if wp_q != wn_q)
            segs_in = list(zip(base_knots[:-1], base_knots[1:]))
            seg_proofs = []
            while segs_in:
                ya, yb = segs_in.pop(0)
                ym_q, q1d, qa, dq = taylor3_lower_on_seg_arb(
                    ya, yb, c, exp_terms, erf_terms, R[0], R[1], VV[0], VV[1]
                )
                if dq > Q(1, 1000) and (yb - ya) > Q(1, 256):
                    mid = (ya + yb) / 2
                    segs_in.insert(0, (mid, yb))
                    segs_in.insert(0, (ya, mid))
                    continue
                pp_seg = pp - dq
                for t_q, wt in ep3:
                    if t_q <= ya:
                        pp_seg += wt * ((y - t_q) ** 3)
                dy_p = y - ym_q
                dy2 = dy_p * dy_p
                dy3 = dy2 * dy_p
                if any(q1d):
                    pp_seg += q1d[0] + q1d[1] * dy_p + q1d[2] * dy2 + q1d[3] * dy3
                if any(qa):
                    pp_seg += a * (qa[0] + qa[1] * dy_p + qa[2] * dy2 + qa[3] * dy3)
                bounds = [(0, 1), (0, 1), (ya, yb), (r0, r0)]
                zz = positive_q9(pp_seg, hel_args, hel_weights, rhc_specs, hinge_specs, bounds, maxnodes=maxnodes)
                if not zz["pass"]:
                    if dq > Q(1, 25000) and (yb - ya) > Q(1, 256):
                        mid = (ya + yb) / 2
                        segs_in.insert(0, (mid, yb))
                        segs_in.insert(0, (ya, mid))
                        continue
                    return dict(zz, source=c, part=f"compact[{ya},{yb}]", seconds=time.time() - start)
                seg_proofs.append({"y_range": [str(ya), str(yb)], **zz})

            # Unbounded Y >= K tail: certify exact tail remainder + j=0 floor + j=1..max_dy derivatives!
            old_dps = ctx.dps
            ctx.dps = 40
            try:
                K_a = M.q_to_arb(K)
                tail_err_a = arb(0)
                for g_q, _, wn_q in exp_y:
                    if wn_q > 0:
                        tail_err_a += M.q_to_arb(wn_q) * (-M.q_to_arb(g_q) * K_a * K_a).exp()
                for b_q, wp_q, wn_q in erf_lin:
                    w_abs = wp_q + wn_q
                    if w_abs > 0:
                        ba = M.q_to_arb(b_q)
                        err_c = (ba * K_a).erfc()
                        if c != 0:
                            bra = erf_beta_star_arb(b_q, R[0], R[1], VV[0], VV[1])
                            err_c += (bra * K_a).erfc()
                        tail_err_a += M.q_to_arb(w_abs) * err_c
                if not tail_err_a.is_finite():
                    raise ArithmeticError(f"Non-finite tail_err_a in verify(): {tail_err_a}")
                tail_err_q = Q(0) if bool(arb(tail_err_a.upper()) <= 0) else _arb_upper_to_q_safe(tail_err_a, bits=24)
            finally:
                ctx.dps = old_dps

            pp_tail = pp
            for t_q, wt in ep3:
                pp_tail += wt * ((y - t_q) ** 3)
            sum_erf_net = sum((wnet for _, wnet in erf_terms), Q(0))
            pp_j0 = C.tail_coeff(pp_tail, K, 0) + sum_erf_net * (a - c) - tail_err_q
            zz_t0 = positive_q9(pp_j0, hel_args, hel_weights, rhc_specs, hinge_specs, [(0, 1), (0, 1), (0, 0), (r0, r0)], maxnodes=maxnodes)
            if not zz_t0["pass"]:
                return dict(zz_t0, source=c, part="tail0", seconds=time.time() - start)
            tail = [zz_t0]
            max_dy = max((k[2] for k in pp_tail.p), default=0)
            for j in range(1, max_dy + 1):
                zt = C.positive(C.tail_coeff(pp_tail, K, j), [(0, 1), (0, 1), (0, 0), (r0, r0)], axes=(0, 1), maxnodes=maxnodes)
                if not zt["pass"]:
                    return dict(zt, source=c, part=f"tail{j}", seconds=time.time() - start)
                tail.append(zt)
            proofs.append({"compact": seg_proofs, "tail": tail})

    return {"pass": True, "proofs": proofs, "expectation": expectation, "seconds": time.time() - start}


if __name__ == "__main__":
    import argparse
    ap = argparse.ArgumentParser()
    ap.add_argument("path", help="JSON file containing one q=9 cert or list of certs")
    ap.add_argument("--falsify", action="store_true", help="Tamper h[0] to verify rejection")
    args = ap.parse_args()
    data = json.loads(Path(args.path).read_text(), parse_float=_reject_json_float)
    certs = data if isinstance(data, list) else data.get("boxes", [data])
    for i, cert in enumerate(certs):
        if args.falsify and "h" in cert:
            cert["h"][0] = str(Q(cert["h"][0]) - 1000)
        res = verify(cert)
        if not res["pass"]:
            print(f"FAIL box {i}: {res}")
            raise SystemExit(1)
        print(f"PASS box {i}: gap={res.get('expectation', {}).get('upper_gap', res.get('excluded'))} ({res.get('seconds', 0.0):.2f}s)")
    print("ALL BOXES VERIFIED.")
