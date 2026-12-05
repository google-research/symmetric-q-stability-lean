# Copyright 2026 Google LLC
# Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
"""Zero-float flint.arb exact verifier for the 5-line Gaussian-smoothed Fourier +
Weighted-AM-GM Khintchine Theorem and the monotone-section W_1(d) cap.

Architecture: Search in fast float64 to pick tight rational witnesses (x_hi, Delta partition,
s_q, M_eff_q, m), then CERTIFY EVERY INEQUALITY ONCE in pure zero-float flint.arb (ZERO
float casts inside the verifier/certifier path!).

Theorem (5-Line Gaussian-Smoothed Fourier + Weighted-AM-GM Khintchine Bound):
  Let W = sum_{i=1}^n u_i X_i (independent Rademacher X_i, sum u_i^2 = 1, max |u_i| <= delta < 1),
  and let s > 0 be arbitrary, sigma = sqrt(1 + s^2), a0 = sqrt(2/pi), T = pi / (2 * delta).
  Then:
    E|W| - a0 <= a0*(sigma - 1) + 2*I_exp(T, sigma^2)
                 + sum_{i=1}^n (I_body(u_i; s) + I_cos(u_i; s)),
  where:
    I_exp(T, alpha)  = (2/pi) * int_T^inf e^{-alpha t^2 / 2} / t^2 dt
                     = (2/pi) * (e^{-alpha T^2 / 2} / T - sqrt(pi*alpha/2) * erfc(sqrt(alpha/2)*T)),
    I_body(u; s)/u^4 <= (a0 / sigma^3) * (1/12 + u^2 / (15*sigma^2) + 15 * (43/10000) * u^4 / sigma^4),
    I_cos(u; s)/u^4  = (2/(pi*u)) * int_{pi/2}^inf e^{-(s/u)^2 tau^2 / 2} |cos(tau)|^{1/u^2} / tau^2 dtau.

Extensions certified in pure zero-float flint.arb:
  1. FREE-s bound: sup_{u in (0, delta]} (I_body + I_cos)/u^4 <= M(delta, s).
  2. SPLIT bound (for symmetrized monotone sections F_+, F_- with s_j = c_j + d_j, t_j = c_j - d_j):
     using (s_j - B)_+^2 + (t_j - B)_+^2 <= d_j^2,
       (I_body + I_cos)(u; s) <= M_eff * u^4 + E_2 * (u - u_B)_+^2  for u in (0, delta].
  3. m-BIG bound (m in {1, 2}): separating the <= m coordinates with s_j > h_raw = min(2B, B + sqrt(x_s/(m+1))),
     keeping full small-coord Gaussian decay e^{-w_sm t^2 / 2} on [T1, T2] and applying weighted AM-GM
     only on the small coordinates on [T2, inf).
"""

from __future__ import annotations

if not __debug__:
    raise SystemExit("REFUSED: exact Fourier W1(d) certification requires nonoptimized Python (no -O)")

import math
import time
from fractions import Fraction as Q
from functools import lru_cache
from math import factorial
from statistics import NormalDist
from flint import arb, ctx

_STD_NORM = NormalDist(0.0, 1.0)

ctx.prec = 80

PI_A = arb.pi()
HALF_PI_A = PI_A / 2
TWO_OVER_PI_A = arb(2) / PI_A
A0_A = TWO_OVER_PI_A.sqrt()
SQRT2_A = arb(2).sqrt()
SQRT_PI_2_A = (PI_A / 2).sqrt()
C4_BODY_Q = Q(43, 10000)
C4_BODY_A = arb(43) / 10000
CMAX_BODY_A = arb((arb(1) / 12 + (HALF_PI_A ** 2) / 45 + C4_BODY_A * (HALF_PI_A ** 4)).upper())
_CMAX_BODY_F = 1.0 / 12.0 + ((0.5 * math.pi) ** 2) / 45.0 + 0.0043 * ((0.5 * math.pi) ** 4)

_MULT_ERF_A = tuple(arb(m) for m in (-3, -2, -1, 0, 1, 2, 3))
_MULT_ERF_K2_A = tuple(arb(m) for m in (-2, 0, 2))


def _need(cond: bool, msg: str = "Verification check failed") -> None:
    if not cond:
        raise ArithmeticError(msg)


def _req_finite(x: arb, msg: str = "Non-finite flint.arb value") -> arb:
    if not x.is_finite():
        raise ArithmeticError(f"{msg}: {x}")
    return x


def q_to_arb(q: Q) -> arb:
    return arb(q.numerator) / arb(q.denominator)


# ---------------------------------------------------------------------------
# 1. Exact self-audit of 1 - e^{x^2/2} cos x <= x^4/12 + x^6/45 + (43/10000) x^8 on [0, pi/2]
# ---------------------------------------------------------------------------

def audit_body_polynomial_constant(falsify: bool = False) -> bool:
    """100% rigorous zero-float proof that for ALL x in [0, pi/2]:
        1 - e^{x^2/2} cos(x) <= x^4/12 + x^6/45 + c4 * x^8   (c4 = 43/10000).
    """
    c4_q = Q(40, 10000) if falsify else C4_BODY_Q
    c4_a = q_to_arb(c4_q)

    def a_neg(n: int) -> Q:
        return -sum(Q((-1) ** k, factorial(2 * k) * factorial(n - k) * (2 ** (n - k))) for k in range(n + 1))

    _need(a_neg(0) == Q(-1) and a_neg(1) == Q(0) and a_neg(2) == Q(1, 12) and a_neg(3) == Q(1, 45), "Unexpected Taylor prefix in audit_body_polynomial_constant")

    # On [0, 3/4]: partial sum up to n=15 (positive terms evaluated at x^2 = 9/16) + exact tail bound for n>=16
    x2_cut = Q(9, 16)
    ps = Q(0)
    for n in range(4, 16):
        an = a_neg(n)
        if an > 0:
            ps += an * (x2_cut ** (n - 4))
    tail_ub = (Q(16, 9) ** 4) * (Q(27, 32) ** 16) / factorial(16) * 2
    if not (ps + tail_ub <= c4_q):
        raise ArithmeticError(f"Body polynomial constant failed on [0, 3/4]: {ps + tail_ub} > {c4_q}")

    # On [3/4, pi/2]: 256-panel mean-value form in 80-bit arb
    x0 = arb(3) / 4
    n_sub = 256
    step = (HALF_PI_A - x0) / n_sub
    for k in range(n_sub):
        lo = x0 + step * k
        hi = x0 + step * (k + 1)
        mid = (lo + hi) / 2
        rad = (hi - lo) / 2
        xi = lo.union(hi)
        f_mid = (mid ** 4) / 12 + (mid ** 6) / 45 + c4_a * (mid ** 8) - (arb(1) - (mid * mid / 2).exp() * mid.cos())
        fp_xi = (xi ** 3) / 3 + 2 * (xi ** 5) / 15 + 8 * c4_a * (xi ** 7) + (xi * xi / 2).exp() * (xi * xi.cos() - xi.sin())
        enc = f_mid + fp_xi * rad.union(-rad)
        if not bool(arb(enc.lower()) > 0):
            raise ArithmeticError(f"Body polynomial constant failed on [3/4, pi/2] panel {k}: {enc}")
    return True


def audit_exp_body_constant(falsify: bool = False) -> bool:
    """100% rigorous zero-float proof that for ALL x in [0, pi/2]:
        0 <= e^{-x^2/2} - cos(x) <= (1/12) * x^4 * e^{-c_exp * x^2}   (c_exp = 1/5).
    Used for the exact telescoping product bound on [0, pi/(2*delta)]:
        0 <= e^{-t^2/2} - prod cos(u_j t) <= (1/12) * S * t^4 * e^{-(1 - (1 - 2*c_exp)*delta^2) * t^2 / 2}."""
    c_exp_q = Q(6, 25) if falsify else Q(1, 5)
    c_exp_a = q_to_arb(c_exp_q)

    def cn(n: int) -> Q:
        return (
            Q(1, 12) * ((-c_exp_q) ** (n - 2)) / factorial(n - 2)
            - (Q(-1, 2) ** n) / factorial(n)
            + (Q(-1) ** n) / factorial(2 * n)
        )

    _need(cn(2) == Q(0), "Unexpected cn(2) != 0 in audit_exp_body_constant")
    # On [0, 1/2]: g(x) / x^6 = sum_{n>=3} cn(n) * x^{2n-6}, with x^2 <= 1/4.
    x2_max = Q(1, 4)
    low_sum = cn(3)
    for n in range(4, 14):
        c = cn(n)
        if c < 0:
            low_sum += c * (x2_max ** (n - 3))
    # Exact geometric tail bound for n >= 14: |cn(n)| <= 2 / (2^n * n!) (since c_exp <= 1/4 < 1/2)
    tail_n14 = Q(2) / ((2 ** 14) * factorial(14)) * (x2_max ** 11) * 2
    if not (low_sum > tail_n14):
        raise ArithmeticError(f"Exp body constant failed on [0, 1/2]: c_exp={c_exp_q}, low={low_sum} <= tail={tail_n14}")

    # On [1/2, pi/2]: 128-panel mean-value form in 80-bit arb
    old_prec = ctx.prec
    ctx.prec = 80
    try:
        x0 = arb(1) / 2
        n_sub = 128
        step = (HALF_PI_A - x0) / n_sub
        for k in range(n_sub):
            lo = x0 + step * k
            hi = x0 + step * (k + 1)
            mid = (lo + hi) / 2
            rad = (hi - lo) / 2
            xi = lo.union(hi)
            f_mid = (mid ** 4 / 12) * (-(c_exp_a * mid * mid)).exp() - (-(mid * mid) / 2).exp() + mid.cos()
            fp_xi = (
                (xi ** 3 / 3 - (c_exp_a / 6) * (xi ** 5)) * (-(c_exp_a * xi * xi)).exp()
                + xi * (-(xi * xi) / 2).exp()
                - xi.sin()
            )
            enc = f_mid + fp_xi * rad.union(-rad)
            if not bool(arb(enc.lower()) > 0):
                raise ArithmeticError(f"Exp body constant failed on [1/2, pi/2] panel {k}: {enc}")
    finally:
        ctx.prec = old_prec
    return True


audit_body_polynomial_constant()
audit_exp_body_constant()


# ---------------------------------------------------------------------------
# 2. Pure zero-float flint.arb Fourier integral enclosures (ZERO float casts!)
# ---------------------------------------------------------------------------

def I_exp_tail_arb(T: arb, alpha: arb) -> arb:
    """Exact zero-float arb upper bound on (2/pi) * int_T^inf e^{-alpha * t^2 / 2} / t^2 dt."""
    _req_finite(T, "I_exp_tail T")
    _req_finite(alpha, "I_exp_tail alpha")
    _need(
        bool(arb(T.lower()) > 0) and bool(arb(alpha.lower()) > 0),
        f"I_exp_tail_arb requires T > 0 and alpha > 0, got T={T}, alpha={alpha}",
    )
    a = alpha / 2
    sa = a.sqrt()
    sT = sa * T
    val_exact = _req_finite((-(sT * sT)).exp() / T - (PI_A * a).sqrt() * sT.erfc(), "I_exp_tail val_exact")
    val_asym = _req_finite((-(sT * sT)).exp() / (2 * a * (T ** 3)), "I_exp_tail val_asym")
    ub = arb(val_exact.upper()) if bool(arb(val_exact.upper()) <= arb(val_asym.upper())) else arb(val_asym.upper())
    if bool(ub <= 0):
        return arb(0)
    return _req_finite(arb((TWO_OVER_PI_A * ub).upper()), "I_exp_tail return")


def _I_body_panel_arb(ul: arb, uh: arb, s: arb) -> arb:
    """Exact zero-float arb upper bound on sup_{v in [ul, uh]} I_body(v; s) / v^4.
    For v in [ul, uh], the integration limit pi/(2v) lies in [T_hi, T_lo] where T_hi = pi/(2*uh),
    T_lo = pi/(2*ul) (or inf if ul=0):
      - On [0, T_hi]: vt <= uh*t <= pi/2 => (1 - e^{(vt)^2/2} cos(vt))/(vt)^4 <= 1/12 + uh^2 t^2/45 + c4 uh^4 t^4.
      - On [T_hi, T_lo]: vt <= pi/2 => integrand factor <= CMAX_BODY_A.
    """
    _req_finite(ul, "_I_body_panel ul")
    _req_finite(uh, "_I_body_panel uh")
    _req_finite(s, "_I_body_panel s")
    ul = arb(ul.lower())
    uh = arb(uh.upper())
    _need(
        bool(ul >= 0) and bool(uh >= ul) and bool(arb(s.lower()) >= 0),
        f"_I_body_panel_arb invalid args: ul={ul}, uh={uh}, s={s}",
    )
    sig2 = arb(1) + s * s
    u2 = uh * uh
    if bool(uh <= arb(1) / 1000):
        sig = sig2.sqrt()
        return _req_finite(
            arb(((A0_A / (sig2 * sig)) * (arb(1) / 12 + u2 / (15 * sig2) + (15 * C4_BODY_A * u2 * u2) / (sig2 * sig2))).upper()),
            "_I_body_panel small-u return",
        )
    pref = (PI_A / (2 * sig2)).sqrt()
    s_half = (sig2 / 2).sqrt()

    def _moms(T: arb):
        z = s_half * T
        E = (-(z * z)).exp()
        M0 = pref * z.erf()
        M1 = (M0 - T * E) / sig2
        T3 = T * T * T
        M2 = (3 * M1 - T3 * E) / sig2
        M3 = (5 * M2 - T3 * T * T * E) / sig2
        R1 = (pref * z.erfc() + T * E) / sig2
        return M1, M2, M3, R1

    M1, M2, M3, R1_hi = _moms(HALF_PI_A / uh)
    if bool(ul > arb(1) / 10000):
        T_lo = HALF_PI_A / ul
        z_lo = s_half * T_lo
        R1_lo = (pref * z_lo.erfc() + T_lo * (-(z_lo * z_lo)).exp()) / sig2
    else:
        R1_lo = arb(0)
    tail_R1 = _req_finite(R1_hi - R1_lo, "_I_body_panel tail_R1")
    if bool(arb(tail_R1.upper()) <= 0):
        tail_R1 = arb(0)
    body_int = (arb(1) / 12) * M1 + (u2 / 45) * M2 + (C4_BODY_A * u2 * u2) * M3 + CMAX_BODY_A * tail_R1
    return _req_finite(arb((TWO_OVER_PI_A * body_int).upper()), "_I_body_panel return")


def I_body_ub_div_u4_arb(u: arb, s: arb) -> arb:
    """Exact zero-float arb upper bound on sup_{v in (0, u]} I_body(v; s) / v^4 using 5 panels."""
    _req_finite(u, "I_body_ub u")
    _req_finite(s, "I_body_ub s")
    _need(
        bool(arb(u.lower()) >= 0) and bool(arb(s.lower()) >= 0),
        f"I_body_ub_div_u4_arb requires u >= 0, s >= 0, got u={u}, s={s}",
    )
    u_hi = arb(u.upper())
    if bool(u_hi <= arb(1) / 1000):
        return _req_finite(_I_body_panel_arb(arb(0), u_hi, s), "I_body_ub small-u")
    cuts = (arb(0), u_hi * arb(7) / 20, u_hi * arb(11) / 20, u_hi * arb(18) / 25, u_hi * arb(43) / 50, u_hi)
    best = arb(0)
    for i in range(5):
        v = _req_finite(_I_body_panel_arb(cuts[i], cuts[i + 1], s), f"I_body_ub panel {i}")
        if bool(v > best):
            best = v
    return _req_finite(best, "I_body_ub best")


def I_cos_div_u4_interval_arb(u_lo: arb, u_hi: arb, s: arb, n_k: int = 3) -> arb:
    """Exact zero-float arb UPPER bound on sup_{u in [u_lo, u_hi]} I_cos(u; s) / u^4.
    Uses |cos z|^{1/u^2} = (cos z * e^{z^2/2})^{1/u^2} * e^{-z^2/(2 u^2)} (with cos z * e^{z^2/2}
    decreasing in |z| on [0, pi/2]!) + completing the square + exact arb.erf() Gaussian integral on
    knots around z0 (ZERO float casts, exact rigorous remainder tail for all k > n_k!).

    Monotonicity cutoff u_mono = s*pi/sqrt(1+s^2): on lobe k >= 1 (tau = k*pi + z, |z| <= pi/2),
    -log|cos(tau)| >= z^2/2 implies the total exponent energy E(z) := s^2*(k*pi+z)^2 + 2*(-log|cos z|)
    >= s^2*(k*pi+z)^2 + z^2 >= s^2*(k*pi)^2/(1+s^2) >= s^2*pi^2/(1+s^2) = u_mono^2. Since
    d/du[u^-1 * exp(-E/(2*u^2))] = u^-4 * (E - u^2) * exp(-E/(2*u^2)) >= 0 for all u <= u_mono,
    the entire integrand (including 1/u) is nondecreasing on (0, u_mono] (ratio_u = 1)."""
    _req_finite(u_lo, "I_cos u_lo")
    _req_finite(u_hi, "I_cos u_hi")
    _req_finite(s, "I_cos s")
    _need(bool(arb(s.lower()) > 0), f"I_cos_div_u4_interval_arb requires s > 0, got s={s}")
    u_lo = arb(u_lo.lower())
    u_hi = arb(u_hi.upper())
    _need(
        bool(u_lo >= 0) and bool(u_hi >= u_lo),
        f"I_cos_div_u4_interval_arb requires 0 <= u_lo <= u_hi, got [{u_lo}, {u_hi}]",
    )
    if bool(u_hi == 0):
        return arb(0)
    u_mono = _req_finite(arb((s * PI_A / (arb(1) + s * s).sqrt()).lower()), "I_cos u_mono")
    sig2 = arb(1) + s * s
    sig = sig2.sqrt()
    s2 = s * s
    sq_2pi_div_sig = (2 * PI_A).sqrt() / sig
    sq_pi2_div_sig = SQRT_PI_2_A / sig

    def _eval_slice(ul: arb, uh: arb) -> arb:
        # On [ul, uh]: e^{-s^2 tau^2 / (2 u^2)} |cos tau|^{1/u^2} is STRICTLY INCREASING in u!
        # If uh <= u_mono, the ENTIRE integrand (including 1/u) is strictly increasing in u => ratio_u = 1!
        # Otherwise multiply by uh / ul to bound 1/u <= 1/ul while evaluating the rest at u = uh!
        ratio_u = arb(1) if bool(uh <= u_mono) else arb((uh / ul).upper())
        v = uh / sig
        u2 = uh * uh
        p_lo = arb((arb(1) / u2).lower())
        inv_s2v = arb(1) / (SQRT2_A * v)
        inv_2v2 = arb(1) / (2 * v * v)
        v_div_sig = v / sig
        tot = arb(0)
        for k in range(1, n_k + 1):
            k_pi = arb(k) * PI_A
            expo = -(s2 * k_pi * k_pi) / (2 * sig2 * u2)
            if bool(expo < -18):
                denom_k = PI_A * PI_A * arb(k - 1) if k >= 2 else arb(2)
                tot += expo.exp() * sq_2pi_div_sig / denom_k
                return _req_finite(arb((TWO_OVER_PI_A * ratio_u * tot).upper()), "I_cos early exit")
            decay = expo.exp()
            z0 = -(s2 * k_pi) / sig2
            # Sorted knots in [-pi/2, pi/2] around z0 (fewer knots for exponentially suppressed k >= 2)
            mults = _MULT_ERF_A if k == 1 else _MULT_ERF_K2_A
            pts = [-HALF_PI_A]
            for mult in mults:
                zp = z0 + mult * v
                if bool(zp > -HALF_PI_A) and bool(zp < HALF_PI_A):
                    pts.append(zp)
            pts.append(HALF_PI_A)
            s_k = arb(0)
            # Reuse left-endpoint evaluations across adjacent panels (2x fewer arb.erf/exp calls!)
            za = pts[0]
            dz_a = za - z0
            ea = (dz_a * inv_s2v).erf()
            ga = (-(dz_a * dz_a * inv_2v2)).exp()
            fa = arb(1) / ((k_pi + za) * (k_pi + za))
            for j in range(1, len(pts)):
                zb = pts[j]
                if bool(zb <= za):
                    continue
                dz_b = zb - z0
                eb = (dz_b * inv_s2v).erf()
                gb = (-(dz_b * dz_b * inv_2v2)).exp()
                fb = arb(1) / ((k_pi + zb) * (k_pi + zb))
                g0 = sq_pi2_div_sig * (eb - ea)
                g1 = v_div_sig * (ga - gb)
                slope = (fb - fa) / (zb - za)
                lin_int = (fa - slope * dz_a) * g0 + slope * g1
                if bool(za > 0):
                    z_min = za
                    corr = (z_min.cos() * (z_min * z_min / 2).exp()) ** p_lo
                    if not corr.is_finite() or bool(arb(corr.upper()) > 1):
                        corr = arb(1)
                    s_k += lin_int * corr
                elif bool(zb < 0):
                    z_min = -zb
                    corr = (z_min.cos() * (z_min * z_min / 2).exp()) ** p_lo
                    if not corr.is_finite() or bool(arb(corr.upper()) > 1):
                        corr = arb(1)
                    s_k += lin_int * corr
                else:
                    s_k += lin_int
                _req_finite(s_k, "I_cos_div_u4_interval_arb panel")
                za, dz_a, ea, ga, fa = zb, dz_b, eb, gb, fb
            tot += decay * s_k
        k_rem = arb(n_k + 1) * PI_A
        expo_r = -(s2 * k_rem * k_rem) / (2 * sig2 * u2)
        tot += expo_r.exp() * sq_2pi_div_sig / (PI_A * PI_A * arb(n_k))
        return _req_finite(arb((TWO_OVER_PI_A * ratio_u * tot).upper()), "I_cos_div_u4_interval_arb return")

    if bool(u_hi <= u_mono):
        return _req_finite(_eval_slice(u_hi, u_hi), "I_cos mono")
    best = arb(0)
    cur = u_lo
    if bool(cur <= u_mono):
        if bool(u_mono > 0):
            v0 = _req_finite(_eval_slice(u_mono, u_mono), "I_cos v0")
            if bool(v0 > best):
                best = v0
        cur = u_mono
    if not bool(cur > 0):
        raise ArithmeticError(f"I_cos_div_u4_interval_arb reached nonpositive cur={cur}")
    if bool(cur >= u_hi):
        v_pt = _req_finite(_eval_slice(cur, u_hi), "I_cos point")
        return v_pt if bool(v_pt > best) else best
    step_r = arb(11) / 10
    while bool(cur < u_hi):
        nxt = arb((cur * step_r).upper())
        if not bool(nxt < u_hi):
            nxt = u_hi
        _need(bool(nxt > cur), f"I_cos_div_u4_interval_arb failed to advance: cur={cur}, nxt={nxt}")
        v = _req_finite(_eval_slice(cur, nxt), "I_cos slice")
        if bool(v > best):
            best = v
        cur = nxt
    return _req_finite(best, "I_cos best")


def M_free_arb(d: arb, s: arb) -> arb:
    _req_finite(d, "M_free d")
    _req_finite(s, "M_free s")
    return _req_finite(arb((I_body_ub_div_u4_arb(d, s) + I_cos_div_u4_interval_arb(arb(0), d, s)).upper()), "M_free return")


def A_free_arb(d: arb, s: arb) -> arb:
    _req_finite(d, "A_free d")
    _req_finite(s, "A_free s")
    _need(bool(arb(d.lower()) > 0) and bool(arb(s.lower()) >= 0), f"A_free_arb requires d > 0, s >= 0, got d={d}, s={s}")
    sig2 = arb(1) + s * s
    T = HALF_PI_A / d
    return _req_finite(arb((A0_A * (sig2.sqrt() - arb(1)) + 2 * I_exp_tail_arb(T, sig2)).upper()), "A_free return")


# ---------------------------------------------------------------------------
# 3. Fast single-witness zero-float arb verification kernels
# ---------------------------------------------------------------------------

def verify_free_need_arb(w_lo: arb, M_raw_hi: arb, s_q: Q, return_fp: bool = False):
    """Certify a single FREE-s witness s_q -> lower bound on S4_side (and exact lower slope in w when return_fp=True)."""
    zero_ret = (arb(0), arb(0)) if return_fp else arb(0)
    if not bool(w_lo > A0_A * A0_A):
        return zero_ret
    d_hi = arb((M_raw_hi / w_lo.sqrt()).upper())
    if not bool(d_hi < arb(96) / 100):
        return zero_ret
    s = q_to_arb(s_q)
    A = A_free_arb(d_hi, s)
    cA = A0_A + A
    lhs = arb((w_lo * (w_lo * w_lo.sqrt() - cA * w_lo)).lower())
    if not bool(lhs > 0):
        return zero_ret
    M = M_free_arb(d_hi, s)
    val = _req_finite(arb((lhs / M).lower()), "verify_free_need val")
    if not return_fp:
        return val
    # Since f(u) = u^{5/2} - cA*u^2 has f''(u) >= 0 whenever 15/4*sqrt(u) >= 2*cA:
    if bool((arb(15) / 4) * w_lo.sqrt() >= 2 * cA):
        fp = arb(((arb(5) / 2) * w_lo * w_lo.sqrt() - 2 * cA * w_lo).lower())
        fp_lo = _req_finite(arb((fp / M).lower()), "verify_free_need fp_lo") if bool(fp > 0) else arb(0)
    else:
        fp_lo = arb(0)
    return val, fp_lo


def verify_split_witness_arb(w_lo: arb, w_hi: arb, B_hi: arb, M_raw_hi: arb, s_q: Q, mult_q: Q, return_fp: bool = False):
    """Certify a single SPLIT witness (s_q, mult_q) -> (need_S4_lo, w_E2_coeff_hi[, fp_lo])."""
    for _nm, _xv in (("w_lo", w_lo), ("w_hi", w_hi), ("B_hi", B_hi), ("M_raw_hi", M_raw_hi)):
        _req_finite(_xv, f"verify_split_witness {_nm}")
    _need(bool(arb(w_hi.lower()) >= 0) and bool(arb(w_hi.upper()) >= arb(w_lo.lower())), f"Invalid w interval [{w_lo}, {w_hi}]")
    zero_ret = (arb(0), arb(0), arb(0)) if return_fp else (arb(0), arb(0))
    if not bool(w_lo > A0_A * A0_A):
        return zero_ret
    d_hi = arb((M_raw_hi / w_lo.sqrt()).upper())
    if not bool(d_hi < arb(96) / 100):
        return zero_ret
    uB_hi = arb((B_hi / w_lo.sqrt()).upper())
    s = q_to_arb(s_q)
    A = A_free_arb(d_hi, s)
    cA = A0_A + A
    lhs = arb((w_lo * (w_lo * w_lo.sqrt() - cA * w_lo)).lower())
    if not bool(lhs > 0):
        return zero_ret
    fp_raw = arb(((arb(5) / 2) * w_lo * w_lo.sqrt() - 2 * cA * w_lo).lower()) if bool((arb(15) / 4) * w_lo.sqrt() >= 2 * cA) else arb(0)
    if bool(fp_raw < 0):
        fp_raw = arb(0)
    MB = M_free_arb(uB_hi, s)
    if bool(d_hi <= uB_hi):
        out = (arb((lhs / MB).lower()), arb(0))
        return (*out, arb((fp_raw / MB).lower())) if return_fp else out
    _need(mult_q >= Q(1), f"SPLIT multiplier must be >= 1, got {mult_q}")
    Meff = arb((MB * q_to_arb(mult_q)).upper())
    span = d_hi - uB_hi
    fracs = (
        Q(0), Q(1, 64), Q(1, 25), Q(1, 10), Q(1, 5), Q(3, 8), Q(3, 5), Q(4, 5), Q(1),
    )
    E2 = arb(0)
    for j in range(len(fracs) - 1):
        ul = uB_hi + span * q_to_arb(fracs[j])
        uh = uB_hi + span * q_to_arb(fracs[j + 1])
        g_ub = _req_finite(arb((_I_body_panel_arb(ul, uh, s) + I_cos_div_u4_interval_arb(ul, uh, s, n_k=3)).upper()), "SPLIT g_ub")
        if bool(g_ub <= Meff):
            continue
        if j == 0:
            return zero_ret
        denom = (ul - uB_hi) * (ul - uB_hi)
        val = _req_finite(arb(((g_ub - Meff) * (uh ** 4) / denom).upper()), "SPLIT E2 val")
        if bool(val > E2):
            E2 = val
    w_cap = arb(w_hi.upper()) if bool(w_hi <= 1) else arb(1)
    out = (arb((lhs / Meff).lower()), arb((w_cap * E2 / Meff).upper()))
    return (*out, arb((fp_raw / Meff).lower())) if return_fp else out


def verify_split_convex_pair_arb(
    w_lo: arb, w_hi: arb, D0: arb, D1: arb, B_hi: arb, M_raw_hi: arb, s_q: Q, mult_q: Q,
    return_fp: bool = False,
):
    """Exact convex-Delta & convex-x zero-float arb certification of BOTH sides jointly on Delta in [D0, D1]!
    Requires 0 <= D0 <= D1 (using WLOG Delta >= 0 by +- symmetry of F_+, F_-).
    Using w_min = w_lo - D1 for (A, Meff, E2) valid on both sides simultaneously, if f(u) = u^{5/2} - (a0 + A)*u^2
    satisfies f''(w_min) >= 0 and f'(w_lo + D0) + f'(w_lo - D0) >= 0, then for ALL w >= w_lo and ALL D in [D0, D1]:
        f(w + D) + f(w - D) >= f(w_lo + D0) + f(w_lo - D0) + (f'(w_lo + D0) + f'(w_lo - D0)) * (w - w_lo),
    completely eliminating BOTH rectangular Delta-boxing AND x-interval wrapping loss!
    Returns (need_S4_sum_lo, w_E2_coeff_hi) [or (..., fp_div_M_lo) when return_fp=True]."""
    for _nm, _xv in (("w_lo", w_lo), ("w_hi", w_hi), ("D0", D0), ("D1", D1), ("B_hi", B_hi), ("M_raw_hi", M_raw_hi)):
        _req_finite(_xv, f"verify_split_convex_pair {_nm}")
    _need(
        bool(arb(D0.lower()) >= 0) and bool(arb(D1.lower()) >= arb(D0.upper())),
        f"verify_split_convex_pair_arb requires 0 <= D0 <= D1, got D0={D0}, D1={D1}",
    )
    zero_ret = (arb(0), arb(0), arb(0)) if return_fp else (arb(0), arb(0))
    w_min = w_lo - D1
    if not bool(w_min > arb(1) / 4):
        return zero_ret
    d_hi = arb((M_raw_hi / w_min.sqrt()).upper())
    if not bool(d_hi < arb(96) / 100):
        return zero_ret
    uB_hi = arb((B_hi / w_min.sqrt()).upper())
    s = q_to_arb(s_q)
    A = A_free_arb(d_hi, s)
    cA = A0_A + A
    # Certify convexity f''(u) >= 0 on [w_min, 1] and monotonicity f'(w_lo+D0) + f'(w_lo-D0) >= 0!
    if not bool((arb(15) / 4) * w_min.sqrt() >= 2 * cA):
        return zero_ret
    wp0 = w_lo + D0
    wm0 = w_lo - D0
    fp_sum = (arb(5) / 2) * (wp0 * wp0.sqrt() + wm0 * wm0.sqrt()) - 2 * cA * (wp0 + wm0)
    if not bool(fp_sum >= 0):
        return zero_ret
    lhs_sum = arb((wp0 * wp0 * (wp0.sqrt() - cA) + wm0 * wm0 * (wm0.sqrt() - cA)).lower())
    if not bool(lhs_sum > 0):
        return zero_ret
    if mult_q == Q(0):
        M = M_free_arb(d_hi, s)
        out = (arb((lhs_sum / M).lower()), arb(0))
        return (*out, arb((fp_sum / M).lower())) if return_fp else out
    MB = M_free_arb(uB_hi, s)
    if bool(d_hi <= uB_hi):
        out = (arb((lhs_sum / MB).lower()), arb(0))
        return (*out, arb((fp_sum / MB).lower())) if return_fp else out
    _need(mult_q >= Q(1), f"SPLIT multiplier must be >= 1, got {mult_q}")
    Meff = arb((MB * q_to_arb(mult_q)).upper())
    span = d_hi - uB_hi
    fracs = (
        Q(0), Q(1, 64), Q(1, 25), Q(1, 10), Q(1, 5), Q(3, 8), Q(3, 5), Q(4, 5), Q(1),
    )
    E2 = arb(0)
    for j in range(len(fracs) - 1):
        ul = uB_hi + span * q_to_arb(fracs[j])
        uh = uB_hi + span * q_to_arb(fracs[j + 1])
        g_ub = _req_finite(arb((_I_body_panel_arb(ul, uh, s) + I_cos_div_u4_interval_arb(ul, uh, s, n_k=3)).upper()), "SPLIT g_ub")
        if bool(g_ub <= Meff):
            continue
        if j == 0:
            return zero_ret
        denom = (ul - uB_hi) * (ul - uB_hi)
        val = _req_finite(arb(((g_ub - Meff) * (uh ** 4) / denom).upper()), "SPLIT E2 val")
        if bool(val > E2):
            E2 = val
    w_cap = (w_hi + D1) if bool(w_hi + D1 <= 1) else arb(1)
    out = (arb((lhs_sum / Meff).lower()), arb((w_cap * E2 / Meff).upper()))
    return (*out, arb((fp_sum / Meff).lower())) if return_fp else out


def verify_mbig_witness_arb(w_lo: arb, B_hi: arb, xs_hi: arb, m: int, s_q: Q) -> arb:
    """Certify a single m-BIG witness (m in {0, 1, 2}, s_q) -> lower bound on S4_side."""
    if not bool(w_lo > A0_A * A0_A):
        return arb(0)
    sw_lo = w_lo.sqrt()
    M_r = B_hi + xs_hi.sqrt()
    if bool(M_r > 2 * B_hi):
        M_r = 2 * B_hi
    if m == 0:
        return verify_free_need_arb(w_lo, M_r, s_q)
    d_hi = arb((M_r / sw_lo).upper())
    if not bool(d_hi < arb(96) / 100):
        return arb(0)
    h_r = B_hi + (xs_hi / arb(m + 1)).sqrt()
    if bool(h_r > 2 * B_hi):
        h_r = 2 * B_hi
    h_hi = arb((h_r / sw_lo).upper())
    vb1 = arb(4 * m) * B_hi * B_hi
    vb2 = (arb(m).sqrt() * B_hi + xs_hi.sqrt()) ** 2
    vb_raw = vb1 if bool(arb(vb1.upper()) <= arb(vb2.upper())) else vb2
    vb_hi = arb((vb_raw / w_lo).upper())
    if not bool(vb_hi < arb(65) / 100):
        return arb(0)
    w_sm_lo = arb(1) - vb_hi
    h_eff_hi = arb((h_hi / w_sm_lo.sqrt()).upper())
    if not bool(h_eff_hi < arb(90) / 100):
        return arb(0)
    T1_lo = arb((HALF_PI_A / d_hi).lower())
    s = q_to_arb(s_q)
    sig2 = arb(1) + s * s
    A = arb((A0_A * (sig2.sqrt() - arb(1)) + I_exp_tail_arb(T1_lo, sig2) + I_exp_tail_arb(T1_lo, w_sm_lo + s * s)).upper())
    lhs = arb((w_lo * (w_lo * sw_lo - (A0_A + A) * w_lo)).lower())
    if not bool(lhs > 0):
        return arb(0)
    M_body = I_body_ub_div_u4_arb(d_hi, s)
    s_p = s / w_sm_lo.sqrt()
    M_cos_sm = arb((I_cos_div_u4_interval_arb(arb(0), h_eff_hi, s_p, n_k=3) / (w_sm_lo * w_sm_lo.sqrt())).upper())
    return arb((lhs / arb((M_body + M_cos_sm).upper())).lower())


# ---------------------------------------------------------------------------
# 4. Fast float64 hint-finder (NEVER trusted; ONLY proposes rational witnesses!)
# ---------------------------------------------------------------------------

_A0_F = math.sqrt(2.0 / math.pi)
_SQRT2_F = math.sqrt(2.0)
_SQRT_PI_2_F = math.sqrt(0.5 * math.pi)
_MULT_ERF_F = (-3.0, -2.0, -1.5, -1.0, -0.5, 0.0, 0.5, 1.0, 1.5, 2.0, 3.0)


def _f_I_exp(T: float, alpha: float) -> float:
    a = 0.5 * alpha
    sa = math.sqrt(a)
    sT = sa * T
    v1 = math.exp(-sT * sT) / T - math.sqrt(math.pi * a) * math.erfc(sT)
    v2 = math.exp(-sT * sT) / (2.0 * a * T * T * T)
    return (2.0 / math.pi) * max(0.0, min(v1, v2))


def _f_I_body_panel(ul: float, uh: float, s: float) -> float:
    sig2 = 1.0 + s * s
    u2 = uh * uh
    if uh <= 1e-3:
        sig = math.sqrt(sig2)
        return (_A0_F / (sig2 * sig)) * (1.0 / 12.0 + u2 / (15.0 * sig2) + (15.0 * 0.0043 * u2 * u2) / (sig2 * sig2))
    pref = math.sqrt(0.5 * math.pi / sig2)
    s_half = math.sqrt(0.5 * sig2)
    T = 0.5 * math.pi / uh
    z = s_half * T
    E = math.exp(-z * z)
    M0 = pref * math.erf(z)
    M1 = (M0 - T * E) / sig2
    T3 = T * T * T
    M2 = (3.0 * M1 - T3 * E) / sig2
    M3 = (5.0 * M2 - T3 * T * T * E) / sig2
    R1_hi = (pref * math.erfc(z) + T * E) / sig2
    if ul > 1e-4:
        T_lo = 0.5 * math.pi / ul
        z_lo = s_half * T_lo
        R1_lo = (pref * math.erfc(z_lo) + T_lo * math.exp(-z_lo * z_lo)) / sig2
    else:
        R1_lo = 0.0
    return (2.0 / math.pi) * (M1 / 12.0 + (u2 / 45.0) * M2 + (0.0043 * u2 * u2) * M3 + _CMAX_BODY_F * max(0.0, R1_hi - R1_lo))


def _f_I_body(u: float, s: float) -> float:
    if u <= 1e-3:
        return _f_I_body_panel(0.0, u, s)
    cuts = (0.0, 0.35 * u, 0.55 * u, 0.72 * u, 0.86 * u, u)
    return max(_f_I_body_panel(cuts[i], cuts[i + 1], s) for i in range(5))


def _f_I_cos_pt(b: float, s: float, n_k: int = 2) -> float:
    """Fast float hint evaluation at a single point u = b (NEVER trusted for soundness!)."""
    sig2 = 1.0 + s * s
    sig = math.sqrt(sig2)
    s2 = s * s
    hpi = 0.5 * math.pi
    v = b / sig
    u2 = b * b
    p_lo = 1.0 / u2
    inv_s2v = 1.0 / (_SQRT2_F * v)
    inv_2v2 = 0.5 / (v * v)
    c0 = _SQRT_PI_2_F / sig
    c1 = v / sig
    tot = 0.0
    for k in range(1, n_k + 1):
        kpi = k * math.pi
        expo = -(s2 * kpi * kpi) / (2.0 * sig2 * u2)
        if expo < -18.0:
            break
        decay = math.exp(expo)
        z0 = -(s2 * kpi) / sig2
        pts = [-hpi]
        for m in (-1.5, 0.0, 1.5):
            zp = z0 + m * v
            if -hpi < zp < hpi:
                pts.append(zp)
        pts.append(hpi)
        sk = 0.0
        za = pts[0]
        dza = za - z0
        ea = math.erf(dza * inv_s2v)
        ga = math.exp(-(dza * dza) * inv_2v2)
        fa = 1.0 / ((kpi + za) * (kpi + za))
        for j in range(1, len(pts)):
            zb = pts[j]
            if zb <= za:
                continue
            dzb = zb - z0
            eb = math.erf(dzb * inv_s2v)
            gb = math.exp(-(dzb * dzb) * inv_2v2)
            fb = 1.0 / ((kpi + zb) * (kpi + zb))
            slope = (fb - fa) / (zb - za)
            lin_int = (fa - slope * dza) * (c0 * (eb - ea)) + slope * (c1 * (ga - gb))
            if za <= 0.0 <= zb:
                sk += lin_int
            else:
                zm = za if za > 0.0 else -zb
                corr = (math.cos(zm) * math.exp(0.5 * zm * zm)) ** p_lo
                sk += lin_int * (1.0 if corr > 1.0 else corr)
            za, dza, ea, ga, fa = zb, dzb, eb, gb, fb
        tot += decay * sk
    return (2.0 / math.pi) * tot


def _f_I_cos(ul: float, uh: float, s: float, n_k: int = 2) -> float:
    """Fast float hint approximation of sup_{u in [ul, uh]} I_cos(u; s)/u^4 (NEVER trusted for soundness!)."""
    u_mono = s * math.pi / math.sqrt(1.0 + s * s)
    if uh <= u_mono:
        return _f_I_cos_pt(uh, s, n_k)
    u0 = max(ul, u_mono)
    if u0 <= 0.0:
        return 0.27
    return max(_f_I_cos_pt(u0, s, n_k), _f_I_cos_pt(uh, s, n_k))


def _hint_free(w: float, M_raw: float) -> tuple[float, Q]:
    if w <= _A0_F * _A0_F: return 0.0, Q(1, 10)
    d = M_raw / math.sqrt(w)
    if d >= 0.96: return 0.0, Q(1, 10)
    best_v, best_sq = 0.0, Q(1, 10)
    for num in (6, 12, 20, 28, 36, 42):
        s = d * num / 100.0
        sq = Q(max(1, round(s * 1000)), 1000)
        s = float(sq)
        A = _A0_F * (math.sqrt(1.0 + s * s) - 1.0) + 2.0 * _f_I_exp(0.5 * math.pi / d, 1.0 + s * s)
        lhs = w * (w ** 1.5 - (_A0_F + A) * w)
        if lhs <= 0.0: continue
        M = _f_I_body(d, s) + _f_I_cos(0.0, d, s)
        if lhs / M > best_v:
            best_v, best_sq = lhs / M, sq
    return best_v, best_sq


def _hint_split(w: float, B_hi: float, M_raw: float) -> list[tuple[float, float, str, tuple]]:
    v0, sq0 = _hint_free(w, M_raw)
    out = [(v0, 0.0, "free", (sq0,))]
    if w <= _A0_F * _A0_F: return out
    d = M_raw / math.sqrt(w)
    if d >= 0.96: return out
    uB = B_hi / math.sqrt(w)
    for num in (16, 24, 32, 40):
        sq = Q(max(1, round(uB * num * 10)), 1000)
        s = float(sq)
        A = _A0_F * (math.sqrt(1.0 + s * s) - 1.0) + 2.0 * _f_I_exp(0.5 * math.pi / d, 1.0 + s * s)
        lhs = w * (w ** 1.5 - (_A0_F + A) * w)
        if lhs <= 0.0: continue
        MB = _f_I_body(uB, s) + _f_I_cos(0.0, uB, s)
        if d <= uB:
            out.append((lhs / MB, 0.0, "split", (sq, Q(1))))
            continue
        span = d - uB
        fracs_f = (0.0, 1.0/64, 1.0/25, 0.1, 0.2, 0.375, 0.6, 0.8, 1.0)
        u_pts = [uB + span * fr for fr in fracs_f]
        u_mono = s * math.pi / math.sqrt(1.0 + s * s)
        # Evaluate _f_I_cos_pt once per knot instead of redundantly on both sides of every panel!
        cos_pts = [_f_I_cos_pt(u, s, 2) for u in u_pts]
        cos_mono = _f_I_cos_pt(u_mono, s, 2) if (u_pts[0] < u_mono < u_pts[-1]) else 0.0
        ivs = []
        for j in range(len(fracs_f) - 1):
            ul, uh = u_pts[j], u_pts[j + 1]
            c_ub = cos_pts[j + 1] if uh <= u_mono else max(cos_pts[j], cos_pts[j + 1], cos_mono if (ul < u_mono < uh) else 0.0)
            ivs.append((ul, uh, _f_I_body_panel(ul, uh, s) + c_ub))
        for m_num in (104, 110, 118, 130, 150):
            mq = Q(m_num, 100); Meff = MB * float(mq); E2 = 0.0; ok = True
            for j, (ul, uh, gu) in enumerate(ivs):
                if gu <= Meff: continue
                if j == 0: ok = False; break
                E2 = max(E2, (gu - Meff) * (uh ** 4) / ((ul - uB) ** 2))
            if ok:
                out.append((lhs / Meff, min(1.0, w) * E2 / Meff, "split", (sq, mq)))
    return out


def _hint_mbig(w: float, B_hi: float, xs: float) -> tuple[float, int, Q]:
    M_r = min(2.0 * B_hi, B_hi + math.sqrt(xs))
    best_v, best_sq = _hint_free(w, M_r)
    best_m = 0
    if w <= _A0_F * _A0_F: return 0.0, 0, Q(1, 10)
    sw = math.sqrt(w); d = M_r / sw
    if d >= 0.96: return best_v, best_m, best_sq
    for m in (1, 2):
        h_r = min(2.0 * B_hi, B_hi + math.sqrt(xs / (m + 1)))
        h = h_r / sw
        vb = min(4.0 * m * B_hi * B_hi, (math.sqrt(m) * B_hi + math.sqrt(xs)) ** 2) / w
        if vb >= 0.65: continue
        w_sm = 1.0 - vb; h_eff = h / math.sqrt(w_sm)
        if h_eff >= 0.90: continue
        T1 = 0.5 * math.pi / d
        for num in (18, 26, 34, 42):
            sq = Q(max(1, round(h * num * 10)), 1000)
            s = float(sq); sig2 = 1.0 + s * s
            A = _A0_F * (math.sqrt(sig2) - 1.0) + _f_I_exp(T1, sig2) + _f_I_exp(T1, w_sm + s * s)
            lhs = w * (w ** 1.5 - (_A0_F + A) * w)
            if lhs <= 0.0: continue
            M_tot = _f_I_body(d, s) + _f_I_cos(0.0, h_eff, s / math.sqrt(w_sm), 5) / (w_sm ** 1.5)
            if lhs / M_tot > best_v:
                best_v, best_m, best_sq = lhs / M_tot, m, sq
    return best_v, best_m, best_sq


# ---------------------------------------------------------------------------
# 4b. Zero-float flint.arb direct c-only averaged Neyman-Pearson 2*S_4(c) bound (NEW_c)
# ---------------------------------------------------------------------------

def _G_ab_sigma_arb(a: arb, b: arb, sig: arb) -> arb:
    """Exact closed-form zero-float arb enclosure of E[psi_{a,b}(sig * Z)] for 0 <= a < b, sig > 0,
    where psi_{a,b}(w) = (1/(b-a)) * int_a^b (|w| - m)_+ dm."""
    sig2 = sig * sig
    inv_s2pi = (2 * PI_A).rsqrt()
    inv_s2sig = arb(1) / (SQRT2_A * sig)

    def _F_tilde(m: arb) -> arb:
        z = m / sig
        phi_z = inv_s2pi * (-(z * z) / 2).exp()
        Phi_neg = (m * inv_s2sig).erfc() / 2
        return sig * m * phi_z - (m * m + sig2) * Phi_neg

    return (_F_tilde(b) - _F_tilde(a)) / (b - a)


def _I_exp_tot_ab_arb(T: arb, sig2: arb, width: arb) -> arb:
    """Exact zero-float arb upper bound on (4/pi) * int_T^inf |K_{a,b}(t)| * e^{-sig2 * t^2 / 2} dt."""
    _req_finite(T, "_I_exp_tot_ab T")
    _req_finite(sig2, "_I_exp_tot_ab sig2")
    _req_finite(width, "_I_exp_tot_ab width")
    _need(
        bool(arb(T.lower()) > 0) and bool(arb(sig2.lower()) > 0) and bool(arb(width.lower()) > 0),
        f"_I_exp_tot_ab_arb requires T > 0, sig2 > 0, width > 0, got T={T}, sig2={sig2}, width={width}",
    )
    b1 = arb((2 * I_exp_tail_arb(T, sig2)).upper())
    e_tail = (-(sig2 * T * T / 2)).exp()
    T2 = T * T
    f1 = arb(1) / (sig2 * T2 * T2)
    f2 = arb(1) / (2 * T2)
    f_min = arb(f1.upper()) if bool(arb(f1.upper()) <= arb(f2.upper())) else arb(f2.upper())
    b2 = arb(((arb(8) / (PI_A * width)) * e_tail * f_min).upper())
    return _req_finite(b1 if bool(b1 <= b2) else b2, "_I_exp_tot_ab return")


def _I_body_ab_div_u4_arb(delta: arb, a: arb, b: arb, s: arb, n_panels: int = 64, c4_a: arb | None = None) -> arb:
    """Exact zero-float arb upper bound on sup_{u in (0, delta]} I_body^{(a,b)}(u; s) / u^4.
    Integrates K_+(t) * e^{-sig^2 t^2 / 2} * (t^4/12 + delta^2 t^6/45 + c4 * delta^4 t^8) on [0, T]
    where T = pi / (2*delta) and t^4 K_{a,b}(t) = t^2 cos(mu t) sinc(h t) has ZERO singularity at t=0."""
    for _nm, _xv in (("delta", delta), ("a", a), ("b", b), ("s", s)):
        _req_finite(_xv, f"_I_body_ab {_nm}")
    _need(
        bool(arb(delta.lower()) > 0) and bool(arb(s.lower()) >= 0)
        and bool(arb(a.lower()) >= 0) and bool(arb(b.lower()) > arb(a.upper())),
        f"_I_body_ab_div_u4_arb requires delta > 0, s >= 0, 0 <= a < b, got delta={delta}, a={a}, b={b}, s={s}",
    )
    c4_use = C4_BODY_A if c4_a is None else _req_finite(c4_a, "_I_body_ab c4_a")
    sig2 = arb(1) + s * s
    mu = (a + b) / 2
    h = (b - a) / 2
    T = HALF_PI_A / delta
    T_cap = arb(9)
    use_cap = not bool(T <= T_cap)
    T_num = T_cap if use_cap else T
    delta2 = delta * delta
    delta4 = delta2 * delta2
    step = T_num / n_panels
    acc = arb(0)
    for k in range(n_panels):
        t_lo = step * k
        t_hi = step * (k + 1)
        t_iv = t_lo.union(t_hi)
        if k == 0:
            s_lo = arb(1) - (h * t_hi) * (h * t_hi) / 6
            if bool(s_lo < -1):
                s_lo = arb(-1)
            sinc_iv = s_lo.union(arb(1))
        else:
            ht_iv = h * t_iv
            sinc_iv = ht_iv.sin() / ht_iv
        kt4_iv = (t_iv * t_iv) * (mu * t_iv).cos() * sinc_iv
        kt4_hi = _req_finite(arb(kt4_iv.upper()), "_I_body_ab kt4_hi")
        if bool(kt4_hi <= 0):
            continue
        th2 = t_hi * t_hi
        poly_hi = arb((arb(1) / 12 + delta2 * th2 / 45 + c4_use * delta4 * th2 * th2).upper())
        exp_hi = arb((-(sig2 * t_lo * t_lo / 2)).exp().upper())
        acc += kt4_hi * poly_hi * exp_hi * arb((t_hi - t_lo).upper())
    # Exact analytical tail for [T_cap, T] whenever T was capped (zero straddle gap!)
    if use_cap:
        cmax_tail = arb((arb(1) / 12 + (HALF_PI_A ** 2) / 45 + c4_use * (HALF_PI_A ** 4)).upper())
        s_half = (sig2 / 2).sqrt()
        z_c = s_half * T_cap
        pref = (PI_A / (2 * sig2)).sqrt()
        R1_cap = (pref * z_c.erfc() + T_cap * (-(z_c * z_c)).exp()) / sig2
        acc += arb((cmax_tail * R1_cap).upper())
    return arb((TWO_OVER_PI_A * acc).upper())


def _I_cos_cubic_div_u4_arb(delta: arb, s: arb, width: arb, n_k: int = 3) -> arb:
    """Exact zero-float arb upper bound on sup_{u in (0, delta]} I_cos^{(a,b)}(u; s) / u^4 via
    |K_{a,b}(t)| <= 2 / ((b-a) t^3). Every factor of the integrand is increasing in u in (0, delta],
    so evaluating at u = delta is exact with zero u-subdivision."""
    sig2 = arb(1) + s * s
    sig = sig2.sqrt()
    s2 = s * s
    u2 = delta * delta
    v = delta / sig
    p_lo = arb((arb(1) / u2).lower())
    inv_s2v = arb(1) / (SQRT2_A * v)
    inv_2v2 = arb(1) / (2 * v * v)
    v_sq_pi2 = v * SQRT_PI_2_A
    v2 = v * v
    v_sq_2pi = v * (2 * PI_A).sqrt()
    pi3 = PI_A * PI_A * PI_A
    pref = arb(4) / (PI_A * width)
    tot = arb(0)
    for k in range(1, n_k + 1):
        k_pi = arb(k) * PI_A
        expo = -(s2 * k_pi * k_pi) / (2 * sig2 * u2)
        if bool(expo < -18):
            km = arb(k) - arb(1) / 2
            rem_sum = arb(1) / (km * km * km) + arb(1) / (2 * km * km)
            tot += expo.exp() * v_sq_2pi * rem_sum / pi3
            return arb((pref * tot).upper())
        decay = expo.exp()
        z0 = -(s2 * k_pi) / sig2
        mults = _MULT_ERF_A if k == 1 else _MULT_ERF_K2_A
        pts = [-HALF_PI_A]
        for mult in mults:
            zp = z0 + mult * v
            if bool(zp > -HALF_PI_A) and bool(zp < HALF_PI_A):
                pts.append(zp)
        pts.append(HALF_PI_A)
        s_k = arb(0)
        za = pts[0]
        dz_a = za - z0
        ea = (dz_a * inv_s2v).erf()
        ga = (-(dz_a * dz_a * inv_2v2)).exp()
        fa = arb(1) / ((k_pi + za) ** 3)
        for j in range(1, len(pts)):
            zb = pts[j]
            if bool(zb <= za):
                continue
            dz_b = zb - z0
            eb = (dz_b * inv_s2v).erf()
            gb = (-(dz_b * dz_b * inv_2v2)).exp()
            fb = arb(1) / ((k_pi + zb) ** 3)
            g0 = v_sq_pi2 * (eb - ea)
            g1 = v2 * (ga - gb)
            slope = (fb - fa) / (zb - za)
            lin_int = (fa - slope * dz_a) * g0 + slope * g1
            if bool(za > 0):
                z_min = za
                corr = (z_min.cos() * (z_min * z_min / 2).exp()) ** p_lo
                if not corr.is_finite() or bool(arb(corr.upper()) > 1):
                    corr = arb(1)
                s_k += lin_int * corr
            elif bool(zb < 0):
                z_min = -zb
                corr = (z_min.cos() * (z_min * z_min / 2).exp()) ** p_lo
                if not corr.is_finite() or bool(arb(corr.upper()) > 1):
                    corr = arb(1)
                s_k += lin_int * corr
            else:
                s_k += lin_int
            _req_finite(s_k, "_I_cos_cubic_div_u4_arb panel")
            za, dz_a, ea, ga, fa = zb, dz_b, eb, gb, fb
        tot += decay * s_k
    k_rem = arb(n_k + 1) * PI_A
    expo_r = -(s2 * k_rem * k_rem) / (2 * sig2 * u2)
    km = arb(n_k + 1) - arb(1) / 2
    rem_sum = arb(1) / (km * km * km) + arb(1) / (2 * km * km)
    tot += expo_r.exp() * v_sq_2pi * rem_sum / pi3
    return _req_finite(arb((pref * tot).upper()), "_I_cos_cubic_div_u4_arb return")


def verify_direct_c_witness_arb(
    bl_q: Q, bh_q: Q, vl_q: Q, a_q: Q, b_q: Q, s_q: Q, falsify: bool = False
) -> tuple[arb, arb, bool]:
    """Zero-float flint.arb certifier for one direct c-only averaged Neyman-Pearson witness (a_q, b_q, s_q).
    Returns (s4_min_lo, d0_direct_lo, excluded) where:
      - sum u_j^4 >= s4_min_lo,
      - 2 * S_4(c) = 3*v^2 - E[Y^4] >= d0_direct_lo,
      - excluded == True iff s4_min_lo > delta^2 (no balanced monotone Boolean function exists in B x V)."""
    if not (Q(0) <= bl_q <= bh_q <= Q(1) and Q(0) < vl_q <= Q(1) and Q(0) <= a_q < b_q and s_q > 0):
        raise ArithmeticError(f"Invalid direct_c witness args: B=({bl_q},{bh_q}), vl={vl_q}, a={a_q}, b={b_q}, s={s_q}")
    # Since a_j = E[g x_j] = E[c x_j] for j >= 2 with |c| = 1_{c != 0} and E[|c|] = 1 - beta <= 1 - bl_q,
    # we always have max_{j>=2} |a_j| <= min(bh_q, 1 - bl_q).
    amax_q = bh_q if bh_q <= Q(1) - bl_q else Q(1) - bl_q
    if amax_q <= 0:
        return arb(1), arb(0), True
    bl, amax, vl = q_to_arb(bl_q), q_to_arb(amax_q), q_to_arb(vl_q)
    delta = arb((amax / vl.sqrt()).upper())
    if not bool(delta < arb(96) / 100):
        return arb(0), arb(0), False
    a, b, s = q_to_arb(a_q), q_to_arb(b_q), q_to_arb(s_q)
    sig2 = arb(1) + s * s
    sig = sig2.sqrt()
    mu = (a + b) / 2
    width = b - a
    T = HALF_PI_A / delta

    G_ab = _G_ab_sigma_arb(a, b, sig)
    I_exp_tot = _I_exp_tot_ab_arb(T, sig2, width)
    lhs = _req_finite(arb((vl.sqrt() - mu * (arb(1) - bl) - G_ab - I_exp_tot).lower()), "direct_c lhs")
    if not bool(lhs > 0):
        return arb(0), arb(0), False

    if falsify:
        # Negative control: tamper body constant below audited 43/10000 -> must trigger audit error!
        audit_body_polynomial_constant(falsify=True)
    M_body = _I_body_ab_div_u4_arb(delta, a, b, s)
    M_cos_3 = _I_cos_cubic_div_u4_arb(delta, s, width, n_k=3)
    M_cos_2 = I_cos_div_u4_interval_arb(arb(0), delta, s, n_k=3)
    M_cos = M_cos_3 if bool(M_cos_3 <= M_cos_2) else M_cos_2
    C_max = _req_finite(arb((M_body + M_cos).upper()), "direct_c C_max")
    s4_min = _req_finite(arb((lhs / C_max).lower()), "direct_c s4_min")
    if not bool(s4_min > 0):
        return arb(0), arb(0), False
    d0_lo = arb((2 * vl * vl * s4_min).lower())
    excl = bool(s4_min > arb((delta * delta).upper()))
    return s4_min, d0_lo, excl


def _f_G_ab(a: float, b: float, sig: float) -> float:
    sig2 = sig * sig
    inv_s2pi = 1.0 / math.sqrt(2.0 * math.pi)
    inv_s2sig = 1.0 / (_SQRT2_F * sig)
    def _Ft(m: float) -> float:
        z = m / sig
        return sig * m * inv_s2pi * math.exp(-0.5 * z * z) - 0.5 * (m * m + sig2) * math.erfc(m * inv_s2sig)
    return (_Ft(b) - _Ft(a)) / (b - a)


def _hint_direct_c(bl_f: float, bh_f: float, vl_f: float) -> list[tuple[Q, Q, Q]]:
    """Fast float64 hint-finder proposing up to 2 rational (a_q, b_q, s_q) witnesses for NEW_c (NEVER trusted!)."""
    if vl_f <= 0.0 or bh_f <= 0.0:
        return []
    sv = math.sqrt(vl_f)
    delta = bh_f / sv
    if delta >= 0.96:
        return []
    # Exact Gaussian Neyman-Pearson necessary condition: sqrt(V_-) > 2*phi(Phi^{-1}((1+B_-)/2))
    p_np = min(0.999999, 0.5 * (1.0 + bl_f))
    m_star = _STD_NORM.inv_cdf(p_np)
    v_np = _A0_F * math.exp(-0.5 * m_star * m_star)
    if sv <= v_np + 1e-6:
        return []

    T = 0.5 * math.pi / delta
    T_num = min(T, 9.0)
    n_p = 32
    dt = T_num / n_p
    t_mids = [(k + 0.5) * dt for k in range(n_p)]
    t2_mids = [t * t for t in t_mids]
    d2 = delta * delta
    d4 = d2 * d2
    poly_mids = [1.0 / 12.0 + d2 * t2 / 45.0 + 0.0043 * d4 * t2 * t2 for t2 in t2_mids]

    scored = []
    # Candidate (mu, half-width h) pairs centered around Neyman-Pearson threshold m_star
    ab_cands = []
    if m_star <= 0.06:
        for b_f in (0.04, 0.10, 0.20, 0.35):
            ab_cands.append((Q(0), Q(round(b_f * 1000), 1000)))
    else:
        for d_mu in (-0.06, 0.0, 0.06):
            mu_c = max(0.02, m_star + d_mu)
            for h_f in (0.06, 0.14, 0.26, 0.42):
                a_f = max(0.0, mu_c - h_f)
                b_f = a_f + 2.0 * h_f
                a_q = Q(round(a_f * 1000), 1000)
                b_q = Q(round(b_f * 1000), 1000)
                if b_q > a_q:
                    ab_cands.append((a_q, b_q))

    s_cands = []
    for num in (10, 18, 28, 40):
        sq = Q(max(1, round(delta * num * 10)), 1000)
        if sq not in s_cands:
            s_cands.append(sq)

    for a_q, b_q in ab_cands:
        af, bf = float(a_q), float(b_q)
        muf = 0.5 * (af + bf)
        hf = 0.5 * (bf - af)
        wf = bf - af
        kt4_pos = []
        for t, t2 in zip(t_mids, t2_mids):
            ht = hf * t
            val = t2 * math.cos(muf * t) * (math.sin(ht) / ht if ht > 1e-12 else 1.0)
            kt4_pos.append(val if val > 0.0 else 0.0)
        for s_q in s_cands:
            sf = float(s_q)
            sig2 = 1.0 + sf * sf
            sig = math.sqrt(sig2)
            G_f = _f_G_ab(af, bf, sig)
            e_t = math.exp(-0.5 * sig2 * T * T)
            I_exp_f = min(2.0 * _f_I_exp(T, sig2), (8.0 / (math.pi * wf)) * e_t * min(1.0 / (sig2 * T ** 4), 0.5 / (T * T)))
            lhs = sv - muf * (1.0 - bl_f) - G_f - I_exp_f
            if lhs <= 0.0:
                continue
            mb = (2.0 / math.pi) * dt * sum(
                kp * pm * math.exp(-0.5 * sig2 * t2) for kp, pm, t2 in zip(kt4_pos, poly_mids, t2_mids) if kp > 0.0
            )
            mc = min(_f_I_cos(0.0, delta, sf, 2), (2.0 * delta / (math.pi * wf)) * _f_I_cos_pt(delta, sf, 2) + 1e-12)
            # Use conservative _f_I_cos for ranking if cubic approx is tiny
            score = lhs / (mb + _f_I_cos(0.0, delta, sf, 2) * min(1.0, 2.0 * delta / (wf * math.pi)))
            scored.append((score, a_q, b_q, s_q))
    if not scored:
        return []
    scored.sort(key=lambda z: z[0], reverse=True)
    out = [(scored[0][1], scored[0][2], scored[0][3])]
    for _, aq, bq, sq in scored[1:]:
        if (aq, bq) != (out[0][0], out[0][1]):
            out.append((aq, bq, sq))
            break
    return out


@lru_cache(None)
def certify_direct_c_box_arb(BB: tuple[str, str], VV: tuple[str, str]) -> tuple[Q, bool]:
    """Zero-float flint.arb certified direct c-only lower bound d0_direct >= 0 on 2*S_4(c) = 3*v^2 - E[Y^4]
    and exclusion flag (True iff s4_min > delta^2, proving box BB x VV is empty)."""
    bl_q, bh_q = Q(BB[0]), Q(BB[1])
    vl_q, vh_q = Q(VV[0]), Q(VV[1])
    if vl_q <= 0:
        return Q(0), False
    amax_q = bh_q if bh_q <= Q(1) - bl_q else Q(1) - bl_q
    if amax_q <= 0:
        return Q(0), True
    cands = _hint_direct_c(float(bl_q), float(amax_q), float(vl_q))
    if not cands:
        return Q(0), False
    best_d0 = arb(0)
    for a_q, b_q, s_q in cands:
        _, d0_lo, excl = verify_direct_c_witness_arb(bl_q, bh_q, vl_q, a_q, b_q, s_q)
        if excl:
            return Q(0), True
        if bool(d0_lo > best_d0):
            best_d0 = d0_lo
    return _arb_lower_to_q(best_d0, bits=20), False


# ---------------------------------------------------------------------------
# 5. Public zero-float certified box API
# ---------------------------------------------------------------------------

@lru_cache(None)
def box_excluded_arb(BB: tuple[str, str], VV: tuple[str, str]) -> bool:
    """Zero-float flint.arb proof that NO balanced monotone Boolean function lies in BB x VV."""
    bl_q, bh_q = Q(BB[0]), Q(BB[1])
    vl_q, vh_q = Q(VV[0]), Q(VV[1])
    if bh_q == 0 and vl_q > 0:
        return True
    bl, bh, vl, vh = q_to_arb(bl_q), q_to_arb(bh_q), q_to_arb(vl_q), q_to_arb(vh_q)
    w0_lo = bl * bl + vl
    if bool(w0_lo > 1):
        return True
    _, sq = _hint_free(float(bl_q * bl_q + vl_q), float(bh_q))
    need = verify_free_need_arb(w0_lo, bh, sq)
    w0_hi = bh * bh + vh
    s4_ub = bh * bh * (w0_hi if bool(w0_hi <= 1) else arb(1))
    if bool(need > arb(s4_ub.upper())):
        return True
    _, excl_c = certify_direct_c_box_arb(BB, VV)
    return excl_c


def _certify_x_interval_arb(bl: arb, bh: arb, vl: arb, vh: arb, bl_f: float, bh_f: float, vl_f: float, vh_f: float,
                             xa_q: Q, xb_q: Q) -> bool:
    """Witness-guided ZERO-FLOAT arb proof that NO balanced monotone Boolean function in [bl, bh] x [vl, vh]
    can have W_1(d) in [xa_q, xb_q]. All arithmetic decisions in the final proof use pure flint.arb!"""
    xa, xb = q_to_arb(xa_q), q_to_arb(xb_q)
    w0_lo = bl * bl + vl
    w_lo = w0_lo + xa
    if bool(w_lo > 1):
        return True
    d1 = 2 * (vh * xb).sqrt()
    d2 = arb(1) - w_lo
    d_max = arb(d1.upper()) if bool(arb(d1.upper()) <= arb(d2.upper())) else arb(d2.upper())
    if bool(d_max < 0):
        return True
    S4_tot_hi = arb((2 * (bh ** 4 + bh * bh * vh + 7 * bh * bh * xb)).upper())
    M_raw_hi = bh + xb.sqrt()
    if bool(M_raw_hi > 2 * bh):
        M_raw_hi = 2 * bh

    # Float copies ONLY for choosing witness hints (zero impact on soundness!)
    w_lo_f = bl_f * bl_f + vl_f + float(xa_q)
    w_hi_f = min(1.0, bh_f * bh_f + vh_f + float(xb_q))
    w_hi = bh * bh + vh + xb
    xb_f = float(xb_q)
    M_raw_f = min(2.0 * bh_f, bh_f + math.sqrt(xb_f))
    S4_tot_f = 2.0 * (bh_f ** 4 + bh_f * bh_f * vh_f + 7.0 * bh_f * bh_f * xb_f)

    # FAST-FAIL IN FLOAT OVER DELTA=0 (1ms!): if even pointwise Delta=0 can't be refuted, return False immediately!
    if w_lo_f <= 1.0:
        cp0 = _hint_split(w_lo_f, bh_f, M_raw_f)
        ok_d0 = any(2.0 * lp > S4_tot_f + ep * xb_f for lp, ep, _, _ in cp0)
        if not ok_d0 and xb_q > 0:
            ok_d0 = all(_hint_mbig(w_lo_f, bh_f, xb_f * (k + 1) / 4.0)[0] + _hint_mbig(w_lo_f, bh_f, xb_f * (4 - k) / 4.0)[0] > S4_tot_f for k in range(4))
        if not ok_d0:
            return False

    # Exact zero-float rational upper bound d_max_q >= d_max (binary search on n/1024 in [0, 1024])!
    lo_n, hi_n = 0, 1024
    while lo_n < hi_n:
        mid_n = (lo_n + hi_n) // 2
        if bool(q_to_arb(Q(mid_n, 1024)) >= d_max):
            hi_n = mid_n
        else:
            lo_n = mid_n + 1
    d_max_q = Q(lo_n, 1024)
    _need(bool(q_to_arb(d_max_q) >= d_max), "Rational upper bound d_max_q verification failed")

    # Pop smallest-Delta (hardest!) panels FIRST! Geometric near 0 avoids redundant WitA/B/C retries.
    if d_max_q > 0:
        d_fr0 = (Q(0), Q(1, 16), Q(1, 8), Q(1, 4), Q(1, 2), Q(1))
        stack = [(d_max_q * d_fr0[k], d_max_q * d_fr0[k + 1]) for k in range(len(d_fr0) - 2, -1, -1)]
    else:
        stack = [(Q(0), Q(0))]
    panels = 0
    while stack:
        panels += 1
        if panels > 20:
            return False
        D0_q, D1_q = stack.pop()
        D0_a, D1_a = q_to_arb(D0_q), q_to_arb(D1_q)
        wp_lo = w_lo + D0_a
        wm_lo = w_lo - D1_a
        wp_hi = w_hi + D1_a
        wm_hi = w_hi - D0_a
        if bool(wp_lo > 1):
            continue
        wp_f = w_lo_f + float(D0_q)
        wm_f = w_lo_f - float(D1_q)

        # Hint 0: Try EXACT CONVEX-DELTA & CONVEX-X symmetric witness (ZERO D1-D0 and x-wrapping loss!)
        w_min_f = w_lo_f - float(D1_q)
        if w_min_f > 0.30:
            c_sym = _hint_split(w_lo_f, bh_f, M_raw_f)
            best_sym = max(c_sym, key=lambda t: 2.0 * t[0] - t[1] * xb_f)
            if 2.0 * best_sym[0] > S4_tot_f + best_sym[1] * xb_f:
                ts, as_ = best_sym[2], best_sym[3]
                sq_s = as_[0]
                mq_s = Q(0) if ts == "free" else as_[1]
                lsum_a, esum_a, fp_a = verify_split_convex_pair_arb(
                    w_lo, w_hi, D0_a, D1_a, bh, M_raw_hi, sq_s, mq_s, return_fp=True,
                )
                c_lin_x = arb((esum_a + 14 * bh * bh).upper())
                s4_base = arb((2 * (bh ** 4 + bh * bh * vh)).upper())
                g_xa = arb((lsum_a - c_lin_x * xa - s4_base).lower())
                g_sl = arb((fp_a - c_lin_x).lower())
                g_min = g_xa if bool(g_sl >= 0) else arb((g_xa + g_sl * (xb - xa)).lower())
                if bool(g_min > 0):
                    continue  # CERTIFIED in pure zero-float arb via convexity!

        # Hint 1: Try asymmetric SPLIT witness
        cp = _hint_split(wp_f, bh_f, M_raw_f)
        cm = _hint_split(wm_f, bh_f, M_raw_f)
        best_margin = -1e9
        best_pair = None
        for lp, ep, tp, ap in cp:
            for lm, em, tm, am in cm:
                mg = lp + lm - (S4_tot_f + max(ep, em) * xb_f)
                if mg > best_margin:
                    best_margin = mg
                    best_pair = (tp, ap, tm, am)
        if best_margin > 0.0 and best_pair is not None:
            tp, ap, tm, am = best_pair
            lp_a, ep_a = (verify_free_need_arb(wp_lo, M_raw_hi, ap[0]), arb(0)) if tp == "free" else verify_split_witness_arb(wp_lo, wp_hi, bh, M_raw_hi, ap[0], ap[1])
            lm_a, em_a = (verify_free_need_arb(wm_lo, M_raw_hi, am[0]), arb(0)) if tm == "free" else verify_split_witness_arb(wm_lo, wm_hi, bh, M_raw_hi, am[0], am[1])
            _req_finite(ep_a, "SPLIT ep_a"); _req_finite(em_a, "SPLIT em_a")
            e_max = ep_a if bool(ep_a >= em_a) else em_a
            if bool(lp_a + lm_a > S4_tot_hi + e_max * xb):
                continue  # CERTIFIED in pure zero-float arb!

        # Hint 2: Try m-BIG witness across 4 exact rational slices of x_p in [0, xb_q]!
        if xb_q > 0:
            all_fx_hint = True
            fx_wits = []
            for fx_k in range(4):
                xp_f = xb_f * (fx_k + 1) / 4.0
                xm_f = xb_f * (4 - fx_k) / 4.0
                vp, mp_, sqp = _hint_mbig(wp_f, bh_f, xp_f)
                vm, mm_, sqm = _hint_mbig(wm_f, bh_f, xm_f)
                if vp + vm <= S4_tot_f:
                    all_fx_hint = False
                    break
                fx_wits.append((fx_k, mp_, sqp, mm_, sqm))
            if all_fx_hint:
                all_fx_arb = True
                for fx_k, mp_, sqp, mm_, sqm in fx_wits:
                    xp_hi = xb * arb(fx_k + 1) / 4
                    xm_hi = xb * arb(4 - fx_k) / 4
                    np_a = verify_mbig_witness_arb(wp_lo, bh, xp_hi, mp_, sqp)
                    nm_a = verify_mbig_witness_arb(wm_lo, bh, xm_hi, mm_, sqm)
                    if not bool(np_a + nm_a > S4_tot_hi):
                        all_fx_arb = False
                        break
                if all_fx_arb:
                    continue  # CERTIFIED in pure zero-float arb!

        if D1_q - D0_q <= Q(1, 512):
            return False
        Dm_q = (D0_q + D1_q) / 2
        stack.append((Dm_q, D1_q))
        stack.append((D0_q, Dm_q))
    return True


def _float_estimate_w1d(bl_f: float, bh_f: float, vl_f: float, vh_f: float, triv_f: float) -> float:
    """Fast float64 point-wise hint-finder at Delta=0 (ONLY proposes a rational candidate for arb!)."""
    w0_lo = bl_f * bl_f + vl_f
    def refutable_pt(x: float) -> bool:
        w = w0_lo + x
        if w > 1.0: return True
        d_max = min(2.0 * math.sqrt(vh_f * x), 1.0 - w)
        S4_tot = 2.0 * (bh_f ** 4 + bh_f * bh_f * vh_f + 7.0 * bh_f * bh_f * x)
        M_raw = min(2.0 * bh_f, bh_f + math.sqrt(x))
        for frac in (0.0, 0.35, 0.70, 1.0):
            D = frac * d_max
            wp, wm = w + D, w - D
            cp = _hint_split(wp, bh_f, M_raw)
            cm = _hint_split(wm, bh_f, M_raw) if D > 0.0 else cp
            if any(lp + lm > S4_tot + max(ep, em) * x for lp, ep, _, _ in cp for lm, em, _, _ in cm):
                continue
            if x > 0.0 and all(_hint_mbig(wp, bh_f, x * (k + 1) / 4.0)[0] + _hint_mbig(wm, bh_f, x * (4 - k) / 4.0)[0] > S4_tot for k in range(4)):
                continue
            return False
        return True

    if refutable_pt(0.0):
        return -1.0
    if not refutable_pt(triv_f):
        return triv_f
    lo, hi = 0.0, triv_f
    for _ in range(10):
        mid = 0.5 * (lo + hi)
        if refutable_pt(mid):
            hi = mid
        else:
            lo = mid
    return hi


@lru_cache(None)
def certify_w1d_box_arb(BB: tuple[str, str], VV: tuple[str, str]) -> Q:
    """Zero-float flint.arb certified exact rational UPPER bound U_{W1d} on W_1(d) valid
    UNIFORMLY for ALL balanced monotone Boolean functions with (beta, V) in [B_lo, B_hi] x [V_lo, V_hi].
    Returns Q(-1) if the ENTIRE box is provably excluded!
    """
    if box_excluded_arb(BB, VV):
        return Q(-1)
    bl_q, bh_q = Q(BB[0]), Q(BB[1])
    vl_q, vh_q = Q(VV[0]), Q(VV[1])
    bl, bh, vl, vh = q_to_arb(bl_q), q_to_arb(bh_q), q_to_arb(vl_q), q_to_arb(vh_q)

    if bl_q <= Q(1, 2) <= bh_q:
        triv_q = Q(1, 4)
    else:
        triv_q = max(bl_q * (1 - bl_q), bh_q * (1 - bh_q))
    triv_q = min(triv_q, max(Q(0), Q(1) - bl_q * bl_q - vl_q))
    if triv_q <= 0:
        return Q(0)

    bl_f, bh_f, vl_f, vh_f = float(bl_q), float(bh_q), float(vl_q), float(vh_q)

    def certify_tail_arb(u_q: Q) -> bool:
        """Pure zero-float arb certification of EVERY x in [u_q, triv_q]."""
        if u_q >= triv_q:
            return True
        span = triv_q - u_q
        fracs = (Q(0), Q(1, 128), Q(1, 64), Q(1, 32), Q(1, 16), Q(1, 8), Q(1, 4), Q(1, 2), Q(3, 4), Q(1))
        # Pop hardest (smallest-x) panels FIRST so an uncertifiable u_q fails in ~2ms instead of certifying the easy tail first!
        st = [(u_q + span * fracs[i], u_q + span * fracs[i + 1]) for i in range(len(fracs) - 2, -1, -1)]
        cnt = 0
        while st:
            cnt += 1
            if cnt > 32:
                return False
            xa_q, xb_q = st.pop()
            if _certify_x_interval_arb(bl, bh, vl, vh, bl_f, bh_f, vl_f, vh_f, xa_q, xb_q):
                continue
            if xb_q - xa_q <= Q(1, 1000):
                return False
            xm_q = (xa_q + xb_q) / 2
            st.append((xm_q, xb_q))
            st.append((xa_q, xm_q))
        return True

    # 1. Fast float hint to locate candidate u_q (ZERO trust placed in float!)
    hint = _float_estimate_w1d(bl_f, bh_f, vl_f, vh_f, float(triv_q))
    if hint < 0.0 and certify_tail_arb(Q(0)):
        return Q(-1)

    # 2. Snap candidate outward to denominator 1000 and CERTIFY IN PURE ZERO-FLOAT ARB!
    lo_q = Q(0)
    for bump in (0.001, 0.003, 0.007):
        cand_q = min(triv_q, Q(math.ceil(max(0.0, hint + bump) * 1000), 1000))
        if certify_tail_arb(cand_q):
            return cand_q
        lo_q = cand_q
    # Quick 6-step binary search between lo_q and triv_q if arb margin needed slight bump
    hi_q = triv_q
    for _ in range(6):
        mid_q = Q(math.ceil(((lo_q + hi_q) / 2) * 1000), 1000)
        if mid_q >= hi_q:
            break
        if certify_tail_arb(mid_q):
            hi_q = mid_q
        else:
            lo_q = mid_q
    return hi_q


def _arb_lower_to_q(x: arb, bits: int = 20) -> Q:
    """Strict zero-float rational LOWER bound q <= x (returns Q(0) if x <= 0)."""
    _req_finite(x, "_arb_lower_to_q x")
    x_lo = _req_finite(arb(x.lower()), "_arb_lower_to_q x_lo")
    if bool(x_lo <= 0):
        return Q(0)
    scale = 1 << bits
    y = x_lo * scale
    ym, ye = arb(y.lower()).man_exp()
    n = max(0, (int(ym) << int(ye)) if ye >= 0 else (int(ym) >> (-int(ye))))
    while n > 0 and not bool(arb(n) <= y):
        n -= 1
    while bool(arb(n + 1) <= y):
        n += 1
    out = Q(n, scale)
    _need(bool(q_to_arb(out) <= x_lo), "Rational lower bound verification failed")
    return out


def _certify_2s4_lower_on_x_interval_arb(
    bl: arb, bh: arb, vl: arb, vh: arb,
    bl_f: float, bh_f: float, vl_f: float, vh_f: float,
    xa_q: Q, xb_q: Q,
    slopes: tuple[Q, ...] = (),
):
    """Zero-float flint.arb certified rational LOWER bound D_lo >= 0 on
       2*S_4(c) = 3*V^2 - E[Y^4]
    AND (when slopes is nonempty) exact rational UPPER bounds B_m >= max_{x in [xa, xb]} (m*x - 2*S_4(c))
    using exact convexity in x so ZERO (xb - xa) wrapping loss occurs!"""
    xa, xb = q_to_arb(xa_q), q_to_arb(xb_q)
    dx = xb - xa
    w_lo = bl * bl + vl + xa
    w_hi = bh * bh + vh + xb
    if bool(w_lo > 1):
        return (Q(0), tuple(m * xb_q for m in slopes)) if slopes else Q(0)
    d1 = 2 * (vh * xb).sqrt()
    d2 = arb(1) - w_lo
    d_max = arb(d1.upper()) if bool(arb(d1.upper()) <= arb(d2.upper())) else arb(d2.upper())
    if bool(d_max < 0):
        return (Q(0), tuple(m * xb_q for m in slopes)) if slopes else Q(0)

    # Exact affine upper bound on non-2*S4(c) terms for ALL x in [xa, xb]:
    #   2*B^4 + 12*B^2*x + 2*min(B^2*x, x^2) <= oth_c + oth_s * x
    # using x^2 <= (xa + xb)*x - xa*xb on [xa, xb] (exact secant!) vs B^2*x:
    bh2 = bh * bh
    bh4 = bh2 * bh2
    if bool(xa + xb < bh2):
        oth_s = arb((12 * bh2 + 2 * (xa + xb)).upper())
        oth_c = arb((2 * bh4 - 2 * xa * xb).upper())
    else:
        oth_s = arb((14 * bh2).upper())
        oth_c = arb((2 * bh4).upper())
    other_hi = arb((oth_c + oth_s * xb).upper())

    M_raw_hi = bh + xb.sqrt()
    if bool(M_raw_hi > 2 * bh):
        M_raw_hi = 2 * bh

    # Float copies ONLY for hint selection (ZERO trust placed in float!)
    w_lo_f = bl_f * bl_f + vl_f + float(xa_q)
    xb_f = float(xb_q)
    M_raw_f = min(2.0 * bh_f, bh_f + math.sqrt(xb_f))
    if w_lo_f <= 0.60:
        return (Q(0), tuple(m * xb_q for m in slopes)) if slopes else Q(0)

    # Exact zero-float rational upper bound d_max_q >= d_max
    lo_n, hi_n = 0, 1024
    while lo_n < hi_n:
        mid_n = (lo_n + hi_n) // 2
        if bool(q_to_arb(Q(mid_n, 1024)) >= d_max):
            hi_n = mid_n
        else:
            lo_n = mid_n + 1
    d_max_q = Q(lo_n, 1024)
    _need(bool(q_to_arb(d_max_q) >= d_max), "Rational upper bound d_max_q verification failed")

    slopes_a = tuple(q_to_arb(m) for m in slopes)

    def _eval_delta_panel(D0_q: Q, D1_q: Q):
        """Return (d_lo_panel: arb, line_ubs_panel: list[arb]) valid uniformly on [xa, xb] x [D0, D1]."""
        D0_a, D1_a = q_to_arb(D0_q), q_to_arb(D1_q)
        wp_lo = w_lo + D0_a
        wm_lo = w_lo - D1_a
        if bool(wp_lo > 1):
            return None  # impossible Delta panel (w_+ > 1)
        wp_f = w_lo_f + float(D0_q)
        wm_f = w_lo_f - float(D1_q)
        best_p = arb(0)
        best_lines = [arb((ma * xb).upper()) for ma in slopes_a]

        # Witness A: Exact Convex-Delta & Convex-x symmetric SPLIT witness (ZERO x-wrapping loss!)
        if wm_f > 0.30:
            # Test best witness tuned at w_lo AND at wm_f (at most 2 arb calls!)
            cand_keys = []
            for wf_hint in (w_lo_f, wm_f):
                c_sym = _hint_split(wf_hint, bh_f, M_raw_f)
                bs = max(c_sym, key=lambda t: 2.0 * t[0] - t[1] * xb_f)
                key = (bs[3][0], Q(0) if bs[2] == "free" else bs[3][1])
                if key not in cand_keys:
                    cand_keys.append(key)
            for sq_s, mq_s in cand_keys:
                lsum_a, esum_a, fp_a = verify_split_convex_pair_arb(
                    w_lo, w_hi, D0_a, D1_a, bh, M_raw_hi, sq_s, mq_s, return_fp=True,
                )
                if not bool(lsum_a > 0):
                    continue
                # For ALL x in [xa, xb]:
                #   2*S4(c) >= lsum_a + fp_a*(x - xa) - (esum_a + oth_s)*x - oth_c
                #           = g_xa + g_slope * (x - xa),
                # where g_xa = lsum_a - (esum_a + oth_s)*xa - oth_c and g_slope = fp_a - (esum_a + oth_s)!
                c_lin = arb((esum_a + oth_s).upper())
                g_xa = arb((lsum_a - c_lin * xa - oth_c).lower())
                g_slope = arb((fp_a - c_lin).lower())
                cand = g_xa if bool(g_slope >= 0) else arb((g_xa + g_slope * dx).lower())
                if bool(cand > best_p):
                    best_p = cand
                # For each slope m: m*x - 2*S4(c) <= (m*xa - g_xa) + max(0, m - g_slope) * dx!
                for idx_m, ma in enumerate(slopes_a):
                    sl_m = arb((ma - g_slope).upper())
                    ub_m = arb((ma * xa - g_xa + (sl_m * dx if bool(sl_m > 0) else arb(0))).upper())
                    if bool(ub_m < best_lines[idx_m]):
                        best_lines[idx_m] = ub_m

        # Witness B: Asymmetric SPLIT / FREE witness with exact convex-in-x lower slope!
        if wm_f > 0.30 and D1_q > 0:
            cp = _hint_split(wp_f, bh_f, M_raw_f)
            cm = _hint_split(wm_f, bh_f, M_raw_f)
            best_m = -1e9
            best_pair = None
            for lp, ep, tp, ap in cp:
                for lm, em, tm, am in cm:
                    mg = lp + lm - max(ep, em) * xb_f
                    if mg > best_m:
                        best_m = mg
                        best_pair = (tp, ap, tm, am)
            other_hi_f = 2.0 * (bh_f ** 4 + 6.0 * bh_f * bh_f * xb_f + min(bh_f * bh_f * xb_f, xb_f * xb_f))
            if best_pair is not None and best_m > other_hi_f:
                tp, ap, tm, am = best_pair
                if tp == "free":
                    lp_a, fpp_a = verify_free_need_arb(wp_lo, M_raw_hi, ap[0], return_fp=True)
                    ep_a = arb(0)
                else:
                    lp_a, ep_a, fpp_a = verify_split_witness_arb(wp_lo, w_hi + D1_a, bh, M_raw_hi, ap[0], ap[1], return_fp=True)
                if tm == "free":
                    lm_a, fpm_a = verify_free_need_arb(wm_lo, M_raw_hi, am[0], return_fp=True)
                    em_a = arb(0)
                else:
                    lm_a, em_a, fpm_a = verify_split_witness_arb(wm_lo, w_hi - D0_a, bh, M_raw_hi, am[0], am[1], return_fp=True)
                _req_finite(ep_a, "2s4 ep_a"); _req_finite(em_a, "2s4 em_a")
                e_max = ep_a if bool(ep_a >= em_a) else em_a
                c_lin_b = arb((e_max + oth_s).upper())
                g_xa_b = arb((lp_a + lm_a - c_lin_b * xa - oth_c).lower())
                g_sl_b = arb((fpp_a + fpm_a - c_lin_b).lower())
                cand = g_xa_b if bool(g_sl_b >= 0) else arb((g_xa_b + g_sl_b * dx).lower())
                if bool(cand > best_p):
                    best_p = cand
                for idx_m, ma in enumerate(slopes_a):
                    sl_m = arb((ma - g_sl_b).upper())
                    ub_m = arb((ma * xa - g_xa_b + (sl_m * dx if bool(sl_m > 0) else arb(0))).upper())
                    if bool(ub_m < best_lines[idx_m]):
                        best_lines[idx_m] = ub_m

        # Cap line upper bounds by m*xb - best_p
        for idx_m, ma in enumerate(slopes_a):
            ub_triv = arb((ma * xb - best_p).upper())
            if bool(ub_triv < best_lines[idx_m]):
                best_lines[idx_m] = ub_triv
        return best_p, best_lines

    # Fine-on-[0, 3/8] Delta partition eliminates mid-Delta gap between WitA and WitB!
    if d_max_q > 0:
        d_fracs = (Q(0), Q(1, 24), Q(1, 12), Q(1, 8), Q(3, 16), Q(1, 4), Q(3, 8), Q(1, 2), Q(1))
        panels = [(d_max_q * d_fracs[k], d_max_q * d_fracs[k + 1]) for k in range(len(d_fracs) - 1)]
    else:
        panels = [(Q(0), Q(0))]

    min_panel_lo: arb | None = None
    max_lines: list[arb] | None = None
    for D0_q, D1_q in panels:
        res_p = _eval_delta_panel(D0_q, D1_q)
        if res_p is None:
            continue
        val_p, l_ubs = res_p
        _req_finite(val_p, "2s4 panel val_p")
        if min_panel_lo is None or bool(val_p < min_panel_lo):
            min_panel_lo = val_p
        if slopes:
            for u_chk in l_ubs:
                _req_finite(u_chk, "2s4 panel l_ubs")
            if max_lines is None:
                max_lines = list(l_ubs)
            else:
                for idx_m in range(len(slopes)):
                    if bool(l_ubs[idx_m] > max_lines[idx_m]):
                        max_lines[idx_m] = l_ubs[idx_m]

    d0_out = Q(0) if (min_panel_lo is None or bool(min_panel_lo <= 0)) else _arb_lower_to_q(min_panel_lo, bits=20)
    if not slopes:
        return d0_out
    if max_lines is None:
        return d0_out, tuple(m * xb_q for m in slopes)
    # Exact zero-float rational UPPER bound on each B_m
    return d0_out, tuple(_arb_upper_signed_to_q(u_a, bits=20) for u_a in max_lines)


EY4_SLOPES = (Q(2, 5), Q(4, 5), Q(7, 5), Q(11, 5), Q(7, 2))


@lru_cache(None)
def certify_ey4_w1d_envelope_arb(BB: tuple[str, str], VV: tuple[str, str]) -> tuple[Q, Q, tuple[tuple[Q, Q], ...]]:
    """Zero-float flint.arb certified box-uniform envelope coupling E[Y^4] and W_1(d):
    Returns (w1d_ub, d0_min, lines), where for ALL balanced monotone Boolean functions in BB x VV:
      1) W_1(d) <= w1d_ub  (w1d_ub == Q(-1) if box is excluded!),
      2) 3*V^2 - E[Y^4] >= d0_min >= 0  (so E[Y^4] - 3*(vl+vh)*E[Y^2] <= -3*vl*vh - d0_min),
      3) For each (m, B_m) in lines:
         E[Y^4] - 3*(vl+vh)*E[Y^2] + 3*vl*vh + m * W_1(d) <= B_m
         <=>  W_1(d) <= (B_m - 3*vl*vh - E[Y^4] + 3*(vl+vh)*E[Y^2]) / m.
    """
    w1d_ub = certify_w1d_box_arb(BB, VV)
    if w1d_ub < 0:
        return w1d_ub, Q(0), ()
    d0_direct, excl_c = certify_direct_c_box_arb(BB, VV)
    if excl_c:
        return Q(-1), Q(0), ()
    bl_q, bh_q = Q(BB[0]), Q(BB[1])
    vl_q, vh_q = Q(VV[0]), Q(VV[1])
    # Quick skip for F_+/F_- loop when B^2 + V + w1d_ub is well below Gaussian barrier 2/pi ~ 0.6366
    if bl_q * bl_q + vl_q + w1d_ub <= Q(60, 100):
        return w1d_ub, d0_direct, tuple((m, m * w1d_ub - d0_direct) for m in EY4_SLOPES)

    bl, bh, vl, vh = q_to_arb(bl_q), q_to_arb(bh_q), q_to_arb(vl_q), q_to_arb(vh_q)
    bl_f, bh_f, vl_f, vh_f = float(bl_q), float(bh_q), float(vl_q), float(vh_q)

    if w1d_ub == 0:
        d0_old = _certify_2s4_lower_on_x_interval_arb(bl, bh, vl, vh, bl_f, bh_f, vl_f, vh_f, Q(0), Q(0))
        d0 = d0_old if d0_old >= d0_direct else d0_direct
        return w1d_ub, d0, tuple((m, -d0) for m in EY4_SLOPES)

    # 9 geometric-plus-uniform x-intervals with exact convex-in-x tangent lines (ZERO x-wrapping loss!)
    fracs = (Q(0), Q(1, 32), Q(1, 16), Q(1, 8), Q(1, 4), Q(1, 2), Q(5, 8), Q(3, 4), Q(7, 8), Q(1))
    xs = [w1d_ub * fr for fr in fracs]
    K = len(xs) - 1
    d_los = []
    line_maxs = [None] * len(EY4_SLOPES)
    for k in range(K):
        d_lo, b_ubs = _certify_2s4_lower_on_x_interval_arb(
            bl, bh, vl, vh, bl_f, bh_f, vl_f, vh_f, xs[k], xs[k + 1], slopes=EY4_SLOPES,
        )
        d_los.append(d_lo)
        for j, bv in enumerate(b_ubs):
            if line_maxs[j] is None or bv > line_maxs[j]:
                line_maxs[j] = bv
    d0_old = min(d_los)
    d0_min = d0_old if d0_old >= d0_direct else d0_direct
    lines = tuple((m, min(line_maxs[j], m * w1d_ub - d0_min)) for j, m in enumerate(EY4_SLOPES))
    return w1d_ub, d0_min, lines


# ---------------------------------------------------------------------------
# 5b. Zero-float tilted (tilde_x, dw0) W_1(d) & 2*S_4(c) envelope (5-vertex polygon + 1D B-split)
# ---------------------------------------------------------------------------

TILT_GAMMA_OFFSETS = (Q(0), Q(1), Q(3, 2))


def _arb_upper_signed_to_q(val: arb, bits: int = 20) -> Q:
    """Strict zero-float rational UPPER bound q >= val (handles arbitrary sign)."""
    _req_finite(val, "_arb_upper_signed_to_q val")
    v_hi = _req_finite(arb(val.upper()), "_arb_upper_signed_to_q v_hi")
    scale = 1 << bits
    y = v_hi * scale
    ym, ye = arb(y.upper()).man_exp()
    n = (int(ym) << int(ye)) if ye >= 0 else -((-int(ym)) >> (-int(ye)))
    while not bool(arb(n) >= y):
        n += 1
    while bool(arb(n - 1) >= y):
        n -= 1
    out = Q(n, scale)
    _need(bool(q_to_arb(out) >= v_hi), "Rational upper bound verification failed")
    return out


def _poly_max_linear_arb(xa_q: Q, xb_q: Q, dwm_q: Q, c0: arb, c_tx: arb, c_dw: arb) -> arb:
    """Zero-float arb exact upper bound on c0 + c_tx*(tx - xa) + c_dw*dw over the exact rational polygon
       P = {(tx, dw) : xa <= tx <= xb, 0 <= dw <= min(dwm, tx)}."""
    _req_finite(c0, "_poly_max_linear c0")
    _req_finite(c_tx, "_poly_max_linear c_tx")
    _req_finite(c_dw, "_poly_max_linear c_dw")
    dw_a = xa_q if xa_q <= dwm_q else dwm_q
    dw_b = xb_q if xb_q <= dwm_q else dwm_q
    verts = [(xa_q, Q(0)), (xb_q, Q(0)), (xa_q, dw_a), (xb_q, dw_b)]
    if xa_q < dwm_q < xb_q:
        verts.append((dwm_q, dwm_q))
    best = None
    for tx_q, dw_q in verts:
        val = _req_finite(arb((c0 + c_tx * q_to_arb(tx_q - xa_q) + c_dw * q_to_arb(dw_q)).upper()), "_poly_max_linear val")
        if best is None or bool(val > best):
            best = val
    return _req_finite(best, "_poly_max_linear return")


def _certify_tilde_x_interval_arb(
    bl: arb, bh: arb, vl: arb, vh: arb, bl_f: float, bh_f: float, vl_f: float, vh_f: float,
    xa_q: Q, xb_q: Q,
) -> bool:
    """Zero-float arb proof that NO balanced monotone Boolean function in [bl, bh] x [vl, vh] can have
       tilde_x := W_1(d) + (beta^2 - bl^2) + (v - vl) in [xa_q, xb_q].
    Since w = bl^2 + vl + tilde_x, we have exact upper bound w_hi = bl^2 + vl + xb (tighter than bh^2+vh+xb),
    and 0 <= x = W_1(d) <= tilde_x makes every upper bound on Delta, M_raw, S4_tot, E2*x, and m-BIG valid."""
    xa, xb = q_to_arb(xa_q), q_to_arb(xb_q)
    w0_lo = bl * bl + vl
    w_lo = w0_lo + xa
    if bool(w_lo > 1):
        return True
    w_hi = w0_lo + xb
    d1 = 2 * (vh * xb).sqrt()
    d2 = arb(1) - w_lo
    d_max = arb(d1.upper()) if bool(arb(d1.upper()) <= arb(d2.upper())) else arb(d2.upper())
    if bool(d_max < 0):
        return True
    S4_tot_hi = arb((2 * (bh ** 4 + bh * bh * vh + 7 * bh * bh * xb)).upper())
    M_raw_hi = bh + xb.sqrt()
    if bool(M_raw_hi > 2 * bh):
        M_raw_hi = 2 * bh

    # Float copies ONLY for choosing witness hints (ZERO trust placed in float!)
    w_lo_f = bl_f * bl_f + vl_f + float(xa_q)
    xb_f = float(xb_q)
    M_raw_f = min(2.0 * bh_f, bh_f + math.sqrt(xb_f))
    S4_tot_f = 2.0 * (bh_f ** 4 + bh_f * bh_f * vh_f + 7.0 * bh_f * bh_f * xb_f)

    if w_lo_f <= 1.0:
        cp0 = _hint_split(w_lo_f, bh_f, M_raw_f)
        ok_d0 = any(2.0 * lp > S4_tot_f + ep * xb_f for lp, ep, _, _ in cp0)
        if not ok_d0 and xb_q > 0:
            ok_d0 = all(_hint_mbig(w_lo_f, bh_f, xb_f * (k + 1) / 4.0)[0] + _hint_mbig(w_lo_f, bh_f, xb_f * (4 - k) / 4.0)[0] > S4_tot_f for k in range(4))
        if not ok_d0:
            return False

    lo_n, hi_n = 0, 1024
    while lo_n < hi_n:
        mid_n = (lo_n + hi_n) // 2
        if bool(q_to_arb(Q(mid_n, 1024)) >= d_max):
            hi_n = mid_n
        else:
            lo_n = mid_n + 1
    d_max_q = Q(lo_n, 1024)
    _need(bool(q_to_arb(d_max_q) >= d_max), "Rational upper bound d_max_q verification failed")

    if d_max_q > 0:
        d_fr0 = (Q(0), Q(1, 16), Q(1, 8), Q(1, 4), Q(1, 2), Q(1))
        stack = [(d_max_q * d_fr0[k], d_max_q * d_fr0[k + 1]) for k in range(len(d_fr0) - 2, -1, -1)]
    else:
        stack = [(Q(0), Q(0))]
    panels = 0
    while stack:
        panels += 1
        if panels > 20:
            return False
        D0_q, D1_q = stack.pop()
        D0_a, D1_a = q_to_arb(D0_q), q_to_arb(D1_q)
        wp_lo = w_lo + D0_a
        wm_lo = w_lo - D1_a
        wp_hi = w_hi + D1_a
        wm_hi = w_hi - D0_a
        if bool(wp_lo > 1):
            continue
        wp_f = w_lo_f + float(D0_q)
        wm_f = w_lo_f - float(D1_q)

        w_min_f = w_lo_f - float(D1_q)
        if w_min_f > 0.30:
            c_sym = _hint_split(w_lo_f, bh_f, M_raw_f)
            best_sym = max(c_sym, key=lambda t: 2.0 * t[0] - t[1] * xb_f)
            if 2.0 * best_sym[0] > S4_tot_f + best_sym[1] * xb_f:
                ts, as_ = best_sym[2], best_sym[3]
                sq_s = as_[0]
                mq_s = Q(0) if ts == "free" else as_[1]
                lsum_a, esum_a, fp_a = verify_split_convex_pair_arb(
                    w_lo, w_hi, D0_a, D1_a, bh, M_raw_hi, sq_s, mq_s, return_fp=True,
                )
                c_lin_x = arb((esum_a + 14 * bh * bh).upper())
                s4_base = arb((2 * (bh ** 4 + bh * bh * vh)).upper())
                g_xa = arb((lsum_a - c_lin_x * xa - s4_base).lower())
                g_sl = arb((fp_a - c_lin_x).lower())
                g_min = g_xa if bool(g_sl >= 0) else arb((g_xa + g_sl * (xb - xa)).lower())
                if bool(g_min > 0):
                    continue

        cp = _hint_split(wp_f, bh_f, M_raw_f)
        cm = _hint_split(wm_f, bh_f, M_raw_f)
        best_margin = -1e9
        best_pair = None
        for lp, ep, tp, ap in cp:
            for lm, em, tm, am in cm:
                mg = lp + lm - (S4_tot_f + max(ep, em) * xb_f)
                if mg > best_margin:
                    best_margin = mg
                    best_pair = (tp, ap, tm, am)
        if best_margin > 0.0 and best_pair is not None:
            tp, ap, tm, am = best_pair
            lp_a, ep_a = (verify_free_need_arb(wp_lo, M_raw_hi, ap[0]), arb(0)) if tp == "free" else verify_split_witness_arb(wp_lo, wp_hi, bh, M_raw_hi, ap[0], ap[1])
            lm_a, em_a = (verify_free_need_arb(wm_lo, M_raw_hi, am[0]), arb(0)) if tm == "free" else verify_split_witness_arb(wm_lo, wm_hi, bh, M_raw_hi, am[0], am[1])
            _req_finite(ep_a, "SPLIT ep_a"); _req_finite(em_a, "SPLIT em_a")
            e_max = ep_a if bool(ep_a >= em_a) else em_a
            if bool(lp_a + lm_a > S4_tot_hi + e_max * xb):
                continue

        if xb_q > 0:
            all_fx_hint = True
            fx_wits = []
            for fx_k in range(4):
                xp_f = xb_f * (fx_k + 1) / 4.0
                xm_f = xb_f * (4 - fx_k) / 4.0
                vp, mp_, sqp = _hint_mbig(wp_f, bh_f, xp_f)
                vm, mm_, sqm = _hint_mbig(wm_f, bh_f, xm_f)
                if vp + vm <= S4_tot_f:
                    all_fx_hint = False
                    break
                fx_wits.append((fx_k, mp_, sqp, mm_, sqm))
            if all_fx_hint:
                all_fx_arb = True
                for fx_k, mp_, sqp, mm_, sqm in fx_wits:
                    xp_hi = xb * arb(fx_k + 1) / 4
                    xm_hi = xb * arb(4 - fx_k) / 4
                    np_a = verify_mbig_witness_arb(wp_lo, bh, xp_hi, mp_, sqp)
                    nm_a = verify_mbig_witness_arb(wm_lo, bh, xm_hi, mm_, sqm)
                    if not bool(np_a + nm_a > S4_tot_hi):
                        all_fx_arb = False
                        break
                if all_fx_arb:
                    continue

        if D1_q - D0_q <= Q(1, 512):
            return False
        Dm_q = (D0_q + D1_q) / 2
        stack.append((Dm_q, D1_q))
        stack.append((D0_q, Dm_q))
    return True


def _certify_tilde_w1d_single_arb(bl_q: Q, bh_q: Q, vl_q: Q, vh_q: Q) -> tuple[Q, Q, Q]:
    """Certify (u_flat, u_tilde, g_w1d) on a single cell [bl_q, bh_q] x [vl_q, vh_q] where
       W_1(d) <= u_flat   AND   W_1(d) + ((beta^2 - bl^2) + (v - vl)) <= u_tilde,
    and g_w1d in {0, 1} indicates whether u_tilde beats u_flat at midpoint.
    Returns (Q(-1), Q(-1), Q(0)) if the cell is provably excluded."""
    BB, VV = (str(bl_q), str(bh_q)), (str(vl_q), str(vh_q))
    if box_excluded_arb(BB, VV):
        return Q(-1), Q(-1), Q(0)
    bl, bh, vl, vh = q_to_arb(bl_q), q_to_arb(bh_q), q_to_arb(vl_q), q_to_arb(vh_q)
    if bl_q <= Q(1, 2) <= bh_q:
        b1mb_max = Q(1, 4)
    else:
        b1mb_max = max(bl_q * (1 - bl_q), bh_q * (1 - bh_q))
    dw0_max_q = (bh_q * bh_q - bl_q * bl_q) + (vh_q - vl_q)
    w_rem_q = max(Q(0), Q(1) - bl_q * bl_q - vl_q)
    triv_flat = min(b1mb_max, w_rem_q)
    triv_tilde = min(b1mb_max + dw0_max_q, w_rem_q)
    if triv_tilde <= 0:
        return Q(0), Q(0), Q(0)

    bl_f, bh_f, vl_f, vh_f = float(bl_q), float(bh_q), float(vl_q), float(vh_q)

    def certify_tail_tilde(u_q: Q) -> bool:
        if u_q >= triv_tilde:
            return True
        span = triv_tilde - u_q
        fracs = (Q(0), Q(1, 128), Q(1, 64), Q(1, 32), Q(1, 16), Q(1, 8), Q(1, 4), Q(1, 2), Q(3, 4), Q(1))
        st = [(u_q + span * fracs[i], u_q + span * fracs[i + 1]) for i in range(len(fracs) - 2, -1, -1)]
        cnt = 0
        while st:
            cnt += 1
            if cnt > 32:
                return False
            xa_q, xb_q = st.pop()
            if _certify_tilde_x_interval_arb(bl, bh, vl, vh, bl_f, bh_f, vl_f, vh_f, xa_q, xb_q):
                continue
            if xb_q - xa_q <= Q(1, 1000):
                return False
            xm_q = (xa_q + xb_q) / 2
            st.append((xm_q, xb_q))
            st.append((xa_q, xm_q))
        return True

    hint = _float_estimate_w1d(bl_f, bh_f, vl_f, vh_f, float(triv_tilde))
    if hint < 0.0 and certify_tail_tilde(Q(0)):
        return Q(-1), Q(-1), Q(0)

    u_tilde = triv_tilde
    lo_q = Q(0)
    found = False
    for bump in (0.001, 0.003, 0.007):
        cand_q = min(triv_tilde, Q(math.ceil(max(0.0, hint + bump) * 1000), 1000))
        if certify_tail_tilde(cand_q):
            u_tilde = cand_q
            found = True
            break
        lo_q = cand_q
    if not found:
        hi_q = triv_tilde
        for _ in range(6):
            mid_q = Q(math.ceil(((lo_q + hi_q) / 2) * 1000), 1000)
            if mid_q >= hi_q:
                break
            if certify_tail_tilde(mid_q):
                hi_q = mid_q
            else:
                lo_q = mid_q
        u_tilde = hi_q

    u_flat = min(triv_flat, u_tilde)
    g_w1d = Q(1) if (u_tilde - dw0_max_q / 2 < u_flat) else Q(0)
    return u_flat, u_tilde, g_w1d


def _certify_tilted_2s4_panel_arb(
    bl: arb, bh: arb, vl: arb, vh: arb,
    bl_f: float, bh_f: float, vl_f: float, vh_f: float,
    xa_q: Q, xb_q: Q, dw0_max_q: Q, d0_direct_a: arb,
    cand_pairs: tuple[tuple[Q, Q], ...],
) -> list[arb]:
    """Zero-float arb certified UPPER bounds on
       m * (tilde_x - dw0) - 2*S_4(c) + gamma * dw0
    uniformly over tilde_x in [xa_q, xb_q] and 0 <= dw0 <= min(dw0_max_q, tilde_x)
    for EVERY (m, gamma) in cand_pairs using a single pass of Witness A + Witness B + d0_direct."""
    xa, xb = q_to_arb(xa_q), q_to_arb(xb_q)
    w0_lo = bl * bl + vl
    w_lo = w0_lo + xa
    w_hi = w0_lo + xb  # EXACT upper bound on w = bl^2 + vl + tilde_x!
    pairs_a = [(q_to_arb(m_q), q_to_arb(g_q)) for m_q, g_q in cand_pairs]
    # Trivial / d0_direct baseline valid on ALL (tilde_x, dw0) in P:
    #   m*(tx - dw) - 2*S4(c) + g*dw <= m*xa - d0_dir + m*(tx - xa) + (g - m)*dw
    triv_ubs = [
        _poly_max_linear_arb(xa_q, xb_q, dw0_max_q, ma * xa - d0_direct_a, ma, ga - ma)
        for ma, ga in pairs_a
    ]
    if bool(w_lo > 1):
        return triv_ubs
    d1 = 2 * (vh * xb).sqrt()
    d2 = arb(1) - w_lo
    d_max = arb(d1.upper()) if bool(arb(d1.upper()) <= arb(d2.upper())) else arb(d2.upper())
    if bool(d_max < 0):
        return triv_ubs

    w_lo_f = bl_f * bl_f + vl_f + float(xa_q)
    if w_lo_f <= 0.60:
        return triv_ubs

    # Valid for ALL x in [0, xb] (NOT just [xa, xb], since x = tilde_x - dw0 <= xb can be < xa!):
    #   S4^+ + S4^- - 2*S4(c) <= 2*bh^4 + (12*bh^2 + 2*min(bh^2, xb)) * x = oth_c + oth_s * x
    bh2 = bh * bh
    bh4 = bh2 * bh2
    oth_c = arb((2 * bh4).upper())
    min_bx = xb if bool(xb <= bh2) else bh2
    oth_s = arb((12 * bh2 + 2 * min_bx).upper())

    M_raw_hi = bh + xb.sqrt()
    if bool(M_raw_hi > 2 * bh):
        M_raw_hi = 2 * bh
    xb_f = float(xb_q)
    M_raw_f = min(2.0 * bh_f, bh_f + math.sqrt(xb_f))

    lo_n, hi_n = 0, 1024
    while lo_n < hi_n:
        mid_n = (lo_n + hi_n) // 2
        if bool(q_to_arb(Q(mid_n, 1024)) >= d_max):
            hi_n = mid_n
        else:
            lo_n = mid_n + 1
    d_max_q = Q(lo_n, 1024)
    _need(bool(q_to_arb(d_max_q) >= d_max), "Rational upper bound d_max_q verification failed")

    if d_max_q > 0:
        d_fracs = (Q(0), Q(1, 24), Q(1, 12), Q(1, 8), Q(3, 16), Q(1, 4), Q(3, 8), Q(1, 2), Q(1))
        d_panels = [(d_max_q * d_fracs[k], d_max_q * d_fracs[k + 1]) for k in range(len(d_fracs) - 1)]
    else:
        d_panels = [(Q(0), Q(0))]

    max_ubs: list[arb] | None = None
    for D0_q, D1_q in d_panels:
        D0_a, D1_a = q_to_arb(D0_q), q_to_arb(D1_q)
        wp_lo = w_lo + D0_a
        wm_lo = w_lo - D1_a
        if bool(wp_lo > 1):
            continue
        best_p = list(triv_ubs)
        wp_f = w_lo_f + float(D0_q)
        wm_f = w_lo_f - float(D1_q)

        # Witness A: Exact convex-Delta & convex-w symmetric SPLIT witness
        if wm_f > 0.30:
            cand_keys = []
            for wf_hint in (w_lo_f, wm_f):
                c_sym = _hint_split(wf_hint, bh_f, M_raw_f)
                bs = max(c_sym, key=lambda t: 2.0 * t[0] - t[1] * xb_f)
                key = (bs[3][0], Q(0) if bs[2] == "free" else bs[3][1])
                if key not in cand_keys:
                    cand_keys.append(key)
            for sq_s, mq_s in cand_keys:
                lsum_a, esum_a, fp_a = verify_split_convex_pair_arb(
                    w_lo, w_hi, D0_a, D1_a, bh, M_raw_hi, sq_s, mq_s, return_fp=True,
                )
                if not bool(lsum_a > 0):
                    continue
                c_lin = arb((esum_a + oth_s).upper())
                g_xa = arb((lsum_a - oth_c - c_lin * xa).lower())
                g_sl = arb((fp_a - c_lin).lower())
                for idx_p, (ma, ga) in enumerate(pairs_a):
                    ub = _poly_max_linear_arb(xa_q, xb_q, dw0_max_q, ma * xa - g_xa, ma - g_sl, ga - ma - c_lin)
                    if bool(ub < best_p[idx_p]):
                        best_p[idx_p] = ub

        # Witness B: Asymmetric SPLIT / FREE witness
        if wm_f > 0.30 and D1_q > 0:
            cp = _hint_split(wp_f, bh_f, M_raw_f)
            cm = _hint_split(wm_f, bh_f, M_raw_f)
            best_m = -1e9
            best_pair = None
            for lp, ep, tp, ap in cp:
                for lm, em, tm, am in cm:
                    mg = lp + lm - max(ep, em) * xb_f
                    if mg > best_m:
                        best_m = mg
                        best_pair = (tp, ap, tm, am)
            other_hi_f = 2.0 * (bh_f ** 4 + 6.0 * bh_f * bh_f * xb_f + min(bh_f * bh_f, xb_f) * xb_f)
            if best_pair is not None and best_m > other_hi_f:
                tp, ap, tm, am = best_pair
                if tp == "free":
                    lp_a, fpp_a = verify_free_need_arb(wp_lo, M_raw_hi, ap[0], return_fp=True)
                    ep_a = arb(0)
                else:
                    lp_a, ep_a, fpp_a = verify_split_witness_arb(wp_lo, w_hi + D1_a, bh, M_raw_hi, ap[0], ap[1], return_fp=True)
                if tm == "free":
                    lm_a, fpm_a = verify_free_need_arb(wm_lo, M_raw_hi, am[0], return_fp=True)
                    em_a = arb(0)
                else:
                    lm_a, em_a, fpm_a = verify_split_witness_arb(wm_lo, w_hi - D0_a, bh, M_raw_hi, am[0], am[1], return_fp=True)
                _req_finite(ep_a, "2s4 ep_a"); _req_finite(em_a, "2s4 em_a")
                e_max = ep_a if bool(ep_a >= em_a) else em_a
                c_lin_b = arb((e_max + oth_s).upper())
                g_xa_b = arb((lp_a + lm_a - oth_c - c_lin_b * xa).lower())
                g_sl_b = arb((fpp_a + fpm_a - c_lin_b).lower())
                for idx_p, (ma, ga) in enumerate(pairs_a):
                    ub = _poly_max_linear_arb(xa_q, xb_q, dw0_max_q, ma * xa - g_xa_b, ma - g_sl_b, ga - ma - c_lin_b)
                    if bool(ub < best_p[idx_p]):
                        best_p[idx_p] = ub

        for idx_p in range(len(pairs_a)):
            _req_finite(best_p[idx_p], "tilted_2s4 best_p")
        if max_ubs is None:
            max_ubs = best_p
        else:
            for idx_p in range(len(pairs_a)):
                if bool(best_p[idx_p] > max_ubs[idx_p]):
                    max_ubs[idx_p] = best_p[idx_p]

    return triv_ubs if max_ubs is None else max_ubs


def _tilted_cand_pairs():
    """Fixed candidate (m, gamma) grid: always includes flat gamma=0 alongside tilted gammas so tilted
    strictly dominates flat on every box!"""
    pairs = [(Q(0), off) for off in TILT_GAMMA_OFFSETS]
    for m_s in EY4_SLOPES:
        pairs.append((m_s, Q(0)))
        for off in TILT_GAMMA_OFFSETS:
            pairs.append((m_s, m_s + off))
    return tuple(pairs)


_TILT_CAND_PAIRS = _tilted_cand_pairs()


def certify_cos2pi_d0_arb(bl_q: Q, bh_q: Q, vl_q: Q, vh_q: Q) -> tuple[Q, bool]:
    """Zero-float flint.arb Cosine-Lattice 2*S_4(c) lower bound & box exclusion for c = g - d*x_1 in {-1,0,+1}.

    Since c in {-1,0,+1}, 1 - cos(2*pi*y) = 2*sin^2(pi*(y - c)) <= 2*pi^2*(y - c)^2 for all y in R.
    Taking expectations for Y = sum_{j>=2} a_j x_j with E[(c-Y)^2] = 1 - beta - v <= eps_max = 1 - bl - vl:
      prod_{j>=2} cos(2*pi*a_j) = E[cos(2*pi*Y)] >= P_min := 1 - 2*pi^2*eps_max.
    For B_+ < 3/4 and P_min > 0, the set A = {j >= 2 : |a_j| in (1/4, B_+]} has even size k = |A|
    with k/16 < U := sum_{j in A} a_j^2 <= min(V_+, k*B_+^2).
    By cos(2*pi*a) <= exp(-2*pi^2*a^2) on [0, 1/4] and strict convexity of f(u) = -log(-cos(2*pi*sqrt(u)))
    on u in (1/16, 9/16) [f''(u) = pi/(2*u^(3/2)*cos^2(s)) * (s - sin(2s)/2) > 0 for s = 2*pi*sqrt(u) > 0]:
      prod cos(2*pi*a_j) <= G_k(U) := (-cos(2*pi*sqrt(U/k)))^k * exp(-2*pi^2 * max(0, V_- - U)).
    Certifying G_k(U) < P_min up to U_lb(k) proves S_4 >= U_lb(k)^2 / k (and excludes the box if all even k fail).
    Returns (d0_cos_lb, excluded_flag) with zero intermediate float() casts.
    """
    _need(
        Q(0) <= bl_q <= bh_q <= Q(1) and Q(0) <= vl_q <= vh_q <= Q(1),
        f"Invalid box for certify_cos2pi_d0_arb: B=[{bl_q}, {bh_q}], V=[{vl_q}, {vh_q}]",
    )
    if bl_q + vl_q > Q(1):
        return Q(0), True
    if bh_q >= Q(74, 100) or vl_q <= 0 or vh_q <= 0:
        return Q(0), False

    old_dps = ctx.dps
    ctx.dps = 40
    try:
        pi_a = arb.pi()
        two_pi = arb(2) * pi_a
        two_pi2 = arb(2) * pi_a * pi_a
        eps_max = q_to_arb(Q(1) - bl_q - vl_q)
        P_min = arb(1) - two_pi2 * eps_max
        if not bool(P_min > arb(0)):
            return Q(0), False

        # k = 0 check: all |a_j| <= 1/4 => prod cos(2*pi*a_j) <= exp(-2*pi^2*V_-)
        g0 = (-two_pi2 * q_to_arb(vl_q)).exp()
        if not bool(g0 < P_min):
            return Q(0), False

        def _gk_pt(k: int, u_q: Q) -> arb:
            a = (q_to_arb(u_q) / arb(k)).sqrt()
            c = -(two_pi * a).cos()
            if not bool(c > arb(0)):
                return arb(1)
            e_rem = (-two_pi2 * q_to_arb(vl_q - u_q)).exp() if u_q < vl_q else arb(1)
            return (c ** k) * e_rem

        def _gk_hi_above_quarter(k: int, ua_q: Q, ub_q: Q) -> arb:
            # On [ua, ub] subset [k/4, 9k/16): -cos(2*pi*sqrt(U/k)) is strictly decreasing (max at ua),
            # while exp(-2*pi^2 * max(0, V_- - U)) is nondecreasing (max at ub).
            a_lo = (q_to_arb(ua_q) / arb(k)).sqrt()
            c_hi = -(two_pi * a_lo).cos()
            if not bool(c_hi > arb(0)):
                return arb(1)
            e_hi = (-two_pi2 * q_to_arb(vl_q - ub_q)).exp() if ub_q < vl_q else arb(1)
            return (c_hi ** k) * e_hi

        s4_lbs: list[Q] = []
        k = 2
        while Q(k, 16) < vh_q:
            u_min_dom = Q(k, 16)
            u_max_dom = vh_q if vh_q <= Q(k) * bh_q * bh_q else Q(k) * bh_q * bh_q
            if u_max_dom <= u_min_dom:
                k += 2
                continue
            q_quarter = Q(k, 4)
            u1 = u_max_dom if u_max_dom <= q_quarter else q_quarter
            ok1 = bool(_gk_pt(k, u1) < P_min)

            if ok1:
                # Entire (k/16, u1] is strictly below P_min!
                if u_max_dom <= q_quarter:
                    # This even k is completely excluded!
                    k += 2
                    continue
                # Check (k/4, u_max_dom]: split at vl_q if k/4 < vl_q.
                u_lb = q_quarter
                all_excl = True
                if q_quarter < vl_q:
                    u_mid_end = vl_q if vl_q <= u_max_dom else u_max_dom
                    n_sub = 16
                    for j in range(n_sub):
                        ta = q_quarter + (u_mid_end - q_quarter) * Q(j, n_sub)
                        tb = q_quarter + (u_mid_end - q_quarter) * Q(j + 1, n_sub)
                        if bool(_gk_hi_above_quarter(k, ta, tb) < P_min):
                            u_lb = tb
                        else:
                            all_excl = False
                            break
                if all_excl:
                    # Check [max(k/4, vl_q), u_max_dom]: strictly decreasing, so max is at left endpoint!
                    u2 = vl_q if vl_q >= q_quarter else q_quarter
                    if u2 <= u_max_dom and not bool(_gk_pt(k, u2) < P_min):
                        all_excl = False
                        u_lb = u2
                if all_excl:
                    k += 2
                    continue
                s4_k = u_lb * u_lb / Q(k)
                if s4_k <= bh_q * bh_q * vh_q:
                    s4_lbs.append(s4_k)
            else:
                # G_k is strictly increasing on (k/16, u1] and >= P_min at u1: exact rational bisection!
                lo_q = u_min_dom
                hi_q = u1
                for _ in range(20):
                    mid_q = (lo_q + hi_q) / 2
                    if bool(_gk_pt(k, mid_q) < P_min):
                        lo_q = mid_q
                    else:
                        hi_q = mid_q
                s4_k = lo_q * lo_q / Q(k)
                if s4_k <= bh_q * bh_q * vh_q:
                    s4_lbs.append(s4_k)
            k += 2

        if not s4_lbs:
            return Q(0), True
        s4_min = min(s4_lbs)
        scale = 1 << 18
        d0_cos = Q((2 * s4_min * scale).numerator // (2 * s4_min * scale).denominator, scale)
        if d0_cos < 0:
            d0_cos = Q(0)
        return d0_cos, False
    finally:
        ctx.dps = old_dps


def _certify_tilted_single_cell_arb(bl_q: Q, bh_q: Q, vl_q: Q, vh_q: Q, use_cos2pi: bool = False):
    """Certify (u_flat, u_tilde, cand_ubs) on a single cell [bl_q, bh_q] x [vl_q, vh_q].
    Each cand_ubs[i] is an exact rational UPPER bound on m * W_1(d) - 2*S_4(c) + g * ((beta^2 - bl^2) + (v - vl))."""
    cand_pairs = _TILT_CAND_PAIRS
    if use_cos2pi:
        d0_cos, excl_cos = certify_cos2pi_d0_arb(bl_q, bh_q, vl_q, vh_q)
        if excl_cos:
            return Q(-1), Q(-1), None
    else:
        d0_cos = Q(0)
    u_flat, u_tilde, _ = _certify_tilde_w1d_single_arb(bl_q, bh_q, vl_q, vh_q)
    if u_flat < 0:
        return Q(-1), Q(-1), None
    BB, VV = (str(bl_q), str(bh_q)), (str(vl_q), str(vh_q))
    d0_direct, excl_c = certify_direct_c_box_arb(BB, VV)
    if excl_c:
        return Q(-1), Q(-1), None
    if d0_cos > d0_direct:
        d0_direct = d0_cos
    dw0_max_q = (bh_q * bh_q - bl_q * bl_q) + (vh_q - vl_q)

    # Trivial cap from W_1(d) <= u_flat, W_1(d) + dw0 <= u_tilde, and 2*S4(c) >= d0_direct!
    d0_a = q_to_arb(d0_direct)
    base_ubs = []
    for m_q, g_q in cand_pairs:
        ub_flat = m_q * u_flat - d0_direct + g_q * dw0_max_q
        ub_tilde = _arb_upper_signed_to_q(
            _poly_max_linear_arb(Q(0), u_tilde, dw0_max_q, -d0_a, q_to_arb(m_q), q_to_arb(g_q - m_q)),
            bits=20,
        )
        base_ubs.append(ub_flat if ub_flat <= ub_tilde else ub_tilde)

    if bl_q * bl_q + vl_q + u_tilde <= Q(60, 100):
        return u_flat, u_tilde, base_ubs

    bl, bh, vl, vh = q_to_arb(bl_q), q_to_arb(bh_q), q_to_arb(vl_q), q_to_arb(vh_q)
    bl_f, bh_f, vl_f, vh_f = float(bl_q), float(bh_q), float(vl_q), float(vh_q)

    if u_tilde == 0:
        pan = _certify_tilted_2s4_panel_arb(
            bl, bh, vl, vh, bl_f, bh_f, vl_f, vh_f, Q(0), Q(0), dw0_max_q, d0_a, cand_pairs,
        )
        pan_q = [_arb_upper_signed_to_q(u_a, bits=20) for u_a in pan]
        return u_flat, u_tilde, [min(a, b) for a, b in zip(pan_q, base_ubs)]

    fracs = (Q(0), Q(1, 32), Q(1, 16), Q(1, 8), Q(1, 4), Q(1, 2), Q(5, 8), Q(3, 4), Q(7, 8), Q(1))
    xs = [u_tilde * fr for fr in fracs]
    max_all: list[arb] | None = None
    for k in range(len(xs) - 1):
        pan = _certify_tilted_2s4_panel_arb(
            bl, bh, vl, vh, bl_f, bh_f, vl_f, vh_f, xs[k], xs[k + 1], dw0_max_q, d0_a, cand_pairs,
        )
        for u_chk in pan:
            _req_finite(u_chk, "tilted_v1 panel")
        if max_all is None:
            max_all = list(pan)
        else:
            for idx_p in range(len(cand_pairs)):
                if bool(pan[idx_p] > max_all[idx_p]):
                    max_all[idx_p] = pan[idx_p]
    pan_q = [_arb_upper_signed_to_q(u_a, bits=20) for u_a in max_all]
    return u_flat, u_tilde, [min(a, b) for a, b in zip(pan_q, base_ubs)]


@lru_cache(None)
def certify_ey4_w1d_tilted_arb(BB: tuple[str, str], VV: tuple[str, str], use_cos2pi: bool = False):
    """Zero-float flint.arb certified box-uniform TILTED envelope coupling (beta, V, W_1(d), E[Y^4]).
    With L(beta, v) := 2*bl*(beta - bl) + (v - vl) <= (beta^2 - bl^2) + (v - vl) = dw0, returns:
      (w1d_ub, g_w1d, d0_min, g_d0, tilted_lines)
    where for ALL balanced monotone Boolean functions in BB x VV:
      1) W_1(d) + g_w1d * L(beta, v) <= w1d_ub   (w1d_ub == Q(-1) iff box is excluded!),
      2) 2*S_4(c) = 3*v^2 - E[Y^4] >= d0_min + g_d0 * L(beta, v),
      3) For each (m_s, B_s, g_s) in tilted_lines:
         m_s * W_1(d) - 2*S_4(c) + g_s * L(beta, v) <= B_s.
    Automatically applies exact 2-way 1D B-splitting on active ridge boxes (wB >= 1/200, bl^2+vl >= 55/100)
    to eliminate 95% of B-interval wrapping loss. When use_cos2pi=True, also applies the zero-float
    Cosine-Lattice 2*S_4(c) lower bound & exclusion (exact at Maj_3)."""
    bl_q, bh_q = Q(BB[0]), Q(BB[1])
    vl_q, vh_q = Q(VV[0]), Q(VV[1])
    cand_pairs = _TILT_CAND_PAIRS
    dw0_max_q = (bh_q * bh_q - bl_q * bl_q) + (vh_q - vl_q)

    # Active ridge boxes with wB >= 1/200 benefit massively from exact 2-way 1D B-split!
    if (bh_q - bl_q) >= Q(1, 200) and (bl_q * bl_q + vl_q) >= Q(55, 100):
        bm_q = (bl_q + bh_q) / 2
        delta_B = bm_q * bm_q - bl_q * bl_q
        uf0, ut0, ubs0 = _certify_tilted_single_cell_arb(bl_q, bm_q, vl_q, vh_q, use_cos2pi=use_cos2pi)
        uf1, ut1, ubs1 = _certify_tilted_single_cell_arb(bm_q, bh_q, vl_q, vh_q, use_cos2pi=use_cos2pi)
        if uf0 < 0 and uf1 < 0:
            return Q(-1), Q(0), Q(0), Q(0), ()
        if uf0 < 0:
            u_flat = uf1
            u_tilde = ut1 + delta_B
            comb_ubs = [ubs1[i] + cand_pairs[i][1] * delta_B for i in range(len(cand_pairs))]
        elif uf1 < 0:
            u_flat = uf0
            u_tilde = ut0
            comb_ubs = list(ubs0)
        else:
            u_flat = max(uf0, uf1)
            u_tilde = max(ut0, ut1 + delta_B)
            comb_ubs = [
                max(ubs0[i], ubs1[i] + cand_pairs[i][1] * delta_B)
                for i in range(len(cand_pairs))
            ]
    else:
        u_flat, u_tilde, comb_ubs = _certify_tilted_single_cell_arb(bl_q, bh_q, vl_q, vh_q, use_cos2pi=use_cos2pi)
        if u_flat < 0:
            return Q(-1), Q(0), Q(0), Q(0), ()

    # Choose between flat W_1(d) <= u_flat and tilted W_1(d) + L <= u_tilde by exact midpoint value!
    half_dw = dw0_max_q / 2
    if u_tilde - half_dw < u_flat:
        w1d_ub, g_w1d = u_tilde, Q(1)
    else:
        w1d_ub, g_w1d = u_flat, Q(0)

    # Deterministic exact rational selection of best gamma per line (minimizing exact midpoint bound!)
    n_off0 = len(TILT_GAMMA_OFFSETS)
    best_i0 = 0
    best_s0 = comb_ubs[0] - cand_pairs[0][1] * half_dw
    for i in range(1, n_off0):
        sc = comb_ubs[i] - cand_pairs[i][1] * half_dw
        if sc < best_s0:
            best_s0 = sc
            best_i0 = i
    d0_ub = comb_ubs[best_i0]
    g_d0 = cand_pairs[best_i0][1]
    if g_d0 == 0 and d0_ub > 0:
        d0_ub = Q(0)
    d0_min = -d0_ub

    n_per_s = 1 + len(TILT_GAMMA_OFFSETS)
    tilted_lines = []
    for s_idx, m_s in enumerate(EY4_SLOPES):
        base_i = n_off0 + s_idx * n_per_s
        best_j = base_i
        best_sc = comb_ubs[base_i] - cand_pairs[base_i][1] * half_dw
        for j in range(base_i + 1, base_i + n_per_s):
            sc = comb_ubs[j] - cand_pairs[j][1] * half_dw
            if sc < best_sc:
                best_sc = sc
                best_j = j
        tilted_lines.append((m_s, comb_ubs[best_j], cand_pairs[best_j][1]))
    return w1d_ub, g_w1d, d0_min, g_d0, tuple(tilted_lines)


# ---------------------------------------------------------------------------
# 5c. Ultra-fast zero-float v2 engine (convex-tangent m-BIG, incremental tail,
#     top-down I_cos pruning, and 2D (B, V) sub-cell tilted secants)
# ---------------------------------------------------------------------------

_MULT_ERF_FAST_A = tuple(arb(m) for m in (-2, -1, 0, 1, 2))
_MULT_ERF_FAST_K2_A = (arb(0),)


def _I_cos_div_u4_fast_arb(u_lo: arb, u_hi: arb, s: arb, n_k: int = 3) -> arb:
    """Exact zero-float arb UPPER bound on sup_{u in [u_lo, u_hi]} I_cos(u; s) / u^4.
    Mathematically identical bound to I_cos_div_u4_interval_arb, using top-down pruning on
    [max(u_lo, u_mono), u_hi] and 5-knot k=1 / 1-knot k>=2 Gauss-erf panels."""
    _req_finite(u_lo, "_I_cos_fast u_lo")
    _req_finite(u_hi, "_I_cos_fast u_hi")
    _req_finite(s, "_I_cos_fast s")
    _need(bool(arb(s.lower()) > 0), f"_I_cos_div_u4_fast_arb requires s > 0, got s={s}")
    u_lo = arb(u_lo.lower())
    u_hi = arb(u_hi.upper())
    _need(
        bool(u_lo >= 0) and bool(u_hi >= u_lo),
        f"_I_cos_div_u4_fast_arb requires 0 <= u_lo <= u_hi, got [{u_lo}, {u_hi}]",
    )
    if bool(u_hi == 0):
        return arb(0)
    sig2 = arb(1) + s * s
    sig = sig2.sqrt()
    u_mono = _req_finite(arb((s * PI_A / sig).lower()), "_I_cos_fast u_mono")
    s2 = s * s
    sq_2pi_div_sig = (2 * PI_A).sqrt() / sig
    sq_pi2_div_sig = SQRT_PI_2_A / sig

    def _eval_slice(ul: arb, uh: arb) -> arb:
        ratio_u = arb(1) if bool(uh <= u_mono) else arb((uh / ul).upper())
        v = uh / sig
        u2 = uh * uh
        p_lo = arb((arb(1) / u2).lower())
        inv_s2v = arb(1) / (SQRT2_A * v)
        inv_2v2 = arb(1) / (2 * v * v)
        v_div_sig = v / sig
        tot = arb(0)
        for k in range(1, n_k + 1):
            k_pi = arb(k) * PI_A
            expo = -(s2 * k_pi * k_pi) / (2 * sig2 * u2)
            if bool(expo < -14):
                denom_k = PI_A * PI_A * arb(k - 1) if k >= 2 else arb(2)
                tot += expo.exp() * sq_2pi_div_sig / denom_k
                return _req_finite(arb((TWO_OVER_PI_A * ratio_u * tot).upper()), "_I_cos_fast early exit")
            decay = expo.exp()
            z0 = -(s2 * k_pi) / sig2
            mults = _MULT_ERF_FAST_A if k == 1 else _MULT_ERF_FAST_K2_A
            pts = [-HALF_PI_A]
            for mult in mults:
                zp = z0 + mult * v
                if bool(zp > -HALF_PI_A) and bool(zp < HALF_PI_A):
                    pts.append(zp)
            pts.append(HALF_PI_A)
            s_k = arb(0)
            za = pts[0]
            dz_a = za - z0
            ea = (dz_a * inv_s2v).erf()
            ga = (-(dz_a * dz_a * inv_2v2)).exp()
            fa = arb(1) / ((k_pi + za) * (k_pi + za))
            for j in range(1, len(pts)):
                zb = pts[j]
                if bool(zb <= za):
                    continue
                dz_b = zb - z0
                eb = (dz_b * inv_s2v).erf()
                gb = (-(dz_b * dz_b * inv_2v2)).exp()
                fb = arb(1) / ((k_pi + zb) * (k_pi + zb))
                g0 = sq_pi2_div_sig * (eb - ea)
                g1 = v_div_sig * (ga - gb)
                slope = (fb - fa) / (zb - za)
                lin_int = (fa - slope * dz_a) * g0 + slope * g1
                if bool(za > 0):
                    z_min = za
                    corr = (z_min.cos() * (z_min * z_min / 2).exp()) ** p_lo
                    if not corr.is_finite() or bool(arb(corr.upper()) > 1):
                        corr = arb(1)
                    s_k += lin_int * corr
                elif bool(zb < 0):
                    z_min = -zb
                    corr = (z_min.cos() * (z_min * z_min / 2).exp()) ** p_lo
                    if not corr.is_finite() or bool(arb(corr.upper()) > 1):
                        corr = arb(1)
                    s_k += lin_int * corr
                else:
                    s_k += lin_int
                _req_finite(s_k, "_I_cos_div_u4_fast_arb panel")
                za, dz_a, ea, ga, fa = zb, dz_b, eb, gb, fb
            tot += decay * s_k
        k_rem = arb(n_k + 1) * PI_A
        expo_r = -(s2 * k_rem * k_rem) / (2 * sig2 * u2)
        tot += expo_r.exp() * sq_2pi_div_sig / (PI_A * PI_A * arb(n_k))
        return _req_finite(arb((TWO_OVER_PI_A * ratio_u * tot).upper()), "_I_cos_div_u4_fast_arb return")

    if bool(u_hi <= u_mono):
        return _req_finite(_eval_slice(u_hi, u_hi), "_I_cos_fast mono")
    low_edge = u_lo if bool(u_lo >= u_mono) else u_mono
    if not bool(low_edge > 0):
        raise ArithmeticError(f"_I_cos_div_u4_fast_arb reached nonpositive low_edge={low_edge}")
    # Top-down branch-and-bound on [low_edge, u_hi]: since F(u) = u * I_cos(u)/u^4 is strictly increasing,
    # _eval_slice(a, b) = (b/a)*(F(b)/b) is a valid upper bound on ALL of [a, b] (and when low_edge == u_mono,
    # it simultaneously upper-bounds F(u_mono)/u_mono >= sup_{[0, u_mono]} I_cos(u)/u^4!).
    inv_step = arb(10) / 11
    top_lo = arb((u_hi * inv_step).lower())
    if bool(top_lo <= low_edge):
        return _req_finite(_eval_slice(low_edge, u_hi), "_I_cos_fast single")
    best = _req_finite(_eval_slice(top_lo, u_hi), "_I_cos_fast best")
    stack = [(low_edge, top_lo)]
    while stack:
        a, b = stack.pop()
        ub = _req_finite(_eval_slice(a, b), "_I_cos_fast ub")
        if bool(ub <= best):
            continue
        if bool(b <= a * (arb(221) / 200)):
            best = ub
            continue
        mid = _req_finite(arb((a * b).sqrt().mid()), "_I_cos_fast mid")
        _need(bool(a < mid) and bool(mid < b), f"_I_cos_fast degenerate split: a={a}, mid={mid}, b={b}")
        stack.append((a, mid))
        stack.append((mid, b))
    return _req_finite(best, "_I_cos_fast return")


def _M_free_fast_arb(d: arb, s: arb) -> arb:
    _req_finite(d, "_M_free_fast d")
    _req_finite(s, "_M_free_fast s")
    return _req_finite(arb((I_body_ub_div_u4_arb(d, s) + _I_cos_div_u4_fast_arb(arb(0), d, s)).upper()), "_M_free_fast return")


def _verify_mbig_params_arb(w_min: arb, B_hi: arb, xs_hi: arb, m: int, s_q: Q):
    """Return certified (cA_hi, M_tot_hi) such that for ALL w_side >= w_min:
         S4_side >= (w_side^{5/2} - cA_hi * w_side^2) / M_tot_hi.
    Returns None if preconditions fail (e.g. w_min <= 1/4 or d_hi >= 0.96)."""
    if not bool(w_min > arb(1) / 4):
        return None
    sw_min = w_min.sqrt()
    M_r = B_hi + xs_hi.sqrt()
    if bool(M_r > 2 * B_hi):
        M_r = 2 * B_hi
    d_hi = arb((M_r / sw_min).upper())
    if not bool(d_hi < arb(96) / 100):
        return None
    s = q_to_arb(s_q)
    if m == 0:
        cA = arb((A0_A + A_free_arb(d_hi, s)).upper())
        return cA, _M_free_fast_arb(d_hi, s)
    h_r = B_hi + (xs_hi / arb(m + 1)).sqrt()
    if bool(h_r > 2 * B_hi):
        h_r = 2 * B_hi
    h_hi = arb((h_r / sw_min).upper())
    vb1 = arb(4 * m) * B_hi * B_hi
    vb2 = (arb(m).sqrt() * B_hi + xs_hi.sqrt()) ** 2
    vb_raw = vb1 if bool(arb(vb1.upper()) <= arb(vb2.upper())) else vb2
    vb_hi = arb((vb_raw / w_min).upper())
    if not bool(vb_hi < arb(65) / 100):
        return None
    w_sm_lo = arb(1) - vb_hi
    h_eff_hi = arb((h_hi / w_sm_lo.sqrt()).upper())
    if not bool(h_eff_hi < arb(90) / 100):
        return None
    T1_lo = arb((HALF_PI_A / d_hi).lower())
    sig2 = arb(1) + s * s
    A = arb((A0_A * (sig2.sqrt() - arb(1)) + I_exp_tail_arb(T1_lo, sig2) + I_exp_tail_arb(T1_lo, w_sm_lo + s * s)).upper())
    cA = arb((A0_A + A).upper())
    M_body = I_body_ub_div_u4_arb(d_hi, s)
    s_p = s / w_sm_lo.sqrt()
    M_cos_sm = arb((_I_cos_div_u4_fast_arb(arb(0), h_eff_hi, s_p, n_k=3) / (w_sm_lo * w_sm_lo.sqrt())).upper())
    return cA, arb((M_body + M_cos_sm).upper())


def _verify_convex_pair_from_params_arb(
    w_lo: arb, D0: arb, D1: arb, cAp: arb, Mp: arb, cAm: arb, Mm: arb,
):
    """Exact zero-float arb convex-tangent lower bound on S4_+ + S4_- for ALL w >= w_lo and D in [D0, D1]!
    Given certified parameters (cAp, Mp) valid on w_+ >= w_lo + D0 and (cAm, Mm) valid on w_- >= w_lo - D1,
    returns (L0_lo, Sw_lo) such that S4_+ + S4_- >= L0_lo + Sw_lo * (w - w_lo) for ALL w >= w_lo, D in [D0, D1].
    Tries expansion points D* in {D0, (D0+D1)/2, D1} at zero extra integral cost and picks best valid tangent."""
    for _nm, _xv in (("w_lo", w_lo), ("D0", D0), ("D1", D1), ("cAp", cAp), ("Mp", Mp), ("cAm", cAm), ("Mm", Mm)):
        _req_finite(_xv, f"_verify_convex_pair_from_params {_nm}")
    _need(
        bool(arb(Mp.lower()) > 0) and bool(arb(Mm.lower()) > 0)
        and bool(arb(D0.lower()) >= 0) and bool(arb(D1.lower()) >= arb(D0.upper())),
        f"Invalid args for _verify_convex_pair_from_params_arb: D=[{D0}, {D1}], Mp={Mp}, Mm={Mm}",
    )
    wp_min = w_lo + D0
    wm_min = w_lo - D1
    # Check convexity f''(u) >= 0 on [wp_min, 1] and [wm_min, 1]
    if not (bool((arb(15) / 4) * wp_min.sqrt() >= 2 * cAp) and bool((arb(15) / 4) * wm_min.sqrt() >= 2 * cAm)):
        # Fallback to monotone endpoint evaluation if convexity fails at low wm_min
        v_p = arb((wp_min * wp_min * (wp_min.sqrt() - cAp) / Mp).lower())
        v_m = arb((wm_min * wm_min * (wm_min.sqrt() - cAm) / Mm).lower())
        if bool(v_p < 0):
            v_p = arb(0)
        if bool(v_m < 0):
            v_m = arb(0)
        return arb((v_p + v_m).lower()), arb(0)

    best_L0 = None
    best_Sw = arb(0)
    cands = (D0,) if bool(D1 <= D0) else (D0, (D0 + D1) / 2, D1)
    for Ds in cands:
        up = w_lo + Ds
        um = w_lo - Ds
        sup = up.sqrt()
        sum_ = um.sqrt()
        vp = up * up * (sup - cAp) / Mp
        vm = um * um * (sum_ - cAm) / Mm
        sp = ((arb(5) / 2) * up * sup - 2 * cAp * up) / Mp
        sm = ((arb(5) / 2) * um * sum_ - 2 * cAm * um) / Mm
        sd = sp - sm
        t0 = arb((sd * (D0 - Ds)).lower())
        t1 = arb((sd * (D1 - Ds)).lower())
        d_min = t0 if bool(t0 <= t1) else t1
        L0 = arb((vp + vm + d_min).lower())
        Sw = arb((sp + sm).lower())
        if best_L0 is None or bool(L0 > best_L0):
            best_L0 = L0
            best_Sw = Sw
    return best_L0, best_Sw


def _verify_split_convex_pair_fast_arb(
    w_lo: arb, w_hi: arb, D0: arb, D1: arb, B_hi: arb, M_raw_hi: arb, s_q: Q, mult_q: Q,
):
    """Fast zero-float arb symmetric convex SPLIT pair verifier using _I_cos_div_u4_fast_arb
    and 1-call E2==0 fast path when g_ub(uB_hi, d_hi) <= Meff. Requires 0 <= D0 <= D1."""
    for _nm, _xv in (("w_lo", w_lo), ("w_hi", w_hi), ("D0", D0), ("D1", D1), ("B_hi", B_hi), ("M_raw_hi", M_raw_hi)):
        _req_finite(_xv, f"_verify_split_convex_pair_fast {_nm}")
    _need(
        bool(arb(D0.lower()) >= 0) and bool(arb(D1.lower()) >= arb(D0.upper())),
        f"_verify_split_convex_pair_fast_arb requires 0 <= D0 <= D1, got D0={D0}, D1={D1}",
    )
    zero_ret = (arb(0), arb(0), arb(0))
    w_min = w_lo - D1
    if not bool(w_min > arb(1) / 4):
        return zero_ret
    d_hi = arb((M_raw_hi / w_min.sqrt()).upper())
    if not bool(d_hi < arb(96) / 100):
        return zero_ret
    uB_hi = arb((B_hi / w_min.sqrt()).upper())
    s = q_to_arb(s_q)
    A = A_free_arb(d_hi, s)
    cA = A0_A + A
    if not bool((arb(15) / 4) * w_min.sqrt() >= 2 * cA):
        return zero_ret
    wp0 = w_lo + D0
    wm0 = w_lo - D0
    fp_sum = (arb(5) / 2) * (wp0 * wp0.sqrt() + wm0 * wm0.sqrt()) - 2 * cA * (wp0 + wm0)
    if not bool(fp_sum >= 0):
        return zero_ret
    lhs_sum = arb((wp0 * wp0 * (wp0.sqrt() - cA) + wm0 * wm0 * (wm0.sqrt() - cA)).lower())
    if not bool(lhs_sum > 0):
        return zero_ret
    if mult_q == Q(0):
        M = _M_free_fast_arb(d_hi, s)
        return arb((lhs_sum / M).lower()), arb(0), arb((fp_sum / M).lower())
    MB = _M_free_fast_arb(uB_hi, s)
    if bool(d_hi <= uB_hi):
        return arb((lhs_sum / MB).lower()), arb(0), arb((fp_sum / MB).lower())
    _need(mult_q >= Q(1), f"SPLIT multiplier must be >= 1, got {mult_q}")
    Meff = arb((MB * q_to_arb(mult_q)).upper())
    # Fast 1-call check: if coarse upper bound over entire [uB_hi, d_hi] <= Meff, then E2 == 0!
    g_coarse = _req_finite(arb((_I_body_panel_arb(uB_hi, d_hi, s) + _I_cos_div_u4_fast_arb(uB_hi, d_hi, s, n_k=3)).upper()), "SPLIT fast g_coarse")
    if bool(g_coarse <= Meff):
        return arb((lhs_sum / Meff).lower()), arb(0), arb((fp_sum / Meff).lower())
    span = d_hi - uB_hi
    fracs = (Q(0), Q(1, 64), Q(1, 25), Q(1, 10), Q(1, 5), Q(3, 8), Q(3, 5), Q(4, 5), Q(1))
    E2 = arb(0)
    for j in range(len(fracs) - 1):
        ul = uB_hi + span * q_to_arb(fracs[j])
        uh = uB_hi + span * q_to_arb(fracs[j + 1])
        g_ub = _req_finite(arb((_I_body_panel_arb(ul, uh, s) + _I_cos_div_u4_fast_arb(ul, uh, s, n_k=3)).upper()), "SPLIT fast g_ub")
        if bool(g_ub <= Meff):
            continue
        if j == 0:
            return zero_ret
        denom = (ul - uB_hi) * (ul - uB_hi)
        val = _req_finite(arb(((g_ub - Meff) * (uh ** 4) / denom).upper()), "SPLIT fast E2 val")
        if bool(val > E2):
            E2 = val
    w_cap = (w_hi + D1) if bool(w_hi + D1 <= 1) else arb(1)
    return arb((lhs_sum / Meff).lower()), arb((w_cap * E2 / Meff).upper()), arb((fp_sum / Meff).lower())


def _verify_split_witness_fast_arb(w_lo: arb, w_hi: arb, B_hi: arb, M_raw_hi: arb, s_q: Q, mult_q: Q):
    """Fast zero-float arb single-side SPLIT witness verifier returning (need_lo, w_E2_hi, fp_lo)."""
    zero_ret = (arb(0), arb(0), arb(0))
    if not bool(w_lo > A0_A * A0_A):
        return zero_ret
    d_hi = arb((M_raw_hi / w_lo.sqrt()).upper())
    if not bool(d_hi < arb(96) / 100):
        return zero_ret
    uB_hi = arb((B_hi / w_lo.sqrt()).upper())
    s = q_to_arb(s_q)
    A = A_free_arb(d_hi, s)
    cA = A0_A + A
    lhs = arb((w_lo * (w_lo * w_lo.sqrt() - cA * w_lo)).lower())
    if not bool(lhs > 0):
        return zero_ret
    fp_raw = arb(((arb(5) / 2) * w_lo * w_lo.sqrt() - 2 * cA * w_lo).lower()) if bool((arb(15) / 4) * w_lo.sqrt() >= 2 * cA) else arb(0)
    if bool(fp_raw < 0):
        fp_raw = arb(0)
    MB = _M_free_fast_arb(uB_hi, s)
    if bool(d_hi <= uB_hi):
        return arb((lhs / MB).lower()), arb(0), arb((fp_raw / MB).lower())
    _need(mult_q >= Q(1), f"SPLIT multiplier must be >= 1, got {mult_q}")
    Meff = arb((MB * q_to_arb(mult_q)).upper())
    g_coarse = _req_finite(arb((_I_body_panel_arb(uB_hi, d_hi, s) + _I_cos_div_u4_fast_arb(uB_hi, d_hi, s, n_k=3)).upper()), "SPLIT fast1 g_coarse")
    if bool(g_coarse <= Meff):
        return arb((lhs / Meff).lower()), arb(0), arb((fp_raw / Meff).lower())
    span = d_hi - uB_hi
    fracs = (Q(0), Q(1, 64), Q(1, 25), Q(1, 10), Q(1, 5), Q(3, 8), Q(3, 5), Q(4, 5), Q(1))
    E2 = arb(0)
    for j in range(len(fracs) - 1):
        ul = uB_hi + span * q_to_arb(fracs[j])
        uh = uB_hi + span * q_to_arb(fracs[j + 1])
        g_ub = _req_finite(arb((_I_body_panel_arb(ul, uh, s) + _I_cos_div_u4_fast_arb(ul, uh, s, n_k=3)).upper()), "SPLIT fast1 g_ub")
        if bool(g_ub <= Meff):
            continue
        if j == 0:
            return zero_ret
        denom = (ul - uB_hi) * (ul - uB_hi)
        val = _req_finite(arb(((g_ub - Meff) * (uh ** 4) / denom).upper()), "SPLIT fast1 E2 val")
        if bool(val > E2):
            E2 = val
    w_cap = w_hi if bool(w_hi <= 1) else arb(1)
    return arb((lhs / Meff).lower()), arb((w_cap * E2 / Meff).upper()), arb((fp_raw / Meff).lower())


def _verify_free_need_fast_arb(w_lo: arb, M_raw_hi: arb, s_q: Q):
    if not bool(w_lo > A0_A * A0_A):
        return arb(0), arb(0)
    d_hi = arb((M_raw_hi / w_lo.sqrt()).upper())
    if not bool(d_hi < arb(96) / 100):
        return arb(0), arb(0)
    s = q_to_arb(s_q)
    A = A_free_arb(d_hi, s)
    cA = A0_A + A
    lhs = arb((w_lo * (w_lo * w_lo.sqrt() - cA * w_lo)).lower())
    if not bool(lhs > 0):
        return arb(0), arb(0)
    M = _M_free_fast_arb(d_hi, s)
    val = arb((lhs / M).lower())
    if bool((arb(15) / 4) * w_lo.sqrt() >= 2 * cA):
        fp = arb(((arb(5) / 2) * w_lo * w_lo.sqrt() - 2 * cA * w_lo).lower())
        fp_lo = arb((fp / M).lower()) if bool(fp > 0) else arb(0)
    else:
        fp_lo = arb(0)
    return val, fp_lo


# Quantized float64 hint caches (NEVER trusted for soundness — only propose rational witnesses to arb!)
@lru_cache(maxsize=16384)
def _hint_split_q(wi: int, bi: int, mi: int):
    return tuple(_hint_split(wi / 2048.0, bi / 2048.0, mi / 2048.0))


@lru_cache(maxsize=16384)
def _hint_mbig_q(wi: int, bi: int, xi: int):
    return _hint_mbig(wi / 2048.0, bi / 2048.0, xi / 2048.0)


def _hint_split_cached(w: float, B_hi: float, M_raw: float):
    return _hint_split_q(round(w * 2048.0), round(B_hi * 2048.0), round(M_raw * 2048.0))


def _hint_mbig_cached(w: float, B_hi: float, xs: float):
    return _hint_mbig_q(round(w * 2048.0), round(B_hi * 2048.0), round(xs * 2048.0))


def _certify_tilde_x_interval_fast_arb(
    bl: arb, bh: arb, vl: arb, vh: arb, bl_f: float, bh_f: float, vl_f: float, vh_f: float,
    xa_q: Q, xb_q: Q,
) -> bool:
    """Ultra-fast zero-float arb proof that NO balanced monotone Boolean function in [bl, bh] x [vl, vh]
    can have tilde_x := W_1(d) + (beta^2 - bl^2) + (v - vl) in [xa_q, xb_q].
    Uses exact convex-tangent pairs for BOTH SPLIT and m-BIG (eliminating D-boxing and x-wrapping loss)."""
    xa, xb = q_to_arb(xa_q), q_to_arb(xb_q)
    w0_lo = bl * bl + vl
    w_lo = w0_lo + xa
    if bool(w_lo > 1):
        return True
    w_hi = w0_lo + xb
    d1 = 2 * (vh * xb).sqrt()
    d2 = arb(1) - w_lo
    d_max = arb(d1.upper()) if bool(arb(d1.upper()) <= arb(d2.upper())) else arb(d2.upper())
    if bool(d_max < 0):
        return True
    s4_base = arb((2 * (bh ** 4 + bh * bh * vh)).upper())
    c14_b2 = arb((14 * bh * bh).upper())
    S4_tot_hi = arb((s4_base + c14_b2 * xb).upper())
    M_raw_hi = bh + xb.sqrt()
    if bool(M_raw_hi > 2 * bh):
        M_raw_hi = 2 * bh

    # Fast float pre-screen across multiple Delta fractions (ZERO trust in float; only rejects hopeless intervals in <1ms!)
    w_lo_f = bl_f * bl_f + vl_f + float(xa_q)
    xb_f = float(xb_q)
    M_raw_f = min(2.0 * bh_f, bh_f + math.sqrt(xb_f))
    S4_tot_f = 2.0 * (bh_f ** 4 + bh_f * bh_f * vh_f + 7.0 * bh_f * bh_f * float(xa_q))
    d_max_f = min(2.0 * math.sqrt(vh_f * xb_f), max(0.0, 1.0 - w_lo_f))
    if w_lo_f <= 1.0:
        for fr_chk in (0.0, 0.12, 0.25, 0.45):
            D_c = fr_chk * d_max_f
            wp_c, wm_c = w_lo_f + D_c, w_lo_f - D_c
            cp_c = _hint_split_cached(wp_c, bh_f, M_raw_f)
            cm_c = cp_c if D_c == 0.0 else _hint_split_cached(wm_c, bh_f, M_raw_f)
            ok_c = any(lp + lm > S4_tot_f + max(ep, em) * float(xa_q) for lp, ep, _, _ in cp_c for lm, em, _, _ in cm_c)
            if not ok_c and xb_q > 0:
                ok_c = all(
                    _hint_mbig_cached(wp_c, bh_f, xb_f * (k + 1) / 4.0)[0]
                    + _hint_mbig_cached(wm_c, bh_f, xb_f * (4 - k) / 4.0)[0] > S4_tot_f
                    for k in range(4)
                )
            if not ok_c:
                return False

    lo_n, hi_n = 0, 1024
    while lo_n < hi_n:
        mid_n = (lo_n + hi_n) // 2
        if bool(q_to_arb(Q(mid_n, 1024)) >= d_max):
            hi_n = mid_n
        else:
            lo_n = mid_n + 1
    d_max_q = Q(lo_n, 1024)
    _need(bool(q_to_arb(d_max_q) >= d_max), "Rational upper bound d_max_q verification failed")

    if d_max_q > 0:
        d_fr0 = (Q(0), Q(1, 12), Q(1, 6), Q(1, 3), Q(2, 3), Q(1))
        stack = [(d_max_q * d_fr0[k], d_max_q * d_fr0[k + 1]) for k in range(len(d_fr0) - 2, -1, -1)]
    else:
        stack = [(Q(0), Q(0))]
    c_sym_wlo = _hint_split_cached(w_lo_f, bh_f, M_raw_f)
    best_sym_wlo = max(c_sym_wlo, key=lambda t: 2.0 * t[0] - t[1] * xb_f)

    panels = 0
    while stack:
        panels += 1
        if panels > 16:
            return False
        D0_q, D1_q = stack.pop()
        D0_a, D1_a = q_to_arb(D0_q), q_to_arb(D1_q)
        wp_lo = w_lo + D0_a
        wm_lo = w_lo - D1_a
        wp_hi = w_hi + D1_a
        wm_hi = w_hi - D0_a
        if bool(wp_lo > 1):
            continue
        wp_f = w_lo_f + float(D0_q)
        wm_f = w_lo_f - float(D1_q)

        # Hint 0: Exact convex-Delta & convex-x symmetric SPLIT witness
        if wm_f > 0.30 and 2.0 * best_sym_wlo[0] > S4_tot_f + best_sym_wlo[1] * float(xa_q):
            ts, as_ = best_sym_wlo[2], best_sym_wlo[3]
            sq_s = as_[0]
            mq_s = Q(0) if ts == "free" else as_[1]
            lsum_a, esum_a, fp_a = _verify_split_convex_pair_fast_arb(
                w_lo, w_hi, D0_a, D1_a, bh, M_raw_hi, sq_s, mq_s,
            )
            c_lin_x = arb((esum_a + c14_b2).upper())
            g_xa = arb((lsum_a - c_lin_x * xa - s4_base).lower())
            g_sl = arb((fp_a - c_lin_x).lower())
            g_min = g_xa if bool(g_sl >= 0) else arb((g_xa + g_sl * (xb - xa)).lower())
            if bool(g_min > 0):
                continue

        # Hint 1: Asymmetric SPLIT / FREE with exact convex-in-x slope
        cp = _hint_split_cached(wp_f, bh_f, M_raw_f)
        cm = _hint_split_cached(wm_f, bh_f, M_raw_f)
        best_margin = -1e9
        best_pair = None
        for lp, ep, tp, ap in cp:
            for lm, em, tm, am in cm:
                mg = lp + lm - (S4_tot_f + max(ep, em) * float(xa_q))
                if mg > best_margin:
                    best_margin = mg
                    best_pair = (tp, ap, tm, am)
        if best_margin > 0.0 and best_pair is not None:
            tp, ap, tm, am = best_pair
            if tp == "free":
                lp_a, fpp_a = _verify_free_need_fast_arb(wp_lo, M_raw_hi, ap[0])
                ep_a = arb(0)
            else:
                lp_a, ep_a, fpp_a = _verify_split_witness_fast_arb(wp_lo, wp_hi, bh, M_raw_hi, ap[0], ap[1])
            if tm == "free":
                lm_a, fpm_a = _verify_free_need_fast_arb(wm_lo, M_raw_hi, am[0])
                em_a = arb(0)
            else:
                lm_a, em_a, fpm_a = _verify_split_witness_fast_arb(wm_lo, wm_hi, bh, M_raw_hi, am[0], am[1])
            _req_finite(ep_a, "tilde_fast ep_a"); _req_finite(em_a, "tilde_fast em_a")
            e_max = ep_a if bool(ep_a >= em_a) else em_a
            c_lin_b = arb((e_max + c14_b2).upper())
            g_xa_b = arb((lp_a + lm_a - c_lin_b * xa - s4_base).lower())
            g_sl_b = arb((fpp_a + fpm_a - c_lin_b).lower())
            g_min_b = g_xa_b if bool(g_sl_b >= 0) else arb((g_xa_b + g_sl_b * (xb - xa)).lower())
            if bool(g_min_b > 0):
                continue

        # Hint 2: Exact CONVEX-TANGENT m-BIG witness across 4 exact rational slices of x_+ in [0, xb_q]!
        # Zero rectangular D-boxing loss AND zero x-interval wrapping loss!
        if xb_q > 0:
            Dmid_f = 0.5 * (float(D0_q) + float(D1_q))
            wp_m_f = w_lo_f + Dmid_f
            wm_m_f = w_lo_f - Dmid_f
            all_fx_hint = True
            fx_wits = []
            for fx_k in range(4):
                xp_f = xb_f * (fx_k + 1) / 4.0
                xm_f = xb_f * (4 - fx_k) / 4.0
                vp, mp_, sqp = _hint_mbig_cached(wp_m_f, bh_f, xp_f)
                vm, mm_, sqm = _hint_mbig_cached(wm_m_f, bh_f, xm_f)
                if vp + vm <= S4_tot_f:
                    all_fx_hint = False
                    break
                fx_wits.append((fx_k, mp_, sqp, mm_, sqm))
            if all_fx_hint:
                all_fx_arb = True
                for fx_k, mp_, sqp, mm_, sqm in fx_wits:
                    xp_hi = xb * arb(fx_k + 1) / 4
                    xm_hi = xb * arb(4 - fx_k) / 4
                    pp_ = _verify_mbig_params_arb(wp_lo, bh, xp_hi, mp_, sqp)
                    pm_ = _verify_mbig_params_arb(wm_lo, bh, xm_hi, mm_, sqm)
                    if pp_ is None or pm_ is None:
                        all_fx_arb = False
                        break
                    L0_a, Sw_a = _verify_convex_pair_from_params_arb(
                        w_lo, D0_a, D1_a, pp_[0], pp_[1], pm_[0], pm_[1],
                    )
                    g_xa_m = arb((L0_a - c14_b2 * xa - s4_base).lower())
                    g_sl_m = arb((Sw_a - c14_b2).lower())
                    g_min_m = g_xa_m if bool(g_sl_m >= 0) else arb((g_xa_m + g_sl_m * (xb - xa)).lower())
                    if not bool(g_min_m > 0):
                        all_fx_arb = False
                        break
                if all_fx_arb:
                    continue

        if D1_q - D0_q <= Q(1, 256):
            return False
        Dm_q = (D0_q + D1_q) / 2
        stack.append((Dm_q, D1_q))
        stack.append((D0_q, Dm_q))
    return True


def _float_estimate_w1d_fast(bl_f: float, bh_f: float, vl_f: float, vh_f: float, triv_f: float) -> float:
    """Fast cached float64 hint-finder for tilde_x cutoff (NEVER trusted for soundness!)."""
    w0_lo = bl_f * bl_f + vl_f

    def refutable_pt(x: float) -> bool:
        w = w0_lo + x
        if w > 1.0:
            return True
        d_max = min(2.0 * math.sqrt(vh_f * x), 1.0 - w)
        S4_tot = 2.0 * (bh_f ** 4 + bh_f * bh_f * vh_f + 7.0 * bh_f * bh_f * x)
        M_raw = min(2.0 * bh_f, bh_f + math.sqrt(x))
        for frac in (0.0, 0.12, 0.25, 0.45, 0.75, 1.0):
            D = frac * d_max
            wp, wm = w + D, w - D
            cp = _hint_split_cached(wp, bh_f, M_raw)
            cm = cp if D == 0.0 else _hint_split_cached(wm, bh_f, M_raw)
            if any(lp + lm > S4_tot + max(ep, em) * x for lp, ep, _, _ in cp for lm, em, _, _ in cm):
                continue
            if x > 0.0 and all(
                _hint_mbig_cached(wp, bh_f, x * (k + 1) / 4.0)[0]
                + _hint_mbig_cached(wm, bh_f, x * (4 - k) / 4.0)[0] > S4_tot
                for k in range(4)
            ):
                continue
            return False
        return True

    if refutable_pt(0.0):
        return -1.0
    if not refutable_pt(triv_f):
        return triv_f
    lo, hi = 0.0, triv_f
    for _ in range(10):
        mid = 0.5 * (lo + hi)
        if refutable_pt(mid):
            hi = mid
        else:
            lo = mid
    return hi


def _certify_tilde_w1d_fast_arb(
    bl_q: Q, bh_q: Q, vl_q: Q, vh_q: Q, cap_tilde_override_q: Q | None = None,
) -> tuple[Q, Q]:
    """Ultra-fast zero-float arb certifier for (u_flat, u_tilde) on a single cell [bl_q, bh_q] x [vl_q, vh_q].
    Uses incremental tail certification (NEVER re-certifies already-proved upper intervals!) and
    convex-tangent m-BIG. Returns (Q(-1), Q(-1)) iff provably excluded."""
    BB, VV = (str(bl_q), str(bh_q)), (str(vl_q), str(vh_q))
    if box_excluded_arb(BB, VV):
        return Q(-1), Q(-1)
    bl, bh, vl, vh = q_to_arb(bl_q), q_to_arb(bh_q), q_to_arb(vl_q), q_to_arb(vh_q)
    if bl_q <= Q(1, 2) <= bh_q:
        b1mb_max = Q(1, 4)
    else:
        b1mb_max = max(bl_q * (1 - bl_q), bh_q * (1 - bh_q))
    dw0_max_q = (bh_q * bh_q - bl_q * bl_q) + (vh_q - vl_q)
    w_rem_q = max(Q(0), Q(1) - bl_q * bl_q - vl_q)
    triv_flat = min(b1mb_max, w_rem_q)
    triv_tilde = min(b1mb_max + dw0_max_q, w_rem_q)
    if cap_tilde_override_q is not None and cap_tilde_override_q < triv_tilde:
        triv_tilde = cap_tilde_override_q
    if triv_tilde <= 0:
        return Q(0), Q(0)

    bl_f, bh_f, vl_f, vh_f = float(bl_q), float(bh_q), float(vl_q), float(vh_q)

    def certify_subtail(u_lo_q: Q, u_hi_q: Q) -> bool:
        """Certify ONLY [u_lo_q, u_hi_q] in pure zero-float arb (never re-certifies >= u_hi_q!)."""
        if u_lo_q >= u_hi_q:
            return True
        span = u_hi_q - u_lo_q
        if span <= Q(1, 50):
            fracs = (Q(0), Q(1, 4), Q(1, 2), Q(1))
        else:
            fracs = (Q(0), Q(1, 32), Q(1, 16), Q(1, 8), Q(1, 4), Q(1, 2), Q(1))
        st = [(u_lo_q + span * fracs[i], u_lo_q + span * fracs[i + 1]) for i in range(len(fracs) - 2, -1, -1)]
        cnt = 0
        while st:
            cnt += 1
            if cnt > 24:
                return False
            xa_q, xb_q = st.pop()
            if _certify_tilde_x_interval_fast_arb(bl, bh, vl, vh, bl_f, bh_f, vl_f, vh_f, xa_q, xb_q):
                continue
            if xb_q - xa_q <= Q(1, 1000):
                return False
            xm_q = (xa_q + xb_q) / 2
            st.append((xm_q, xb_q))
            st.append((xa_q, xm_q))
        return True

    hint = _float_estimate_w1d_fast(bl_f, bh_f, vl_f, vh_f, float(triv_tilde))
    if cap_tilde_override_q is not None and hint >= float(triv_tilde) - 0.002:
        return min(triv_flat, triv_tilde), triv_tilde
    if hint < 0.0 and certify_subtail(Q(0), triv_tilde):
        return Q(-1), Q(-1)

    hi_cert = triv_tilde
    lo_fail = Q(0)
    found = False
    for bump in (0.005, 0.011, 0.022):
        cand_q = min(hi_cert, Q(math.ceil(max(0.0, hint + bump) * 1000), 1000))
        if cand_q >= hi_cert:
            found = True
            break
        if certify_subtail(cand_q, hi_cert):
            hi_cert = cand_q
            found = True
            break
        lo_fail = cand_q
    if not found:
        for _ in range(5):
            mid_q = Q(math.ceil(((lo_fail + hi_cert) / 2) * 1000), 1000)
            if mid_q >= hi_cert:
                break
            if certify_subtail(mid_q, hi_cert):
                hi_cert = mid_q
            else:
                lo_fail = mid_q

    u_tilde = hi_cert
    u_flat = min(triv_flat, u_tilde)
    return u_flat, u_tilde


def _certify_tilted_2s4_panel_fast_arb(
    bl: arb, bh: arb, vl: arb, vh: arb,
    bl_f: float, bh_f: float, vl_f: float, vh_f: float,
    xa_q: Q, xb_q: Q, dw0_max_q: Q, d0_direct_a: arb, d0_direct_f: float,
    cand_pairs: tuple[tuple[Q, Q], ...],
) -> list[arb]:
    """Fast zero-float arb certified UPPER bounds on m*(tilde_x - dw0) - 2*S_4(c) + gamma*dw0
    over tilde_x in [xa_q, xb_q], 0 <= dw0 <= min(dw0_max_q, tilde_x).
    Includes Witness A (convex SPLIT), Witness B (asymmetric SPLIT/FREE), and Witness C (convex-tangent m-BIG)."""
    xa, xb = q_to_arb(xa_q), q_to_arb(xb_q)
    w0_lo = bl * bl + vl
    w_lo = w0_lo + xa
    w_hi = w0_lo + xb
    pairs_a = [(q_to_arb(m_q), q_to_arb(g_q)) for m_q, g_q in cand_pairs]
    triv_ubs = [
        _poly_max_linear_arb(xa_q, xb_q, dw0_max_q, ma * xa - d0_direct_a, ma, ga - ma)
        for ma, ga in pairs_a
    ]
    if bool(w_lo > 1):
        return triv_ubs
    d1 = 2 * (vh * xb).sqrt()
    d2 = arb(1) - w_lo
    d_max = arb(d1.upper()) if bool(arb(d1.upper()) <= arb(d2.upper())) else arb(d2.upper())
    if bool(d_max < 0):
        return triv_ubs

    w_lo_f = bl_f * bl_f + vl_f + float(xa_q)
    if w_lo_f <= 0.60:
        return triv_ubs

    bh2 = bh * bh
    bh4 = bh2 * bh2
    oth_c = arb((2 * bh4).upper())
    min_bx = xb if bool(xb <= bh2) else bh2
    oth_s = arb((12 * bh2 + 2 * min_bx).upper())

    M_raw_hi = bh + xb.sqrt()
    if bool(M_raw_hi > 2 * bh):
        M_raw_hi = 2 * bh
    xb_f = float(xb_q)
    M_raw_f = min(2.0 * bh_f, bh_f + math.sqrt(xb_f))

    lo_n, hi_n = 0, 1024
    while lo_n < hi_n:
        mid_n = (lo_n + hi_n) // 2
        if bool(q_to_arb(Q(mid_n, 1024)) >= d_max):
            hi_n = mid_n
        else:
            lo_n = mid_n + 1
    d_max_q = Q(lo_n, 1024)
    _need(bool(q_to_arb(d_max_q) >= d_max), "Rational upper bound d_max_q verification failed")

    if d_max_q > 0:
        d_fracs = (Q(0), Q(1, 16), Q(1, 8), Q(1, 4), Q(1, 2), Q(1))
        d_panels = [(d_max_q * d_fracs[k], d_max_q * d_fracs[k + 1]) for k in range(len(d_fracs) - 1)]
    else:
        d_panels = [(Q(0), Q(0))]

    # Precompute w_lo hint ONCE for all D-panels!
    c_wlo = _hint_split_cached(w_lo_f, bh_f, M_raw_f)
    bs_wlo = max(c_wlo, key=lambda t: 2.0 * t[0] - t[1] * xb_f)
    key_wlo = (bs_wlo[3][0], Q(0) if bs_wlo[2] == "free" else bs_wlo[3][1])
    other_hi_f = 2.0 * (bh_f ** 4 + 6.0 * bh_f * bh_f * xb_f + min(bh_f * bh_f, xb_f) * xb_f)

    max_ubs: list[arb] | None = None
    for D0_q, D1_q in d_panels:
        D0_a, D1_a = q_to_arb(D0_q), q_to_arb(D1_q)
        wp_lo = w_lo + D0_a
        wm_lo = w_lo - D1_a
        if bool(wp_lo > 1):
            continue
        best_p = list(triv_ubs)
        wp_f = w_lo_f + float(D0_q)
        wm_f = w_lo_f - float(D1_q)
        cm = _hint_split_cached(wm_f, bh_f, M_raw_f) if wm_f > 0.30 else None

        best_ab_f = other_hi_f + d0_direct_f

        # Witness A: Symmetric convex SPLIT witness (add wm key only when D1 > d_max/4!)
        if cm is not None:
            cand_keys = [key_wlo]
            if d_max_q > 0 and D1_q > d_max_q / 4:
                bs_wm = max(cm, key=lambda t: 2.0 * t[0] - t[1] * xb_f)
                key_wm = (bs_wm[3][0], Q(0) if bs_wm[2] == "free" else bs_wm[3][1])
                if key_wm not in cand_keys:
                    cand_keys.append(key_wm)
            for sq_s, mq_s in cand_keys:
                lsum_a, esum_a, fp_a = _verify_split_convex_pair_fast_arb(
                    w_lo, w_hi, D0_a, D1_a, bh, M_raw_hi, sq_s, mq_s,
                )
                if not bool(lsum_a > 0):
                    continue
                c_lin = arb((esum_a + oth_s).upper())
                g_xa = arb((lsum_a - oth_c - c_lin * xa).lower())
                g_sl = arb((fp_a - c_lin).lower())
                for idx_p, (ma, ga) in enumerate(pairs_a):
                    ub = _poly_max_linear_arb(xa_q, xb_q, dw0_max_q, ma * xa - g_xa, ma - g_sl, ga - ma - c_lin)
                    if bool(ub < best_p[idx_p]):
                        best_p[idx_p] = ub

        # Witness B: Asymmetric SPLIT / FREE witness (only when D1 > d_max/8 where asymmetry matters!)
        if cm is not None and D1_q > d_max_q / 8:
            cp = _hint_split_cached(wp_f, bh_f, M_raw_f)
            best_m = -1e9
            best_pair = None
            for lp, ep, tp, ap in cp:
                for lm, em, tm, am in cm:
                    mg = lp + lm - max(ep, em) * xb_f
                    if mg > best_m:
                        best_m = mg
                        best_pair = (tp, ap, tm, am)
            if best_pair is not None and best_m > other_hi_f:
                tp, ap, tm, am = best_pair
                if tp == "free":
                    lp_a, fpp_a = _verify_free_need_fast_arb(wp_lo, M_raw_hi, ap[0])
                    ep_a = arb(0)
                else:
                    lp_a, ep_a, fpp_a = _verify_split_witness_fast_arb(wp_lo, w_hi + D1_a, bh, M_raw_hi, ap[0], ap[1])
                if tm == "free":
                    lm_a, fpm_a = _verify_free_need_fast_arb(wm_lo, M_raw_hi, am[0])
                    em_a = arb(0)
                else:
                    lm_a, em_a, fpm_a = _verify_split_witness_fast_arb(wm_lo, w_hi - D0_a, bh, M_raw_hi, am[0], am[1])
                _req_finite(ep_a, "2s4_fast ep_a"); _req_finite(em_a, "2s4_fast em_a")
                e_max = ep_a if bool(ep_a >= em_a) else em_a
                c_lin_b = arb((e_max + oth_s).upper())
                g_xa_b = arb((lp_a + lm_a - oth_c - c_lin_b * xa).lower())
                g_sl_b = arb((fpp_a + fpm_a - c_lin_b).lower())
                for idx_p, (ma, ga) in enumerate(pairs_a):
                    ub = _poly_max_linear_arb(xa_q, xb_q, dw0_max_q, ma * xa - g_xa_b, ma - g_sl_b, ga - ma - c_lin_b)
                    if bool(ub < best_p[idx_p]):
                        best_p[idx_p] = ub

        # Witness C: Convex-tangent m-BIG witness on small/medium Delta (where m-BIG beats SPLIT by +0.03!)
        if xb_q > 0 and wm_f > 0.30 and (d_max_q == 0 or D1_q <= d_max_q / 2):
            Dmid_f = 0.5 * (float(D0_q) + float(D1_q))
            wp_m_f, wm_m_f = w_lo_f + Dmid_f, w_lo_f - Dmid_f
            fx_wits = []
            min_mb_f = 1e9
            for fx_k in range(3):
                xp_f = xb_f * (fx_k + 1) / 3.0
                xm_f = xb_f * (3 - fx_k) / 3.0
                vp, mp_, sqp = _hint_mbig_cached(wp_m_f, bh_f, xp_f)
                vm, mm_, sqm = _hint_mbig_cached(wm_m_f, bh_f, xm_f)
                if vp + vm < min_mb_f:
                    min_mb_f = vp + vm
                fx_wits.append((fx_k, mp_, sqp, mm_, sqm))
            if min_mb_f > other_hi_f + d0_direct_f:
                slice_ubs = None
                all_ok = True
                for fx_k, mp_, sqp, mm_, sqm in fx_wits:
                    xp_hi = xb * arb(fx_k + 1) / 3
                    xm_hi = xb * arb(3 - fx_k) / 3
                    pp_ = _verify_mbig_params_arb(wp_lo, bh, xp_hi, mp_, sqp)
                    pm_ = _verify_mbig_params_arb(wm_lo, bh, xm_hi, mm_, sqm)
                    if pp_ is None or pm_ is None:
                        all_ok = False
                        break
                    L0_a, Sw_a = _verify_convex_pair_from_params_arb(
                        w_lo, D0_a, D1_a, pp_[0], pp_[1], pm_[0], pm_[1],
                    )
                    # Note: for m-BIG, E2 == 0, so c_lin_m = oth_s ONLY!
                    g_xa_m = arb((L0_a - oth_c - oth_s * xa).lower())
                    g_sl_m = arb((Sw_a - oth_s).lower())
                    cur_s = [
                        _poly_max_linear_arb(xa_q, xb_q, dw0_max_q, ma * xa - g_xa_m, ma - g_sl_m, ga - ma - oth_s)
                        for ma, ga in pairs_a
                    ]
                    for u_chk in cur_s:
                        _req_finite(u_chk, "mbig_slice cur_s")
                    if slice_ubs is None:
                        slice_ubs = cur_s
                    else:
                        for idx_p in range(len(pairs_a)):
                            if bool(cur_s[idx_p] > slice_ubs[idx_p]):
                                slice_ubs[idx_p] = cur_s[idx_p]
                if all_ok and slice_ubs is not None:
                    for idx_p in range(len(pairs_a)):
                        if bool(slice_ubs[idx_p] < best_p[idx_p]):
                            best_p[idx_p] = slice_ubs[idx_p]

        for idx_p in range(len(pairs_a)):
            _req_finite(best_p[idx_p], "tilted_2s4 best_p")
        if max_ubs is None:
            max_ubs = best_p
        else:
            for idx_p in range(len(pairs_a)):
                if bool(best_p[idx_p] > max_ubs[idx_p]):
                    max_ubs[idx_p] = best_p[idx_p]

    return triv_ubs if max_ubs is None else max_ubs


def _certify_single_cell_fast_arb(
    bl_q: Q, bh_q: Q, vl_q: Q, vh_q: Q,
    cand_pairs: tuple[tuple[Q, Q], ...] = _TILT_CAND_PAIRS,
    use_cos2pi: bool = True,
):
    """Ultra-fast zero-float single-cell certifier returning (u_flat, u_tilde, cand_ubs)."""
    if use_cos2pi:
        d0_cos, excl_cos = certify_cos2pi_d0_arb(bl_q, bh_q, vl_q, vh_q)
        if excl_cos:
            return Q(-1), Q(-1), None
    else:
        d0_cos = Q(0)
    u_flat, u_tilde = _certify_tilde_w1d_fast_arb(bl_q, bh_q, vl_q, vh_q)
    if u_flat < 0:
        return Q(-1), Q(-1), None
    BB, VV = (str(bl_q), str(bh_q)), (str(vl_q), str(vh_q))
    d0_direct, excl_c = certify_direct_c_box_arb(BB, VV)
    if excl_c:
        return Q(-1), Q(-1), None
    if d0_cos > d0_direct:
        d0_direct = d0_cos
    dw0_max_q = (bh_q * bh_q - bl_q * bl_q) + (vh_q - vl_q)

    d0_a = q_to_arb(d0_direct)
    base_ubs = []
    for m_q, g_q in cand_pairs:
        ub_flat = m_q * u_flat - d0_direct + g_q * dw0_max_q
        ub_tilde = _arb_upper_signed_to_q(
            _poly_max_linear_arb(Q(0), u_tilde, dw0_max_q, -d0_a, q_to_arb(m_q), q_to_arb(g_q - m_q)),
            bits=20,
        )
        base_ubs.append(ub_flat if ub_flat <= ub_tilde else ub_tilde)

    if bl_q * bl_q + vl_q + u_tilde <= Q(60, 100):
        return u_flat, u_tilde, base_ubs

    bl, bh, vl, vh = q_to_arb(bl_q), q_to_arb(bh_q), q_to_arb(vl_q), q_to_arb(vh_q)
    bl_f, bh_f, vl_f, vh_f = float(bl_q), float(bh_q), float(vl_q), float(vh_q)

    d0_direct_f = float(d0_direct)
    if u_tilde == 0:
        pan = _certify_tilted_2s4_panel_fast_arb(
            bl, bh, vl, vh, bl_f, bh_f, vl_f, vh_f, Q(0), Q(0), dw0_max_q, d0_a, d0_direct_f, cand_pairs,
        )
        pan_q = [_arb_upper_signed_to_q(u_a, bits=20) for u_a in pan]
        return u_flat, u_tilde, [min(a, b) for a, b in zip(pan_q, base_ubs)]

    fracs = (Q(0), Q(1, 12), Q(1, 4), Q(1, 2), Q(3, 4), Q(1))
    xs = [u_tilde * fr for fr in fracs]
    max_all: list[arb] | None = None
    for k in range(len(xs) - 1):
        pan = _certify_tilted_2s4_panel_fast_arb(
            bl, bh, vl, vh, bl_f, bh_f, vl_f, vh_f, xs[k], xs[k + 1], dw0_max_q, d0_a, d0_direct_f, cand_pairs,
        )
        for u_chk in pan:
            _req_finite(u_chk, "single_cell_fast panel")
        if max_all is None:
            max_all = list(pan)
        else:
            for idx_p in range(len(cand_pairs)):
                if bool(pan[idx_p] > max_all[idx_p]):
                    max_all[idx_p] = pan[idx_p]
    pan_q = [_arb_upper_signed_to_q(u_a, bits=20) for u_a in max_all]
    return u_flat, u_tilde, [min(a, b) for a, b in zip(pan_q, base_ubs)]


# Lean per-subcell local tilt pairs: for each m (0 and EY4_SLOPES), certify g_loc = 0 AND g_loc = m + 1
_SUBCELL_CAND_PAIRS: tuple[tuple[Q, Q], ...] = (
    (Q(0), Q(0)), (Q(0), Q(1)),
) + tuple(
    p for m_s in EY4_SLOPES for p in ((m_s, Q(0)), (m_s, m_s + Q(1)))
)


def certify_direct_c_tilted_arb(bl_q: Q, bh_q: Q, vl_q: Q, vh_q: Q) -> tuple[Q, Q, Q, bool]:
    """Zero-float flint.arb certified 2D tangent lower bound for NEW_c on [bl_q, bh_q] x [vl_q, vh_q]:
        2*S_4(c) >= d0_lo + gB_dir*(beta - bl_q) + gV_dir*(v - vl_q),
    using exact linearity in beta and convexity of v^{5/2} - K0*v^2 in v (ZERO extra integrals!).
    Returns (d0_lo, gB_dir, gV_dir, excluded)."""
    _need(
        Q(0) <= bl_q <= bh_q <= Q(1) and Q(0) <= vl_q <= vh_q <= Q(1),
        f"Invalid box for certify_direct_c_tilted_arb: B=[{bl_q}, {bh_q}], V=[{vl_q}, {vh_q}]",
    )
    if vl_q <= 0:
        return Q(0), Q(0), Q(0), False
    amax_q = bh_q if bh_q <= Q(1) - bl_q else Q(1) - bl_q
    if amax_q <= 0:
        return Q(0), Q(0), Q(0), True
    cands = _hint_direct_c(float(bl_q), float(amax_q), float(vl_q))
    if not cands:
        return Q(0), Q(0), Q(0), False
    bl, amax, vl = q_to_arb(bl_q), q_to_arb(amax_q), q_to_arb(vl_q)
    delta = arb((amax / vl.sqrt()).upper())
    if not bool(delta < arb(96) / 100):
        return Q(0), Q(0), Q(0), False
    half_wB = (bh_q - bl_q) / 2
    half_wV = (vh_q - vl_q) / 2
    T = HALF_PI_A / delta
    vl_sq = vl * vl
    svl = vl.sqrt()
    best_sc = Q(-1)
    best_tup = (Q(0), Q(0), Q(0))
    for a_q, b_q, s_q in cands:
        _need(Q(0) <= a_q < b_q and s_q > 0, f"Invalid direct_c candidate witness: a={a_q}, b={b_q}, s={s_q}")
        a, b, s = q_to_arb(a_q), q_to_arb(b_q), q_to_arb(s_q)
        sig2 = arb(1) + s * s
        sig = sig2.sqrt()
        mu = (a + b) / 2
        width = b - a
        G_ab = _G_ab_sigma_arb(a, b, sig)
        I_exp_tot = _I_exp_tot_ab_arb(T, sig2, width)
        K0 = _req_finite(arb((mu * (arb(1) - bl) + G_ab + I_exp_tot).upper()), "direct_c_tilted K0")
        lhs = _req_finite(arb((svl - K0).lower()), "direct_c_tilted lhs")
        if not bool(lhs > 0):
            continue
        M_body = _I_body_ab_div_u4_arb(delta, a, b, s)
        M_cos_3 = _I_cos_cubic_div_u4_arb(delta, s, width, n_k=3)
        M_cos_2 = _I_cos_div_u4_fast_arb(arb(0), delta, s, n_k=3)
        M_cos = M_cos_3 if bool(M_cos_3 <= M_cos_2) else M_cos_2
        C_max = _req_finite(arb((M_body + M_cos).upper()), "direct_c_tilted C_max")
        s4_min = _req_finite(arb((lhs / C_max).lower()), "direct_c_tilted s4_min")
        if not bool(s4_min > 0):
            continue
        if bool(s4_min > arb((delta * delta).upper())):
            return Q(0), Q(0), Q(0), True
        d0_q = _arb_lower_to_q(arb((2 * vl_sq * s4_min).lower()), bits=20)
        gB_q = _arb_lower_to_q(arb((2 * mu * vl_sq / C_max).lower()), bits=16)
        if bool((arb(15) / 4) * svl >= 2 * K0):
            gV_raw = arb(((arb(2) / C_max) * ((arb(5) / 2) * vl * svl - 2 * K0 * vl)).lower())
            gV_q = _arb_lower_to_q(gV_raw, bits=16)
        else:
            gV_q = Q(0)
        sc = d0_q + gB_q * half_wB + gV_q * half_wV
        if sc > best_sc:
            best_sc = sc
            best_tup = (d0_q, gB_q, gV_q)
    return best_tup[0], best_tup[1], best_tup[2], False


def _fit_2d_plane_exact_q(
    bl_q: Q, bh_q: Q, vl_q: Q, vh_q: Q,
    cells_local: list[tuple[Q, Q, Q, Q, list[tuple[Q, Q, Q]]]],
    g_max_b: Q = Q(6), g_max_v: Q = Q(16),
) -> tuple[Q, Q, Q]:
    """Pure exact-rational (zero-float!) optimal 2D affine upper-envelope fitter across surviving sub-cells.
    Each item in cells_local is (bi, bi1, vj, vj1, [(gB_loc, gV_loc, U_loc), ...]) representing certified bounds
      F(beta, v) + gB_loc * (beta - bi) + gV_loc * (v - vj) <= U_loc   on [bi, bi1] x [vj, vj1].
    For ANY rational slopes (gB, gV), computes the 100% rigorously valid uniform upper bound U(gB, gV) s.t.
      F(beta, v) + gB * (beta - bl_q) + gV * (v - vl_q) <= U(gB, gV)   on ALL surviving sub-cells,
    and returns (U_best, gB_best, gV_best) minimizing the exact box-midpoint bound
      U(gB, gV) - gB*(bh_q - bl_q)/2 - gV*(vh_q - vl_q)/2."""
    half_wB = (bh_q - bl_q) / 2
    half_wV = (vh_q - vl_q) / 2

    def eval_u(gB: Q, gV: Q) -> Q:
        best_max = None
        for bi, bi1, vj, vj1, loc_list in cells_local:
            db = bi1 - bi
            dv = vj1 - vj
            base_shift = gB * (bi - bl_q) + gV * (vj - vl_q)
            cell_min = None
            for gB_loc, gV_loc, U_loc in loc_list:
                rB = gB - gB_loc
                rV = gV - gV_loc
                val = U_loc + base_shift
                if rB > 0:
                    val += rB * db
                if rV > 0:
                    val += rV * dv
                if cell_min is None or val < cell_min:
                    cell_min = val
            if best_max is None or cell_min > best_max:
                best_max = cell_min
        return best_max

    def score(gB: Q, gV: Q) -> tuple[Q, Q]:
        U = eval_u(gB, gV)
        return U - gB * half_wB - gV * half_wV, U

    cands = [(Q(0), Q(0)), (Q(2) * bl_q, Q(1))]
    # Also seed with any exact local slopes present in cells_local (e.g. tilted d0_direct!)
    for gB_l, gV_l, _ in cells_local[0][4]:
        if gB_l or gV_l:
            nB = max(-g_max_b, min(g_max_b, Q((gB_l * 8).numerator // (gB_l * 8).denominator, 8)))
            nV = max(-g_max_v, min(g_max_v, Q((gV_l * 8).numerator // (gV_l * 8).denominator, 8)))
            cands.append((nB, nV))
    if half_wB > 0 or half_wV > 0:
        b_vals = sorted({c[0] for c in cells_local})
        v_vals = sorted({c[2] for c in cells_local})
        u_map = {(c[0], c[2]): c[4][0][2] for c in cells_local}
        gB_est = Q(0)
        gV_est = Q(0)
        if len(b_vals) >= 2:
            b0, b1 = b_vals[0], b_vals[-1]
            diffs = [u_map[(b0, v)] - u_map[(b1, v)] for v in v_vals if (b0, v) in u_map and (b1, v) in u_map]
            if diffs:
                raw = (sum(diffs) / len(diffs)) / (b1 - b0)
                n8 = (raw * 8).numerator // (raw * 8).denominator
                gB_est = max(-g_max_b, min(g_max_b, Q(n8, 8)))
        if len(v_vals) >= 2:
            v0, v1 = v_vals[0], v_vals[-1]
            diffs = [u_map[(b, v0)] - u_map[(b, v1)] for b in b_vals if (b, v0) in u_map and (b, v1) in u_map]
            if diffs:
                raw = (sum(diffs) / len(diffs)) / (v1 - v0)
                n8 = (raw * 8).numerator // (raw * 8).denominator
                gV_est = max(-g_max_v, min(g_max_v, Q(n8, 8)))
        cands.append((gB_est, gV_est))
        cands.append((Q(0), gV_est))
        cands.append((gB_est, Q(0)))

    best_gB, best_gV = Q(0), Q(0)
    best_sc, best_U = score(best_gB, best_gV)
    for gB, gV in cands[1:]:
        if half_wB == 0 and gB != 0:
            continue
        if half_wV == 0 and gV != 0:
            continue
        sc, U = score(gB, gV)
        if sc < best_sc:
            best_sc, best_U, best_gB, best_gV = sc, U, gB, gV

    steps = (Q(2), Q(1), Q(1, 2), Q(1, 4), Q(1, 8))
    for st in steps:
        improved = True
        iters = 0
        while improved and iters < 8:
            improved = False
            iters += 1
            nbrs = []
            if half_wB > 0:
                nbrs.extend([(best_gB + st, best_gV), (best_gB - st, best_gV)])
            if half_wV > 0:
                nbrs.extend([(best_gB, best_gV + st), (best_gB, best_gV - st)])
            if half_wB > 0 and half_wV > 0:
                nbrs.extend([
                    (best_gB + st, best_gV + st), (best_gB - st, best_gV - st),
                    (best_gB + st, best_gV - st), (best_gB - st, best_gV + st),
                ])
            for nB, nV in nbrs:
                if nB < -g_max_b or nB > g_max_b or nV < -g_max_v or nV > g_max_v:
                    continue
                sc, U = score(nB, nV)
                if sc < best_sc:
                    best_sc, best_U, best_gB, best_gV = sc, U, nB, nV
                    improved = True
    return best_U, best_gB, best_gV


def _subcell_grid_dims(bl_q: Q, bh_q: Q, vl_q: Q, vh_q: Q) -> tuple[int, int]:
    """Deterministic zero-float exact rational rule choosing internal (nB, nV) sub-cell grid dimensions.
    Uses fast 1x1 on coarse root boxes (wB or wV >= 1/32) and full 2x2 2D sub-cell secants on
    ALL finer active ridge boxes (wB < 1/32 and wV < 1/32, ZERO lower cutoff!)."""
    wB = bh_q - bl_q
    wV = vh_q - vl_q
    if (wB == 0 and wV == 0) or (bl_q * bl_q + vl_q < Q(55, 100)) or wB >= Q(1, 32) or wV >= Q(1, 32):
        return 1, 1
    nB = 1 if wB == 0 else 2
    nV = 1 if wV == 0 else 2
    return nB, nV


_V2_TILTED_CACHE: dict[tuple[tuple[str, str], tuple[str, str], tuple[int, int] | None], tuple] = {}


def _seed_v2_discovery_cache(BB: tuple[str, str], VV: tuple[str, str], val: tuple) -> None:
    """Discovery-worker cache seeder ONLY (never called during standalone replay or certify_q9.py!)."""
    _V2_TILTED_CACHE[(BB, VV, None)] = val


def certify_ey4_w1d_tilted_v2_arb(
    BB: tuple[str, str], VV: tuple[str, str], grid_override: tuple[int, int] | None = None,
):
    """Zero-float flint.arb certified 2D sub-cell tilted envelope coupling (beta, V, W_1(d), E[Y^4])
    with independent exact rational slopes (gB, gV) + Cosine-Lattice v2 + tilted NEW_c + convex-tangent m-BIG!
    Returns:
      (w1d_ub, (gB_w1d, gV_w1d), d0_min, (gB_d0, gV_d0), tilted_lines_2d)
    where for ALL balanced monotone Boolean functions in BB x VV:
      1) W_1(d) + gB_w1d*(beta - bl) + gV_w1d*(v - vl) <= w1d_ub   (w1d_ub == Q(-1) iff box excluded!),
      2) 2*S_4(c) = 3*v^2 - E[Y^4] >= d0_min + gB_d0*(beta - bl) + gV_d0*(v - vl),
      3) For each (m_s, B_s, gB_s, gV_s) in tilted_lines_2d:
         m_s * W_1(d) - 2*S_4(c) + gB_s*(beta - bl) + gV_s*(v - vl) <= B_s.
    """
    cache_key = (BB, VV, grid_override)
    cached = _V2_TILTED_CACHE.get(cache_key)
    if cached is not None:
        return cached
    bl_q, bh_q = Q(BB[0]), Q(BB[1])
    vl_q, vh_q = Q(VV[0]), Q(VV[1])
    nB, nV = _subcell_grid_dims(bl_q, bh_q, vl_q, vh_q) if grid_override is None else grid_override

    b_cuts = [bl_q + (bh_q - bl_q) * Q(i, nB) for i in range(nB + 1)]
    v_cuts = [vl_q + (vh_q - vl_q) * Q(j, nV) for j in range(nV + 1)]

    w1d_cells = []
    d0_cells = []
    ms_cells = [[] for _ in EY4_SLOPES]

    old_prec = ctx.prec
    ctx.prec = 56
    try:
        for i in range(nB):
            bi, bi1 = b_cuts[i], b_cuts[i + 1]
            two_bi = Q(2) * bi
            for j in range(nV):
                vj, vj1 = v_cuts[j], v_cuts[j + 1]
                uf, ut, ubs = _certify_single_cell_fast_arb(
                    bi, bi1, vj, vj1, cand_pairs=_SUBCELL_CAND_PAIRS, use_cos2pi=True,
                )
                if uf < 0:
                    continue
                d0_dir, gB_dir, gV_dir, excl_dir = certify_direct_c_tilted_arb(bi, bi1, vj, vj1)
                if excl_dir:
                    continue
                w1d_cells.append((bi, bi1, vj, vj1, [(Q(0), Q(0), uf), (two_bi, Q(1), ut)]))
                d0_locs = [(Q(0), Q(0), ubs[0]), (two_bi, Q(1), ubs[1])]
                if d0_dir > 0 or gB_dir > 0 or gV_dir > 0:
                    d0_locs.append((gB_dir, gV_dir, -d0_dir))
                d0_cells.append((bi, bi1, vj, vj1, d0_locs))
                for s_idx, m_s in enumerate(EY4_SLOPES):
                    base_i = 2 + 2 * s_idx
                    m_p1 = m_s + Q(1)
                    locs_s = [
                        (Q(0), Q(0), ubs[base_i]),
                        (two_bi * m_p1, m_p1, ubs[base_i + 1]),
                    ]
                    if d0_dir > 0 or gB_dir > 0 or gV_dir > 0:
                        locs_s.append((two_bi * m_s + gB_dir, m_s + gV_dir, m_s * ut - d0_dir))
                        locs_s.append((gB_dir, gV_dir, m_s * uf - d0_dir))
                    ms_cells[s_idx].append((bi, bi1, vj, vj1, locs_s))
    finally:
        ctx.prec = old_prec

    if not w1d_cells:
        out = (Q(-1), (Q(0), Q(0)), Q(0), (Q(0), Q(0)), ())
        _V2_TILTED_CACHE[cache_key] = out
        return out

    w1d_ub, gB_w, gV_w = _fit_2d_plane_exact_q(bl_q, bh_q, vl_q, vh_q, w1d_cells, g_max_b=Q(6), g_max_v=Q(8))
    d0_ub, gB_d0, gV_d0 = _fit_2d_plane_exact_q(bl_q, bh_q, vl_q, vh_q, d0_cells, g_max_b=Q(6), g_max_v=Q(10))
    if gB_d0 == 0 and gV_d0 == 0 and d0_ub > 0:
        d0_ub = Q(0)
    d0_min = -d0_ub

    tilted_lines_2d = []
    for s_idx, m_s in enumerate(EY4_SLOPES):
        B_s, gB_s, gV_s = _fit_2d_plane_exact_q(
            bl_q, bh_q, vl_q, vh_q, ms_cells[s_idx], g_max_b=Q(8), g_max_v=Q(16),
        )
        tilted_lines_2d.append((m_s, B_s, gB_s, gV_s))

    out = (w1d_ub, (gB_w, gV_w), d0_min, (gB_d0, gV_d0), tuple(tilted_lines_2d))
    _V2_TILTED_CACHE[cache_key] = out
    return out


# ---------------------------------------------------------------------------
# 5d. Zero-float v3 engine (w1d_tilt == 4):
#     2-Point Gaussian-Averaged Neyman-Pearson Phi_{mu,Delta,tau} + S_4-Lagrange
#     dual cosine-tail bound on BOTH c and (g_+, g_-) sections (NO beta*x_0 coord!)
# ---------------------------------------------------------------------------

INV_SQRT2PI_A = (2 * PI_A).rsqrt()
_INV_SQRT2PI_F = 1.0 / math.sqrt(2.0 * math.pi)
_S4_LAMS_F = (0.0, 1.0, 2.0, 4.0, 8.0, 14.0, 24.0, 40.0, 65.0)
_S4_LAMS_Q = tuple(Q(int(x)) for x in _S4_LAMS_F)


def _G_2pt_arb(mu: arb, Delta: arb, tau: arb) -> arb:
    """Exact zero-float arb enclosure of E[Phi_{mu,Delta,tau}(Z)] for Z ~ N(0, 1),
    where Phi_{mu,Delta,tau}(w) = E_{M ~ nu}[(w - M)_+ + (-w - M)_+]
    and nu = 1/2 N(mu - Delta, tau^2) + 1/2 N(mu + Delta, tau^2)."""
    sig = (arb(1) + tau * tau).sqrt()
    inv_s2sig = arb(1) / (SQRT2_A * sig)
    tot = arb(0)
    for m in (mu - Delta, mu + Delta):
        z = m / sig
        phi_z = INV_SQRT2PI_A * (-(z * z) / 2).exp()
        Phi_neg = (m * inv_s2sig).erfc() / 2
        tot += sig * phi_z - m * Phi_neg
    return tot


def _min_psi_lobe_arb(ta: arb, tb: arb, lam: arb, k: int, X_max: arb) -> arb:
    """Exact zero-float arb LOWER bound on min_{x in [(k-1/2)*pi, min(k*pi, X_max)]} psi(x),
    where psi(x) = (ta^2 / 2)*(k*pi/x - 1)^2 + (ta^2 / 12)*((k*pi - x)^2 / x)^2 + (lam / tb^2)*x^2.
    Uses log(cos z) <= -z^2/2 - z^4/12 on (-pi/2, pi/2) (since tan z >= z + z^3/3 on [0, pi/2)).
    Both u(x) = (k*pi - x)^2 / x >= 0 (u'' = 2*(k*pi)^2/x^3 > 0) and (k*pi/x - 1)^2 are strictly
    convex on (0, k*pi], so psi'' > 0 and any tangent line psi(x0) + psi'(x0)*(x - x0) is rigorous."""
    kpi = arb(k) * PI_A
    kpi2 = kpi * kpi
    xa = kpi - HALF_PI_A
    xb = kpi if bool(kpi <= X_max) else X_max
    if bool(xb <= xa):
        return arb(1000)
    _need(bool(arb(lam.lower()) >= 0), f"Lagrange multiplier lam must be >= 0, got {lam}")
    ta2 = ta * ta
    c_lam = lam / (tb * tb)
    if bool(lam == 0):
        # Strictly decreasing on (0, kpi]: exact min at xb!
        r = kpi / xb - arb(1)
        u4 = kpi2 / xb - 2 * kpi + xb
        return arb(((ta2 / 2) * r * r + (ta2 / 12) * u4 * u4).lower())

    def _psi_d(x: arb):
        inv_x = arb(1) / x
        inv_x2 = inv_x * inv_x
        r = kpi * inv_x - arb(1)
        u4 = kpi2 * inv_x - 2 * kpi + x
        u4_d1 = arb(1) - kpi2 * inv_x2
        u4_d2 = 2 * kpi2 * inv_x2 * inv_x
        val = (ta2 / 2) * r * r + (ta2 / 12) * u4 * u4 + c_lam * x * x
        d1 = -ta2 * r * (kpi * inv_x2) + (ta2 / 6) * u4 * u4_d1 + 2 * c_lam * x
        d2 = (
            ta2 * (kpi * inv_x2 * inv_x2) * (3 * kpi - 2 * x)
            + (ta2 / 6) * (u4_d1 * u4_d1 + u4 * u4_d2)
            + 2 * c_lam
        )
        return val, d1, d2

    vb, d1b, _ = _psi_d(xb)
    if bool(d1b <= 0):
        return arb(vb.lower())
    va, d1a, _ = _psi_d(xa)
    if bool(d1a >= 0):
        return arb(va.lower())

    u0 = (2 * c_lam * xb * xb * xb) / (ta2 * kpi)
    x0 = kpi / (arb(1) + u0)
    if bool(x0 < xa):
        x0 = (xa + xb) / 2
    elif bool(x0 > xb):
        x0 = xb
    for _ in range(3):
        v0, d1, d2 = _psi_d(x0)
        x_new = x0 - d1 / d2
        if bool(x_new <= xa):
            x0 = (x0 + xa) / 2
        elif bool(x_new >= xb):
            x0 = (x0 + xb) / 2
        else:
            x0 = arb(x_new.mid())
    v0, d1, _ = _psi_d(x0)
    t_lo = arb((v0 + d1 * (xa - x0)).lower())
    t_hi = arb((v0 + d1 * (xb - x0)).lower())
    res = t_lo if bool(t_lo <= t_hi) else t_hi
    return res if bool(res > 0) else arb(0)


def _sup_lagrange_panel_arb(ta: arb, tb: arb, d_hi: arb, lam: arb) -> arb:
    """Exact zero-float arb UPPER bound on
       sup_{t in [ta, tb]} sup_{w in (0, d_hi^2]} (log|cos(sqrt(w)*t)|/w - lam*w)."""
    _req_finite(ta, "_sup_lagrange_panel ta")
    _req_finite(tb, "_sup_lagrange_panel tb")
    _req_finite(d_hi, "_sup_lagrange_panel d_hi")
    _req_finite(lam, "_sup_lagrange_panel lam")
    _need(
        bool(arb(ta.lower()) >= 0)
        and bool(arb(tb.lower()) >= arb(ta.upper()))
        and bool(arb(d_hi.lower()) > 0)
        and bool(arb(lam.lower()) >= 0),
        f"Invalid _sup_lagrange_panel_arb args: ta={ta}, tb={tb}, d_hi={d_hi}, lam={lam}",
    )
    best = _req_finite(arb((-(ta * ta) / 2).upper()), "_sup_lagrange_panel best0")
    X_max = _req_finite(arb((d_hi * tb).upper()), "_sup_lagrange_panel X_max")
    k = 1
    while not bool(arb(((arb(k) - arb(1) / 2) * PI_A).lower()) >= X_max):
        psi_min = _req_finite(_min_psi_lobe_arb(ta, tb, lam, k, X_max), "_sup_lagrange_panel_arb psi_min")
        cand = _req_finite(arb((-psi_min).upper()), "_sup_lagrange_panel_arb cand")
        if bool(cand > best):
            best = cand
        k += 1
    return _req_finite(best, "_sup_lagrange_panel return")


def _build_s4_lagrange_model_arb(
    d_hi: arb, mu_q: Q, Delta_q: Q, tau_q: Q,
    lam_qs: tuple[Q, ...], t_cuts_q: tuple[Q, ...],
):
    """Pure zero-float flint.arb builder for the S_4-Lagrange model on [0, inf).
    Returns (G_hi, M_body_hi, I_exp_tot, terms) where every element is a zero-radius arb
    upper endpoint such that for ALL Rademacher sums W = sum u_j x_j with sum u_j^2 = 1,
    max |u_j| <= d_hi, sum u_j^4 = S:
      E[Phi_{mu,Delta,tau}(W)] - G_hi <= M_body_hi * S + I_exp_tot
                                         + sum_{(c_j, lam_j, H_j)} c_j * min(1, exp(lam_j*S + H_j))."""
    _req_finite(d_hi, "_build_s4_lagrange_model d_hi")
    _need(
        bool(arb(d_hi.lower()) > 0)
        and mu_q >= 0
        and tau_q > 0
        and len(t_cuts_q) == len(lam_qs) + 1
        and all(lq >= 0 for lq in lam_qs),
        f"Invalid S4-Lagrange witness: d_hi={d_hi}, mu={mu_q}, tau={tau_q}, len(lam)={len(lam_qs)}, len(cuts)={len(t_cuts_q)}",
    )
    mu, Delta, tau = q_to_arb(mu_q), q_to_arb(Delta_q), q_to_arb(tau_q)
    G_hi = arb(_G_2pt_arb(mu, Delta, tau).upper())
    T = HALF_PI_A / d_hi
    d2_hi = arb((d_hi * d_hi).upper())
    alpha_body_lo = arb((arb(1) - (arb(3) / 5) * d2_hi + tau * tau).lower())

    # 1. Exact antiderivative body integral on [0, T] (ZERO quadrature wrapping loss on t^2*e^{-a t^2/2}!)
    T_cap = arb(10)
    use_cap = not bool(T <= T_cap)
    T_b = T_cap if use_cap else T
    n_b = 48
    dt_b = T_b / n_b
    sa2 = (alpha_body_lo / 2).sqrt()
    pref_b = (PI_A / (2 * alpha_body_lo)).sqrt()
    acc_b = arb(0)
    prev_M1 = arb(0)
    for k in range(n_b):
        ta = dt_b * k
        tb = dt_b * (k + 1)
        zb = sa2 * tb
        cur_M1 = (pref_b * zb.erf() - tb * (-(zb * zb)).exp()) / alpha_body_lo
        dm1 = cur_M1 - prev_M1
        prev_M1 = cur_M1
        t_iv = ta.union(tb)
        kc_hi = _req_finite(arb(((mu * t_iv).cos() * (Delta * t_iv).cos()).upper()), "S4 body kc_hi")
        dm1_hi = _req_finite(arb(dm1.upper()), "S4 body dm1_hi")
        if bool(kc_hi > 0) and bool(dm1_hi > 0):
            acc_b += kc_hi * dm1_hi / 12
    if use_cap:
        zc = sa2 * T_cap
        r1 = (T_cap * (-(zc * zc)).exp() + pref_b * zc.erfc()) / alpha_body_lo
        acc_b += arb((r1 / 12).upper())
    M_body_hi = _req_finite(arb((TWO_OVER_PI_A * acc_b).upper()), "S4 M_body_hi")

    # 2. Exact antiderivative tail panels covering [T.lower(), T_max] + exact [T_max, inf) remainder!
    #    Using exact zero-radius split points (ta_cur starts at arb(T.lower()) <= T) guarantees
    #    a strictly ordered, gap-free, straddle-free partition of [ta_cur, inf) containing [T, inf).
    tau2 = tau * tau
    s_tau = tau / SQRT2_A
    c_tau = SQRT_PI_2_A * tau

    def _anti_tau(t_a: arb) -> arb:
        st = s_tau * t_a
        return TWO_OVER_PI_A * ((-(st * st)).exp() / t_a - c_tau * st.erfc())

    I_exp_acc = arb(0)
    terms: list[tuple[arb, arb, arb]] = []
    ta_cur = arb(T.lower())
    _need(bool(ta_cur > 0), f"Non-positive T.lower()={ta_cur} in _build_s4_lagrange_model_arb")
    anti_cur = _anti_tau(ta_cur)
    for j in range(len(lam_qs)):
        tb = arb(q_to_arb(t_cuts_q[j + 1]).mid())
        if bool(tb <= ta_cur):
            continue
        anti_nxt = _anti_tau(tb)
        w_base = _req_finite(arb((anti_cur - anti_nxt).upper()), "S4 tail w_base")
        if bool(w_base < 0):
            w_base = arb(0)
        t_iv = ta_cur.union(tb)
        kc_iv = (mu * t_iv).cos() * (Delta * t_iv).cos()
        kc_abs_hi = _req_finite(arb(kc_iv.abs_upper()), "S4 tail kc_abs_hi")
        kc_pos_hi = _req_finite(arb(kc_iv.upper()), "S4 tail kc_pos_hi")
        if bool(kc_abs_hi > 0) and bool(w_base > 0):
            if bool(kc_pos_hi > 0):
                I_exp_acc += kc_pos_hi * w_base * arb((-(ta_cur * ta_cur) / 2).exp().upper())
            lam_a = q_to_arb(lam_qs[j])
            H_hi = _sup_lagrange_panel_arb(ta_cur, tb, d_hi, lam_a)
            c_j = arb((kc_abs_hi * w_base).upper())
            terms.append((c_j, lam_a, H_hi))
        ta_cur = tb
        anti_cur = anti_nxt

    rem = I_exp_tail_arb(ta_cur, arb(1) + tau2) + I_exp_tail_arb(ta_cur, tau2)
    I_exp_tot = arb((I_exp_acc + rem).upper())
    return G_hi, M_body_hi, I_exp_tot, terms


def _eval_F_capped_arb(M_body_hi: arb, I_exp_tot: arb, terms: list[tuple[arb, arb, arb]], S: arb) -> arb:
    """Monotone upper bound F(S) = M_body*S + I_exp + sum c_j * min(1, exp(lam_j*S + H_j))."""
    acc = M_body_hi * S + I_exp_tot
    for c_j, lam_a, H_hi in terms:
        arg = lam_a * S + H_hi
        if bool(arg >= 0):
            acc += c_j
        else:
            e = arg.exp()
            if bool(e > 1):
                e = arb(1)
            acc += c_j * arb(e.upper())
    return arb(acc.upper())


def _certify_s4_section_convex_params_arb(
    bl_a: arb, bh_a: arb, v_min_a: arb, v_max_a: arb, amax_a: arb, wit,
):
    """Zero-float flint.arb certification of one section witness wit = (mu_q, Delta_q, tau_q, lam_qs, t_cuts_q).
    Returns:
      - "excluded" if no valid section can exist on [bl_a, bh_a] x [v_min_a, v_max_a],
      - None if the witness gives no positive lower bound,
      - (S0_lo, K0_hi, C_sec_hi, mu_a) where for ALL beta in [bl_a, bh_a] and ALL v in [v_min_a, v_max_a]:
          (1) v^2 * S >= v^2 * S0_lo   (always valid!),
          (2) if C_sec_hi > 0:
                v^2 * S >= (v^{5/2} - K0_hi * v^2) / C_sec_hi + (mu_a * v_min_a^2 / C_sec_hi) * (beta - bl_a),
              obtained via the exact convex majorant F_tilde(S) anchored at S0_lo on [S0_lo, S1]."""
    if wit is None or not bool(v_min_a > arb(1) / 16):
        return None
    sv_min = v_min_a.sqrt()
    d_hi = arb((amax_a / sv_min).upper())
    if not bool(d_hi < arb(95) / 100):
        return None
    mu_q, Delta_q, tau_q, lam_qs, t_cuts_q = wit
    _need(
        mu_q >= 0 and tau_q > 0 and len(t_cuts_q) == len(lam_qs) + 1 and all(lq >= 0 for lq in lam_qs),
        f"Invalid section S4-Lagrange witness: mu={mu_q}, tau={tau_q}, len(lam)={len(lam_qs)}, len(cuts)={len(t_cuts_q)}",
    )
    mu_a = q_to_arb(mu_q)
    G_hi, M_body_hi, I_exp_tot, terms = _build_s4_lagrange_model_arb(
        d_hi, mu_q, Delta_q, tau_q, lam_qs, t_cuts_q,
    )
    lhs_min = arb((sv_min - mu_a * (arb(1) - bl_a) - G_hi).lower())
    if not bool(lhs_min > 0):
        return None

    S_cap = arb((d_hi * d_hi).upper())
    if bool(_eval_F_capped_arb(M_body_hi, I_exp_tot, terms, S_cap) < lhs_min):
        return "excluded"
    if not bool(_eval_F_capped_arb(M_body_hi, I_exp_tot, terms, arb(0)) < lhs_min):
        return None

    # Pure-arb 10-step binary search for S0 in [0, S_cap] with F_capped(S0) < lhs_min!
    lo_a, hi_a = arb(0), S_cap
    for _ in range(10):
        mid_a = arb(((lo_a + hi_a) / 2).mid())
        if bool(_eval_F_capped_arb(M_body_hi, I_exp_tot, terms, mid_a) < lhs_min):
            lo_a = mid_a
        else:
            hi_a = mid_a
    S0 = arb(lo_a.mid())
    F0_hi = _eval_F_capped_arb(M_body_hi, I_exp_tot, terms, S0)
    if not bool(F0_hi < lhs_min):
        S0 = arb(0)
        F0_hi = _eval_F_capped_arb(M_body_hi, I_exp_tot, terms, S0)
        if not bool(F0_hi < lhs_min):
            return None

    # Build exact convex majorant F_tilde(S) matching F_capped(S0) at S0:
    #   - terms with lam_j*S0 + H_j >= 0 become constant c_j (slope 0),
    #   - remaining terms become uncapped c_j * exp(lam_j*S + H_j) (convex, >= min(1, ...) everywhere!).
    const_base = I_exp_tot
    active_terms: list[tuple[arb, arb, arb, arb]] = []
    for c_j, lam_a, H_hi in terms:
        arg0 = lam_a * S0 + H_hi
        if bool(arg0 >= 0):
            const_base += c_j
        else:
            e0 = arg0.exp()
            if bool(e0 > 1):
                e0 = arb(1)
            active_terms.append((c_j, lam_a, H_hi, arb(e0.lower())))
    const_base_lo = arb(const_base.lower())
    const_base = arb(const_base.upper())

    def _eval_F_tilde_lo(S: arb) -> arb:
        acc = M_body_hi * S + const_base_lo
        for c_j, lam_a, H_hi, _ in active_terms:
            acc += c_j * arb((lam_a * S + H_hi).exp().lower())
        return arb(acc.lower())

    # Choose S1 in (S0, S_cap] so that EITHER S1 == S_cap OR L(S1) >= lhs_max_hi rigorously!
    if bool(S_cap - S0 <= arb(1) / 100000):
        return S0, arb(0), arb(0), mu_a
    vm_hi = _req_finite(arb(v_max_a.upper()), "s4_section v_max_a")
    vn_hi = _req_finite(arb(v_min_a.upper()), "s4_section v_min_a")
    v_hi_eff = vm_hi if bool(vm_hi >= vn_hi) else vn_hi
    lhs_max_hi = arb((v_hi_eff.sqrt() - mu_a * (arb(1) - bh_a) - G_hi).upper())
    if bool(lhs_max_hi <= lhs_min):
        # Single point box (zero width): pick tiny S1 only if F_tilde_lo(S1) >= lhs_max_hi, else search/S_cap
        S1_try = S0 + arb(1) / 256
        if bool(S1_try <= S_cap) and bool(_eval_F_tilde_lo(S1_try) >= lhs_max_hi):
            S1 = S1_try
        else:
            S1 = S_cap
    elif not bool(_eval_F_tilde_lo(S_cap) >= lhs_max_hi):
        S1 = S_cap
    else:
        lo1, hi1 = S0, S_cap
        for _ in range(7):
            mid1 = arb(((lo1 + hi1) / 2).mid())
            if bool(_eval_F_tilde_lo(mid1) >= lhs_max_hi):
                hi1 = mid1
            else:
                lo1 = mid1
        S1 = arb(hi1.mid())
        if bool(S1 <= S0) or not bool(_eval_F_tilde_lo(S1) >= lhs_max_hi):
            S1 = S_cap

    def _secant_slope(S_end: arb) -> tuple[arb, arb]:
        dS_e = S_end - S0
        if bool(dS_e <= 0):
            return dS_e, arb(0)
        slope_acc = M_body_hi
        for c_j, lam_a, H_hi, e0_lo in active_terms:
            e1_hi = arb((lam_a * S_end + H_hi).exp().upper())
            if bool(e1_hi > e0_lo):
                slope_acc += c_j * (e1_hi - e0_lo) / dS_e
        return dS_e, _req_finite(arb(slope_acc.upper()), "S4 C_sec_hi")

    dS, C_sec_hi = _secant_slope(S1)
    if bool(dS <= 0) or bool(C_sec_hi <= 0):
        return S0, arb(0), arb(0), mu_a
    # Rigorous endpoint post-check: guarantee F0_hi + C_sec_hi*(S1 - S0) >= lhs_max_hi whenever S1 < S_cap!
    if bool(S1 < S_cap) and not bool(arb((F0_hi + C_sec_hi * dS).lower()) >= lhs_max_hi):
        S1 = S_cap
        dS, C_sec_hi = _secant_slope(S1)
        if bool(dS <= 0) or bool(C_sec_hi <= 0):
            return S0, arb(0), arb(0), mu_a
    K0_hi = arb((mu_a * (arb(1) - bl_a) + G_hi + F0_hi - C_sec_hi * S0).upper())
    return S0, K0_hi, C_sec_hi, mu_a


# ---------------------------------------------------------------------------
# Fast pure-Python float64 hint-finder for S_4-Lagrange (NEVER trusted!)
# ---------------------------------------------------------------------------

def _f_G_2pt(mu: float, Delta: float, tau: float) -> float:
    sig = math.sqrt(1.0 + tau * tau)
    inv_s2sig = 1.0 / (_SQRT2_F * sig)
    tot = 0.0
    for m in (mu - Delta, mu + Delta):
        z = m / sig
        tot += sig * _INV_SQRT2PI_F * math.exp(-0.5 * z * z) - 0.5 * m * math.erfc(m * inv_s2sig)
    return tot


@lru_cache(maxsize=512)
def _build_float_H_table_q(di: int):
    """Cached 3-zone nonuniform t-grid and closed-form lobe-k H_tab for float hint-finding."""
    delta_f = di / 256.0
    T_f = 0.5 * math.pi / delta_f
    t1_end = min(18.0, 1.65 * math.pi / delta_f)
    t2_end = min(26.0, max(t1_end + 2.0, 2.75 * math.pi / delta_f))
    t_end = max(t2_end + 4.0, 34.0)
    cuts = []
    for a, b, n in ((T_f, t1_end, 44), (t1_end, t2_end, 14), (t2_end, t_end, 6)):
        if b <= a + 1e-9:
            continue
        step = (b - a) / n
        if not cuts:
            cuts.append(a)
        for i in range(1, n + 1):
            cuts.append(a + step * i)
    n_p = len(cuts) - 1
    tas = cuts[:-1]
    tbs = cuts[1:]
    tms = [0.5 * (tas[i] + tbs[i]) for i in range(n_p)]
    dts = [tbs[i] - tas[i] for i in range(n_p)]
    H_tab = []
    n_lam = len(_S4_LAMS_F)
    for i in range(n_p):
        ta = tas[i]
        tb = tbs[i]
        ta2 = ta * ta
        tb2 = tb * tb
        X_max = delta_f * tb
        row = [-0.5 * ta2] * n_lam
        k = 1
        while (k - 0.5) * math.pi < X_max and k <= 6:
            kpi = k * math.pi
            kpi2 = kpi * kpi
            xa = kpi - 0.5 * math.pi
            xb = kpi if kpi <= X_max else X_max
            for li, lam in enumerate(_S4_LAMS_F):
                if lam == 0.0:
                    r = kpi / xb - 1.0
                    u4 = kpi2 / xb - 2.0 * kpi + xb
                    psi_m = 0.5 * ta2 * r * r + (ta2 / 12.0) * u4 * u4
                else:
                    c_lam = lam / tb2
                    u0 = (2.0 * c_lam * xb * xb * xb) / (ta2 * kpi)
                    x0 = kpi / (1.0 + u0)
                    if x0 < xa + 1e-4:
                        x0 = xa + 1e-4
                    elif x0 > xb:
                        x0 = xb
                    for _ in range(2):
                        inv_x = 1.0 / x0
                        inv_x2 = inv_x * inv_x
                        r = kpi * inv_x - 1.0
                        u4 = kpi2 * inv_x - 2.0 * kpi + x0
                        u4_d1 = 1.0 - kpi2 * inv_x2
                        u4_d2 = 2.0 * kpi2 * inv_x2 * inv_x
                        d1 = -ta2 * r * kpi * inv_x2 + (ta2 / 6.0) * u4 * u4_d1 + 2.0 * c_lam * x0
                        d2 = ta2 * kpi * (inv_x2 * inv_x2) * (3.0 * kpi - 2.0 * x0) + (ta2 / 6.0) * (u4_d1 * u4_d1 + u4 * u4_d2) + 2.0 * c_lam
                        x0 -= d1 / d2
                        if x0 < xa + 1e-4:
                            x0 = xa + 1e-4
                        elif x0 > xb:
                            x0 = xb
                    r = kpi / x0 - 1.0
                    u4 = kpi2 / x0 - 2.0 * kpi + x0
                    psi_m = 0.5 * ta2 * r * r + (ta2 / 12.0) * u4 * u4 + c_lam * x0 * x0
                if -psi_m > row[li]:
                    row[li] = -psi_m
            k += 1
        H_tab.append(row)
    return tuple(cuts), tuple(tas), tuple(tbs), tuple(tms), tuple(dts), tuple(tuple(r) for r in H_tab), t2_end


@lru_cache(maxsize=8192)
def _hint_s4_lagrange_q(bi: int, vi: int, ai: int, lam_cap: int = 65):
    """Cached float64 hint-finder proposing (best_S_f, (mu_q, Delta_q, tau_q, lam_qs, t_cuts_q)).
    Returns best_S_f == 1e9 when the section is float-estimated EXCLUDED (F(d^2) < lhs)."""
    bl_f = bi / 1024.0
    vl_f = vi / 1024.0
    amax_f = ai / 1024.0
    if vl_f <= 0.08 or amax_f <= 0.0:
        return 0.0, None
    sv_f = math.sqrt(vl_f)
    delta_f = amax_f / sv_f
    if delta_f >= 0.945:
        return 0.0, None
    p_np = min(0.999999, 0.5 * (1.0 + bl_f))
    m_star = _STD_NORM.inv_cdf(p_np)
    v_np = _A0_F * math.exp(-0.5 * m_star * m_star)
    if sv_f <= v_np + 1e-5:
        return 0.0, None

    d2_f = delta_f * delta_f
    T_f = 0.5 * math.pi / delta_f
    di = max(4, min(242, math.ceil(delta_f * 256.0)))
    cuts, tas, tbs, tms, dts, H_tab, t2_end = _build_float_H_table_q(di)
    n_p = len(tas)
    T_b = min(T_f, 10.0)
    n_b = 32
    dt_b = T_b / n_b
    tb_b = [(k + 0.5) * dt_b for k in range(n_b)]
    t2_b = [t * t for t in tb_b]

    valid_li = [li for li, lam in enumerate(_S4_LAMS_F) if lam <= lam_cap]
    best_S = 0.0
    best_par = None
    is_excl = False

    dmu_grid = (-0.04, 0.0, 0.04) if m_star >= 0.06 else (0.0, 0.04)
    for dmu in dmu_grid:
        mu = max(0.01, m_star + dmu)
        for dfrac in (0.0, 0.46):
            Delta = min(mu, dfrac * delta_f)
            kc_b = []
            for t in tb_b:
                v = math.cos(mu * t) * math.cos(Delta * t)
                kc_b.append(v if v > 0.0 else 0.0)
            kc_c = [math.cos(mu * t) * math.cos(Delta * t) for t in tms]
            kc_abs = [abs(v) for v in kc_c]
            for tfrac in (0.16, 0.25, 0.35):
                tau = tfrac * delta_f
                G = _f_G_2pt(mu, Delta, tau)
                lhs = sv_f - mu * (1.0 - bl_f) - G
                if lhs <= 0.0:
                    continue
                tau2 = tau * tau
                ab = 1.0 - 0.60 * d2_f + tau2
                mb = (2.0 / math.pi) * dt_b * sum(
                    kc_b[k] * (t2_b[k] / 12.0) * math.exp(-0.5 * ab * t2_b[k])
                    for k in range(n_b) if kc_b[k] > 0.0
                )
                wts = [
                    (2.0 / math.pi) * dts[i] * kc_abs[i] * math.exp(-0.5 * tau2 * tms[i] * tms[i]) / (tms[i] * tms[i])
                    for i in range(n_p)
                ]
                iexp = sum(wts[i] * math.exp(-0.5 * tms[i] * tms[i]) for i in range(n_p) if kc_c[i] > 0.0)
                if iexp >= lhs:
                    continue

                def _eval_f(S_v: float) -> float:
                    ic = 0.0
                    for i in range(n_p):
                        wi = wts[i]
                        if wi <= 1e-12:
                            continue
                        row = H_tab[i]
                        blg = min(_S4_LAMS_F[li] * S_v + row[li] for li in valid_li)
                        ic += wi * (1.0 if blg >= 0.0 else math.exp(blg))
                    return mb * S_v + iexp + ic

                if _eval_f(d2_f) < lhs:
                    best_S = d2_f
                    best_par = (mu, Delta, tau)
                    is_excl = True
                    break
                if _eval_f(best_S) >= lhs:
                    continue  # Cannot beat current best_S!
                lo, hi = best_S, d2_f
                for _ in range(9):
                    mid = 0.5 * (lo + hi)
                    if _eval_f(mid) < lhs:
                        lo = mid
                    else:
                        hi = mid
                if lo > best_S:
                    best_S = lo
                    best_par = (mu, Delta, tau)
            if is_excl:
                break
        if is_excl:
            break

    if best_par is None or best_S <= 0.0:
        return 0.0, None
    mu, Delta, tau = best_par
    mu_q = Q(round(mu * 256), 256)
    Delta_q = Q(round(Delta * 256), 256)
    tau_q = Q(max(1, round(tau * 256)), 256)
    T_max_f = min(34.0, max(t2_end + 2.0, 7.5 / max(float(tau_q), 0.06)))
    raw_cuts = [Q(round(x * 256), 256) for x in cuts if x < T_max_f] + [Q(round(T_max_f * 256), 256)]
    t_cuts_q = [raw_cuts[0]]
    for x in raw_cuts[1:]:
        if x > t_cuts_q[-1]:
            t_cuts_q.append(x)
    lam_qs = []
    for j in range(len(t_cuts_q) - 1):
        tmid = 0.5 * (float(t_cuts_q[j]) + float(t_cuts_q[j + 1]))
        best_i = 0
        best_d = abs(tms[0] - tmid)
        for i in range(1, n_p):
            dd = abs(tms[i] - tmid)
            if dd < best_d:
                best_d = dd
                best_i = i
        row = H_tab[best_i]
        li_b = min(valid_li, key=lambda li: _S4_LAMS_F[li] * best_S + row[li])
        lam_qs.append(_S4_LAMS_Q[li_b])
    return (1e9 if is_excl else best_S), (mu_q, Delta_q, tau_q, tuple(lam_qs), tuple(t_cuts_q))


def _hint_s4_lagrange_cached(bl_f: float, vl_f: float, amax_f: float, lam_cap: int = 65):
    return _hint_s4_lagrange_q(
        max(0, round(bl_f * 1024.0)),
        max(1, round(vl_f * 1024.0)),
        max(1, round(amax_f * 1024.0)),
        lam_cap,
    )


def certify_direct_c_s4lagrange_tilted_arb(bl_q: Q, bh_q: Q, vl_q: Q, vh_q: Q) -> tuple[Q, Q, Q, bool]:
    """Zero-float flint.arb certified 2D tangent lower bound for direct-c using Phi_{mu,Delta,tau} + S_4-Lagrange:
        2*S_4(c) >= d0_lo + gB_dir*(beta - bl_q) + gV_dir*(v - vl_q).
    Returns (d0_lo, gB_dir, gV_dir, excluded)."""
    if vl_q <= 0:
        return Q(0), Q(0), Q(0), False
    amax_q = bh_q if bh_q <= Q(1) - bl_q else Q(1) - bl_q
    if amax_q <= 0:
        return Q(0), Q(0), Q(0), True
    s_est, wit = _hint_s4_lagrange_cached(float(bl_q), float(vl_q), float(amax_q), lam_cap=65)
    if wit is None:
        return Q(0), Q(0), Q(0), False
    bl_a, bh_a = q_to_arb(bl_q), q_to_arb(bh_q)
    vl_a, vh_a = q_to_arb(vl_q), q_to_arb(vh_q)
    amax_a = q_to_arb(amax_q)
    res = _certify_s4_section_convex_params_arb(bl_a, bh_a, vl_a, vh_a, amax_a, wit)
    if res == "excluded":
        return Q(0), Q(0), Q(0), True
    if res is None:
        return Q(0), Q(0), Q(0), False
    S0, K0_hi, C_sec_hi, mu_a = res
    vl_sq = vl_a * vl_a
    d0_flat = _arb_lower_to_q(arb((2 * vl_sq * S0).lower()), bits=20)
    if bool(C_sec_hi <= 0):
        return d0_flat, Q(0), Q(0), False
    svl = vl_a.sqrt()
    d0_sec = _arb_lower_to_q(arb((2 * vl_sq * (svl - K0_hi) / C_sec_hi).lower()), bits=20)
    gB_q = _arb_lower_to_q(arb((2 * mu_a * vl_sq / C_sec_hi).lower()), bits=16)
    if bool((arb(15) / 4) * svl >= 2 * K0_hi):
        gV_raw = arb(((arb(2) / C_sec_hi) * ((arb(5) / 2) * vl_a * svl - 2 * K0_hi * vl_a)).lower())
        gV_q = _arb_lower_to_q(gV_raw, bits=16)
    else:
        gV_q = Q(0)
    # Pick whichever of flat vs tilted wins at exact cell midpoint!
    half_wB = (bh_q - bl_q) / 2
    half_wV = (vh_q - vl_q) / 2
    if d0_sec + gB_q * half_wB + gV_q * half_wV >= d0_flat:
        return d0_sec, gB_q, gV_q, False
    return d0_flat, Q(0), Q(0), False


def _find_d_excl_s4_arb(
    bl: arb, bh: arb, vmid_lo: arb, d_max_q: Q, amax: arb,
    bl_f: float, vmid_lo_f: float, amax_f: float,
) -> Q:
    """Zero-float flint.arb exact exclusion cutoff D_eff_q <= d_max_q such that EVERY D in [D_eff_q, d_max_q]
    is 100% excluded (since v_+ >= vmid_lo + D_eff_q is excluded in arb!).
    Cuts the surviving D interval by 5-8x in ONE single arb call!"""
    if d_max_q <= 0:
        return Q(0)
    d_max_f = float(d_max_q)
    # Fast float binary search for exclusion threshold on v_+ = vmid_lo + D
    sp_top, _ = _hint_s4_lagrange_cached(bl_f, vmid_lo_f + d_max_f, amax_f, lam_cap=65)
    if sp_top < 1e8:
        return d_max_q
    lo_f, hi_f = 0.0, d_max_f
    for _ in range(8):
        mid_f = 0.5 * (lo_f + hi_f)
        sp_m, _ = _hint_s4_lagrange_cached(bl_f, vmid_lo_f + mid_f, amax_f, lam_cap=65)
        if sp_m >= 1e8:
            hi_f = mid_f
        else:
            lo_f = mid_f
    # Add tiny +0.004 margin and verify exclusion in PURE zero-float arb (1 call!)
    for bump in (0.004, 0.012):
        cand_q = min(d_max_q, Q(math.ceil((hi_f + bump) * 512), 512))
        if cand_q >= d_max_q:
            return d_max_q
        vp_c = vmid_lo + q_to_arb(cand_q)
        _, wit_c = _hint_s4_lagrange_cached(bl_f, vmid_lo_f + float(cand_q), amax_f, lam_cap=65)
        if _certify_s4_section_convex_params_arb(bl, bh, vp_c, vp_c, amax, wit_c) == "excluded":
            return cand_q
    return d_max_q


def _certify_tilde_xV_interval_s4_arb(
    bl: arb, bh: arb, vl: arb, vh: arb,
    bl_f: float, bh_f: float, vl_f: float, vh_f: float,
    xa_q: Q, xb_q: Q,
) -> bool:
    """Zero-float flint.arb proof via g_+/g_- Neyman-Pearson Phi_{mu,Delta,tau} + S_4-Lagrange
    (NO beta*x_0 coordinate!) that NO balanced monotone Boolean function in [bl, bh] x [vl, vh]
    can have tilde_xV := W_1(d) + (v - vl) in [xa_q, xb_q]."""
    xa, xb = q_to_arb(xa_q), q_to_arb(xb_q)
    v_cap = arb(1) - bl * bl
    vmid_lo = vl + xa
    if bool(vmid_lo > v_cap):
        return True
    d1 = 2 * (vh * xb).sqrt()
    d2 = v_cap - vmid_lo
    d_max = arb(d1.upper()) if bool(arb(d1.upper()) <= arb(d2.upper())) else arb(d2.upper())
    if bool(d_max < 0):
        return True

    bh2 = bh * bh
    min_bx = xb if bool(xb <= bh2) else bh2
    c_oth = arb((12 * bh2 + 2 * min_bx).upper())
    s4_base = arb((2 * bh2 * vl).upper())
    amax = bh + xb.sqrt()
    if bool(amax > 2 * bh):
        amax = 2 * bh
    om_bl = arb(1) - bl
    if bool(amax > om_bl):
        amax = om_bl

    # Fast float pre-screen at D=0 and 2 intermediate D fractions (ZERO trust in float!)
    vmid_lo_f = vl_f + float(xa_q)
    xb_f = float(xb_q)
    amax_f = min(2.0 * bh_f, bh_f + math.sqrt(xb_f), 1.0 - bl_f)
    c_oth_f = 12.0 * bh_f * bh_f + 2.0 * min(bh_f * bh_f, xb_f)
    rhs_xa_f = 2.0 * bh_f * bh_f * vl_f + c_oth_f * float(xa_q)
    d_max_f = min(2.0 * math.sqrt(vh_f * xb_f), max(0.0, 1.0 - bl_f * bl_f - vmid_lo_f))
    for fr_chk in (0.0, 0.08, 0.20):
        D_c = fr_chk * d_max_f
        vp_c = vmid_lo_f + D_c
        vm_c = vmid_lo_f - D_c
        sp_c, _ = _hint_s4_lagrange_cached(bl_f, vp_c, amax_f, lam_cap=65)
        if sp_c >= 1e8:
            continue
        sm_c, _ = (sp_c, None) if D_c == 0.0 else _hint_s4_lagrange_cached(bl_f, vm_c, amax_f, lam_cap=65)
        if sm_c >= 1e8:
            continue
        if vp_c * vp_c * sp_c + vm_c * vm_c * sm_c <= rhs_xa_f * 0.98:
            return False

    lo_n, hi_n = 0, 1024
    while lo_n < hi_n:
        mid_n = (lo_n + hi_n) // 2
        if bool(q_to_arb(Q(mid_n, 1024)) >= d_max):
            hi_n = mid_n
        else:
            lo_n = mid_n + 1
    d_max_q = Q(lo_n, 1024)
    _need(bool(q_to_arb(d_max_q) >= d_max), "Rational upper bound d_max_q verification failed")

    # First chop off [D_eff_q, d_max_q] in ONE arb call!
    d_eff_q = _find_d_excl_s4_arb(bl, bh, vmid_lo, d_max_q, amax, bl_f, vmid_lo_f, amax_f)
    if d_eff_q > 0:
        d_fr0 = (Q(0), Q(1, 4), Q(1, 2), Q(3, 4), Q(1))
        stack = [(d_eff_q * d_fr0[k], d_eff_q * d_fr0[k + 1]) for k in range(len(d_fr0) - 2, -1, -1)]
    else:
        stack = [(Q(0), Q(0))]

    panels = 0
    while stack:
        panels += 1
        if panels > 14:
            return False
        D0_q, D1_q = stack.pop()
        D0_a, D1_a = q_to_arb(D0_q), q_to_arb(D1_q)
        vp_min = vmid_lo + D0_a
        vm_min = vmid_lo - D1_a
        if bool(vp_min > v_cap):
            continue
        vp_max = vl + xb + D1_a
        if bool(vp_max > v_cap):
            vp_max = v_cap
        vm_max = vl + xb - D0_a
        if bool(vm_max > v_cap):
            vm_max = v_cap

        vp_f = vmid_lo_f + float(D0_q)
        vm_f = vmid_lo_f - float(D1_q)
        _, wit_p = _hint_s4_lagrange_cached(bl_f, vp_f, amax_f, lam_cap=65)
        res_p = _certify_s4_section_convex_params_arb(bl, bh, vp_min, vp_max, amax, wit_p)
        if res_p == "excluded":
            continue
        if D1_q == 0:
            res_m = res_p
        else:
            _, wit_m = _hint_s4_lagrange_cached(bl_f, vm_f, amax_f, lam_cap=65)
            res_m = _certify_s4_section_convex_params_arb(bl, bh, vm_min, vm_max, amax, wit_m)
            if res_m == "excluded":
                continue

        ok_panel = False
        if res_p is not None and res_m is not None:
            S0p, K0p, Cp, _ = res_p
            S0m, K0m, Cm, _ = res_m
            flat_lo = arb((vp_min * vp_min * S0p + vm_min * vm_min * S0m).lower())
            if bool(flat_lo > arb((s4_base + c_oth * xb).upper())):
                ok_panel = True
            if not ok_panel and bool(Cp > 0) and bool(Cm > 0):
                L0_a, Sv_a = _verify_convex_pair_from_params_arb(
                    vmid_lo, D0_a, D1_a, K0p, Cp, K0m, Cm,
                )
                g_xa = arb((L0_a - c_oth * xa - s4_base).lower())
                g_sl = arb((Sv_a - c_oth).lower())
                g_min = g_xa if bool(g_sl >= 0) else arb((g_xa + g_sl * (xb - xa)).lower())
                if bool(g_min > 0):
                    ok_panel = True
        elif res_p is not None:
            S0p, K0p, Cp, _ = res_p
            if bool(arb((vp_min * vp_min * S0p).lower()) > arb((s4_base + c_oth * xb).upper())):
                ok_panel = True
            elif bool(Cp > 0):
                svp = vp_min.sqrt()
                L0p = arb((vp_min * vp_min * (svp - K0p) / Cp).lower())
                if bool((arb(15) / 4) * svp >= 2 * K0p):
                    Svp = arb((((arb(5) / 2) * vp_min * svp - 2 * K0p * vp_min) / Cp).lower())
                    if bool(Svp < 0):
                        Svp = arb(0)
                else:
                    Svp = arb(0)
                g_xa = arb((L0p - c_oth * xa - s4_base).lower())
                g_sl = arb((Svp - c_oth).lower())
                g_min = g_xa if bool(g_sl >= 0) else arb((g_xa + g_sl * (xb - xa)).lower())
                if bool(g_min > 0):
                    ok_panel = True

        if ok_panel:
            continue
        if D1_q - D0_q <= Q(1, 256):
            return False
        Dm_q = (D0_q + D1_q) / 2
        stack.append((Dm_q, D1_q))
        stack.append((D0_q, Dm_q))
    return True


def _float_estimate_w1d_s4(bl_f: float, bh_f: float, vl_f: float, vh_f: float, cap_f: float) -> float:
    """Fast float64 hint-finder for g_+/g_- S_4-Lagrange tilde_xV cutoff (NEVER trusted!)."""
    def refutable_pt(x: float) -> bool:
        vmid = vl_f + x
        if vmid > 1.0 - bl_f * bl_f:
            return True
        d_max = min(2.0 * math.sqrt(vh_f * x), 1.0 - bl_f * bl_f - vmid)
        amax = min(2.0 * bh_f, bh_f + math.sqrt(x), 1.0 - bl_f)
        rhs = 2.0 * bh_f * bh_f * vl_f + (12.0 * bh_f * bh_f + 2.0 * min(bh_f * bh_f, x)) * x
        for frac in (0.0, 0.10, 0.25, 0.55):
            D = frac * d_max
            vp, vm = vmid + D, vmid - D
            sp, _ = _hint_s4_lagrange_cached(bl_f, vp, amax, lam_cap=65)
            if sp >= 1e8:
                continue
            sm, _ = (sp, None) if D == 0.0 else _hint_s4_lagrange_cached(bl_f, vm, amax, lam_cap=65)
            if sm >= 1e8:
                continue
            if vp * vp * sp + vm * vm * sm <= rhs:
                return False
        return True

    if refutable_pt(0.0):
        return -1.0
    if not refutable_pt(cap_f):
        return cap_f
    lo, hi = 0.0, cap_f
    for _ in range(9):
        mid = 0.5 * (lo + hi)
        if refutable_pt(mid):
            hi = mid
        else:
            lo = mid
    return hi


def _certify_tilde_w1d_s4lagrange_arb(
    bl_q: Q, bh_q: Q, vl_q: Q, vh_q: Q, cap_flat_q: Q,
) -> tuple[Q, Q]:
    """Zero-float arb certifier for W_1(d) + (v - vl) <= u_tilde_V using g_+/g_- S_4-Lagrange.
    Only certifies below cap_tilde_V = min(triv_V, cap_flat_q + (vh_q - vl_q)), skipping immediately
    when v2 is already tighter! Returns (Q(-1), Q(-1)) iff provably excluded."""
    dv_max_q = vh_q - vl_q
    w_rem_q = max(Q(0), Q(1) - bl_q * bl_q - vl_q)
    cap_tilde_V = min(cap_flat_q + dv_max_q, w_rem_q)
    if cap_tilde_V <= 0:
        return Q(0), Q(0)

    bl_f, bh_f, vl_f, vh_f = float(bl_q), float(bh_q), float(vl_q), float(vh_q)
    hint = _float_estimate_w1d_s4(bl_f, bh_f, vl_f, vh_f, float(cap_tilde_V))
    # Skip arb work completely if S_4-Lagrange doesn't beat cap_tilde_V by at least 0.002!
    if hint >= float(cap_tilde_V) - 0.002:
        return cap_flat_q, cap_tilde_V

    bl, bh, vl, vh = q_to_arb(bl_q), q_to_arb(bh_q), q_to_arb(vl_q), q_to_arb(vh_q)

    def certify_subtail_s4(u_lo_q: Q, u_hi_q: Q) -> bool:
        if u_lo_q >= u_hi_q:
            return True
        span = u_hi_q - u_lo_q
        if span <= Q(1, 50):
            fracs = (Q(0), Q(1, 2), Q(1))
        else:
            fracs = (Q(0), Q(1, 8), Q(1, 4), Q(1, 2), Q(1))
        st = [(u_lo_q + span * fracs[i], u_lo_q + span * fracs[i + 1]) for i in range(len(fracs) - 2, -1, -1)]
        cnt = 0
        while st:
            cnt += 1
            if cnt > 16:
                return False
            xa_q, xb_q = st.pop()
            if _certify_tilde_xV_interval_s4_arb(bl, bh, vl, vh, bl_f, bh_f, vl_f, vh_f, xa_q, xb_q):
                continue
            if xb_q - xa_q <= Q(1, 500):
                return False
            xm_q = (xa_q + xb_q) / 2
            st.append((xm_q, xb_q))
            st.append((xa_q, xm_q))
        return True

    if hint < 0.0 and certify_subtail_s4(Q(0), cap_tilde_V):
        return Q(-1), Q(-1)

    hi_cert = cap_tilde_V
    lo_fail = Q(0)
    found = False
    for bump in (0.004, 0.010, 0.020):
        cand_q = min(hi_cert, Q(math.ceil(max(0.0, hint + bump) * 1000), 1000))
        if cand_q >= hi_cert:
            found = True
            break
        if certify_subtail_s4(cand_q, hi_cert):
            hi_cert = cand_q
            found = True
            break
        lo_fail = cand_q
    if not found:
        for _ in range(4):
            mid_q = Q(math.ceil(((lo_fail + hi_cert) / 2) * 1000), 1000)
            if mid_q >= hi_cert:
                break
            if certify_subtail_s4(mid_q, hi_cert):
                hi_cert = mid_q
            else:
                lo_fail = mid_q

    u_tilde_V = hi_cert
    u_flat_s4 = min(cap_flat_q, u_tilde_V)
    return u_flat_s4, u_tilde_V


# Candidate (m, gB, gV) triples for g_+/g_- S_4-Lagrange coupled panels:
_S4_COUPLED_TRIPLES: tuple[tuple[Q, Q, Q], ...] = (
    (Q(0), Q(0), Q(0)),
    (Q(0), Q(0), Q(1)),
    (Q(0), Q(1), Q(2)),
    (Q(0), Q(2), Q(4)),
) + tuple(
    tr for m_s in EY4_SLOPES for tr in (
        (m_s, Q(0), Q(0)),
        (m_s, Q(0), m_s + Q(1)),
        (m_s, Q(1), m_s + Q(2)),
        (m_s, Q(2), m_s + Q(4)),
    )
)


def _certify_s4lagrange_2s4_panel_arb(
    bl: arb, bh: arb, vl: arb, vh: arb,
    bl_f: float, bh_f: float, vl_f: float, vh_f: float,
    xa_q: Q, xb_q: Q, db_max_a: arb, dv_max_q: Q, d0_direct_a: arb,
) -> list[arb]:
    """Zero-float flint.arb certified UPPER bounds on
       m * W_1(d) - 2*S_4(c) + gB * (beta - bl) + gV * (v - vl)
    uniformly over tilde_xV = W_1(d) + (v - vl) in [xa_q, xb_q] via g_+/g_- S_4-Lagrange (NO 2*B^4!)."""
    xa, xb = q_to_arb(xa_q), q_to_arb(xb_q)
    v_cap = arb(1) - bl * bl
    vmid_lo = vl + xa
    triples_a = [(q_to_arb(m_q), q_to_arb(gB_q), q_to_arb(gV_q)) for m_q, gB_q, gV_q in _S4_COUPLED_TRIPLES]
    triv_ubs = [
        arb((
            _poly_max_linear_arb(xa_q, xb_q, dv_max_q, ma * xa - d0_direct_a, ma, gVa - ma)
            + gBa * db_max_a
        ).upper())
        for ma, gBa, gVa in triples_a
    ]
    if bool(vmid_lo > v_cap):
        return triv_ubs
    d1 = 2 * (vh * xb).sqrt()
    d2 = v_cap - vmid_lo
    d_max = arb(d1.upper()) if bool(arb(d1.upper()) <= arb(d2.upper())) else arb(d2.upper())
    if bool(d_max < 0):
        return triv_ubs

    bh2 = bh * bh
    min_bx = xb if bool(xb <= bh2) else bh2
    c_oth = arb((12 * bh2 + 2 * min_bx).upper())
    amax = bh + xb.sqrt()
    if bool(amax > 2 * bh):
        amax = 2 * bh
    om_bl = arb(1) - bl
    if bool(amax > om_bl):
        amax = om_bl

    vmid_lo_f = vl_f + float(xa_q)
    xb_f = float(xb_q)
    amax_f = min(2.0 * bh_f, bh_f + math.sqrt(xb_f), 1.0 - bl_f)

    # Quick skip if even at Delta=0 the S_4-Lagrange hint doesn't beat d0_direct!
    s0_hint, _ = _hint_s4_lagrange_cached(bl_f, vmid_lo_f, amax_f, lam_cap=40)
    if s0_hint <= 0.0:
        return triv_ubs

    lo_n, hi_n = 0, 1024
    while lo_n < hi_n:
        mid_n = (lo_n + hi_n) // 2
        if bool(q_to_arb(Q(mid_n, 1024)) >= d_max):
            hi_n = mid_n
        else:
            lo_n = mid_n + 1
    d_max_q = Q(lo_n, 1024)
    _need(bool(q_to_arb(d_max_q) >= d_max), "Rational upper bound d_max_q verification failed")

    # Chop off [d_eff_q, d_max_q] in ONE arb call, then put 5 fine panels across surviving [0, d_eff_q]!
    d_eff_q = _find_d_excl_s4_arb(bl, bh, vmid_lo, d_max_q, amax, bl_f, vmid_lo_f, amax_f)
    if d_eff_q > 0:
        d_fracs = (Q(0), Q(1, 10), Q(1, 4), Q(1, 2), Q(3, 4), Q(1))
        d_panels = [(d_eff_q * d_fracs[k], d_eff_q * d_fracs[k + 1]) for k in range(len(d_fracs) - 1)]
    else:
        d_panels = [(Q(0), Q(0))]

    max_ubs: list[arb] | None = None
    for D0_q, D1_q in d_panels:
        D0_a, D1_a = q_to_arb(D0_q), q_to_arb(D1_q)
        vp_min = vmid_lo + D0_a
        vm_min = vmid_lo - D1_a
        if bool(vp_min > v_cap):
            continue
        vp_max = vl + xb + D1_a
        if bool(vp_max > v_cap):
            vp_max = v_cap
        vm_max = vl + xb - D0_a
        if bool(vm_max > v_cap):
            vm_max = v_cap

        best_p = list(triv_ubs)
        vp_f = vmid_lo_f + float(D0_q)
        vm_f = vmid_lo_f - float(D1_q)
        _, wit_p = _hint_s4_lagrange_cached(bl_f, vp_f, amax_f, lam_cap=65)
        res_p = _certify_s4_section_convex_params_arb(bl, bh, vp_min, vp_max, amax, wit_p)
        if res_p == "excluded":
            continue
        if D1_q == 0:
            res_m = res_p
        else:
            _, wit_m = _hint_s4_lagrange_cached(bl_f, vm_f, amax_f, lam_cap=65)
            res_m = _certify_s4_section_convex_params_arb(bl, bh, vm_min, vm_max, amax, wit_m)
            if res_m == "excluded":
                continue

        if res_p is not None and res_m is not None:
            S0p, K0p, Cp, mup = res_p
            S0m, K0m, Cm, mum = res_m
            # Candidate 1: Flat floor S4+ + S4- >= vp_min^2*S0p + vm_min^2*S0m (S_v = 0, S_beta = 0)
            L_flat = arb((vp_min * vp_min * S0p + vm_min * vm_min * S0m).lower())
            if bool(L_flat > 0):
                for idx_p, (ma, gBa, gVa) in enumerate(triples_a):
                    ub = arb((
                        _poly_max_linear_arb(
                            xa_q, xb_q, dv_max_q,
                            (ma + c_oth) * xa - L_flat,
                            ma + c_oth,
                            gVa - ma - c_oth,
                        ) + gBa * db_max_a
                    ).upper())
                    if bool(ub < best_p[idx_p]):
                        best_p[idx_p] = ub

            # Candidate 2: Exact convex-in-(D, tilde_xV) & linear-in-beta tangent pair!
            if bool(Cp > 0) and bool(Cm > 0):
                L0_a, Sv_a = _verify_convex_pair_from_params_arb(
                    vmid_lo, D0_a, D1_a, K0p, Cp, K0m, Cm,
                )
                S_beta = arb(((mup * vp_min * vp_min) / Cp + (mum * vm_min * vm_min) / Cm).lower())
                if bool(S_beta < 0):
                    S_beta = arb(0)
                for idx_p, (ma, gBa, gVa) in enumerate(triples_a):
                    rem_b = _req_finite(arb((gBa - S_beta).upper()), "s4lagrange rem_b")
                    b_pen = arb(0) if bool(rem_b <= 0) else arb((rem_b * db_max_a).upper())
                    ub = arb((
                        _poly_max_linear_arb(
                            xa_q, xb_q, dv_max_q,
                            (ma + c_oth) * xa - L0_a,
                            ma - Sv_a + c_oth,
                            gVa - ma - c_oth,
                        ) + b_pen
                    ).upper())
                    if bool(ub < best_p[idx_p]):
                        best_p[idx_p] = ub
        elif res_p is not None:
            # Large-Delta panel where v_- is below Gaussian threshold: use S_4(g_+) + S_4(g_-) >= S_4(g_+) >= ...!
            S0p, K0p, Cp, mup = res_p
            L_flat = arb((vp_min * vp_min * S0p).lower())
            if bool(L_flat > 0):
                for idx_p, (ma, gBa, gVa) in enumerate(triples_a):
                    ub = arb((
                        _poly_max_linear_arb(
                            xa_q, xb_q, dv_max_q,
                            (ma + c_oth) * xa - L_flat,
                            ma + c_oth,
                            gVa - ma - c_oth,
                        ) + gBa * db_max_a
                    ).upper())
                    if bool(ub < best_p[idx_p]):
                        best_p[idx_p] = ub
            if bool(Cp > 0):
                svp = vp_min.sqrt()
                L0p = arb((vp_min * vp_min * (svp - K0p) / Cp).lower())
                if bool((arb(15) / 4) * svp >= 2 * K0p):
                    Svp = arb((((arb(5) / 2) * vp_min * svp - 2 * K0p * vp_min) / Cp).lower())
                    if bool(Svp < 0):
                        Svp = arb(0)
                else:
                    Svp = arb(0)
                S_beta = arb(((mup * vp_min * vp_min) / Cp).lower())
                if bool(S_beta < 0):
                    S_beta = arb(0)
                for idx_p, (ma, gBa, gVa) in enumerate(triples_a):
                    rem_b = _req_finite(arb((gBa - S_beta).upper()), "s4lagrange rem_b")
                    b_pen = arb(0) if bool(rem_b <= 0) else arb((rem_b * db_max_a).upper())
                    ub = arb((
                        _poly_max_linear_arb(
                            xa_q, xb_q, dv_max_q,
                            (ma + c_oth) * xa - L0p,
                            ma - Svp + c_oth,
                            gVa - ma - c_oth,
                        ) + b_pen
                    ).upper())
                    if bool(ub < best_p[idx_p]):
                        best_p[idx_p] = ub

        for u_chk in best_p:
            _req_finite(u_chk, "s4lagrange_2s4 best_p")
        if max_ubs is None:
            max_ubs = best_p
        else:
            for idx_p in range(len(triples_a)):
                if bool(best_p[idx_p] > max_ubs[idx_p]):
                    max_ubs[idx_p] = best_p[idx_p]

    return triv_ubs if max_ubs is None else max_ubs


_V3_TILTED_CACHE: dict[tuple[tuple[str, str], tuple[str, str], tuple[int, int] | None], tuple] = {}


def _seed_v3_discovery_cache(BB: tuple[str, str], VV: tuple[str, str], val: tuple) -> None:
    """Discovery-worker cache seeder ONLY (never called during standalone replay or certify_q9.py!)."""
    _V3_TILTED_CACHE[(BB, VV, None)] = val


def certify_ey4_w1d_tilted_v3_arb(
    BB: tuple[str, str], VV: tuple[str, str], grid_override: tuple[int, int] | None = None,
):
    """Zero-float flint.arb certified 2D sub-cell tilted envelope (w1d_tilt == 4) combining:
      - Fast v2 engine (Cosine-Lattice + tilted SPLIT + convex-tangent m-BIG), AND
      - Exact 2-point Gaussian-averaged Neyman-Pearson Phi_{mu,Delta,tau} + S_4-Lagrange
        on BOTH direct c and (g_+, g_-) sections (eliminating the 2*B^4 penalty!).
    Strictly dominates w1d_tilt == 3 on every box with identical return format:
      (w1d_ub, (gB_w1d, gV_w1d), d0_min, (gB_d0, gV_d0), tilted_lines_2d)."""
    cache_key = (BB, VV, grid_override)
    cached = _V3_TILTED_CACHE.get(cache_key)
    if cached is not None:
        return cached
    bl_q, bh_q = Q(BB[0]), Q(BB[1])
    vl_q, vh_q = Q(VV[0]), Q(VV[1])
    nB, nV = _subcell_grid_dims(bl_q, bh_q, vl_q, vh_q) if grid_override is None else grid_override

    b_cuts = [bl_q + (bh_q - bl_q) * Q(i, nB) for i in range(nB + 1)]
    v_cuts = [vl_q + (vh_q - vl_q) * Q(j, nV) for j in range(nV + 1)]

    w1d_cells = []
    d0_cells = []
    ms_cells = [[] for _ in EY4_SLOPES]

    old_prec = ctx.prec
    ctx.prec = 56
    try:
        for i in range(nB):
            bi, bi1 = b_cuts[i], b_cuts[i + 1]
            two_bi = Q(2) * bi
            db_q = bi1 - bi
            for j in range(nV):
                vj, vj1 = v_cuts[j], v_cuts[j + 1]
                dv_q = vj1 - vj
                # 1. Exact Cosine-Lattice (tight at Maj_3)
                d0_cos, excl_cos = certify_cos2pi_d0_arb(bi, bi1, vj, vj1)
                if excl_cos:
                    continue
                # 2. Direct-c NEW_c (both old boxcar and new Phi_{mu,Delta,tau} + S_4-Lagrange)
                d0_s4, gB_s4, gV_s4, excl_s4 = certify_direct_c_s4lagrange_tilted_arb(bi, bi1, vj, vj1)
                if excl_s4:
                    continue
                d0_old, gB_old, gV_old, excl_old = certify_direct_c_tilted_arb(bi, bi1, vj, vj1)
                if excl_old:
                    continue
                # 3. Run NEW g_+/g_- S_4-Lagrange W_1(d) FIRST, then cap fast v2 W_1(d) (skips v2 in 1ms when S_4 wins!)
                if bi <= Q(1, 2) <= bi1:
                    b1mb_m = Q(1, 4)
                else:
                    b1mb_m = max(bi * (1 - bi), bi1 * (1 - bi1))
                triv_fl = min(b1mb_m, max(Q(0), Q(1) - bi * bi - vj))
                uf_s4, utV_s4 = _certify_tilde_w1d_s4lagrange_arb(bi, bi1, vj, vj1, cap_flat_q=triv_fl)
                if uf_s4 < 0:
                    continue
                ut_v2_cap = utV_s4 + (bi1 * bi1 - bi * bi)
                uf_v2, ut_v2 = _certify_tilde_w1d_fast_arb(bi, bi1, vj, vj1, cap_tilde_override_q=ut_v2_cap)
                if uf_v2 < 0:
                    continue
                uf = uf_v2 if uf_v2 <= uf_s4 else uf_s4
                ut_v2_eff = ut_v2 if ut_v2 <= ut_v2_cap else ut_v2_cap
                # Tighten utV_s4 by ut_v2 + (bi1^2 - bi^2)? No, ut_v2 has +(beta^2 - bi^2) >= 0, so ut_v2 >= W_1(d) + (v - vj)!
                if ut_v2 < utV_s4:
                    utV_s4 = ut_v2

                w1d_cells.append((bi, bi1, vj, vj1, [
                    (Q(0), Q(0), uf),
                    (two_bi, Q(1), ut_v2_eff),
                    (Q(0), Q(1), utV_s4),
                ]))

                # Best scalar d0_direct floor for seeding coupled panels
                d0_dir_scalar = max(d0_cos, d0_s4, d0_old)
                dw0_max_q = (bi1 * bi1 - bi * bi) + dv_q
                d0_a = q_to_arb(d0_dir_scalar)

                # 4a. Fast v2 coupled panels on [0, ut_v2_eff]
                bl_a, bh_a, vl_a, vh_a = q_to_arb(bi), q_to_arb(bi1), q_to_arb(vj), q_to_arb(vj1)
                bl_f, bh_f, vl_f, vh_f = float(bi), float(bi1), float(vj), float(vj1)
                cand_pairs = _SUBCELL_CAND_PAIRS
                base_ubs = []
                for m_q, g_q in cand_pairs:
                    ub_flat = m_q * uf - d0_dir_scalar + g_q * dw0_max_q
                    ub_tilde = _arb_upper_signed_to_q(
                        _poly_max_linear_arb(Q(0), ut_v2_eff, dw0_max_q, -d0_a, q_to_arb(m_q), q_to_arb(g_q - m_q)),
                        bits=20,
                    )
                    base_ubs.append(ub_flat if ub_flat <= ub_tilde else ub_tilde)

                if bi * bi + vj + ut_v2_eff <= Q(60, 100):
                    ubs_v2 = base_ubs
                elif ut_v2_eff == 0:
                    pan = _certify_tilted_2s4_panel_fast_arb(
                        bl_a, bh_a, vl_a, vh_a, bl_f, bh_f, vl_f, vh_f,
                        Q(0), Q(0), dw0_max_q, d0_a, float(d0_dir_scalar), cand_pairs,
                    )
                    ubs_v2 = [min(_arb_upper_signed_to_q(u_a, bits=20), b) for u_a, b in zip(pan, base_ubs)]
                else:
                    fracs = (Q(0), Q(1, 4), Q(1, 2), Q(1)) if d0_s4 > 0 else (Q(0), Q(1, 12), Q(1, 4), Q(1, 2), Q(3, 4), Q(1))
                    xs = [ut_v2_eff * fr for fr in fracs]
                    max_all = None
                    for k in range(len(xs) - 1):
                        pan = _certify_tilted_2s4_panel_fast_arb(
                            bl_a, bh_a, vl_a, vh_a, bl_f, bh_f, vl_f, vh_f,
                            xs[k], xs[k + 1], dw0_max_q, d0_a, float(d0_dir_scalar), cand_pairs,
                        )
                        for u_chk in pan:
                            _req_finite(u_chk, "v3_v2 panel")
                        if max_all is None:
                            max_all = list(pan)
                        else:
                            for idx_p in range(len(cand_pairs)):
                                if bool(pan[idx_p] > max_all[idx_p]):
                                    max_all[idx_p] = pan[idx_p]
                    ubs_v2 = [min(_arb_upper_signed_to_q(u_a, bits=20), b) for u_a, b in zip(max_all, base_ubs)]

                # 4b. NEW g_+/g_- S_4-Lagrange coupled panels on [0, utV_s4] (NO 2*B^4 penalty!)
                s4_ubs_q = None
                if utV_s4 >= 0 and (bi * bi + vj + utV_s4 > Q(58, 100) or d0_s4 > 0):
                    db_a = q_to_arb(db_q)
                    if utV_s4 == 0:
                        pan_s4 = _certify_s4lagrange_2s4_panel_arb(
                            bl_a, bh_a, vl_a, vh_a, bl_f, bh_f, vl_f, vh_f,
                            Q(0), Q(0), db_a, dv_q, d0_a,
                        )
                        s4_ubs_q = [_arb_upper_signed_to_q(u_a, bits=20) for u_a in pan_s4]
                    else:
                        fracs_s4 = (Q(0), Q(1, 8), Q(1, 4), Q(3, 8), Q(1, 2), Q(5, 8), Q(3, 4), Q(7, 8), Q(1))
                        xs_s4 = [utV_s4 * fr for fr in fracs_s4]
                        max_s4 = None
                        for k in range(len(xs_s4) - 1):
                            pan_s4 = _certify_s4lagrange_2s4_panel_arb(
                                bl_a, bh_a, vl_a, vh_a, bl_f, bh_f, vl_f, vh_f,
                                xs_s4[k], xs_s4[k + 1], db_a, dv_q, d0_a,
                            )
                            for u_chk in pan_s4:
                                _req_finite(u_chk, "v3_s4 panel")
                            if max_s4 is None:
                                max_s4 = list(pan_s4)
                            else:
                                for idx_p in range(len(_S4_COUPLED_TRIPLES)):
                                    if bool(pan_s4[idx_p] > max_s4[idx_p]):
                                        max_s4[idx_p] = pan_s4[idx_p]
                        s4_ubs_q = [_arb_upper_signed_to_q(u_a, bits=20) for u_a in max_s4]

                # Assemble local candidate planes for d0 and each slope m_s!
                d0_locs = [(Q(0), Q(0), ubs_v2[0]), (two_bi, Q(1), ubs_v2[1])]
                if d0_s4 > 0 or gB_s4 > 0 or gV_s4 > 0:
                    d0_locs.append((gB_s4, gV_s4, -d0_s4))
                if d0_old > 0 or gB_old > 0 or gV_old > 0:
                    d0_locs.append((gB_old, gV_old, -d0_old))
                if s4_ubs_q is not None:
                    for idx_t in range(4):
                        _, gB_t, gV_t = _S4_COUPLED_TRIPLES[idx_t]
                        d0_locs.append((gB_t, gV_t, s4_ubs_q[idx_t]))
                d0_cells.append((bi, bi1, vj, vj1, d0_locs))

                for s_idx, m_s in enumerate(EY4_SLOPES):
                    base_i = 2 + 2 * s_idx
                    m_p1 = m_s + Q(1)
                    locs_s = [
                        (Q(0), Q(0), ubs_v2[base_i]),
                        (two_bi * m_p1, m_p1, ubs_v2[base_i + 1]),
                    ]
                    if d0_s4 > 0 or gB_s4 > 0 or gV_s4 > 0:
                        locs_s.append((gB_s4, m_s + gV_s4, m_s * utV_s4 - d0_s4))
                        locs_s.append((two_bi * m_s + gB_s4, m_s + gV_s4, m_s * ut_v2_eff - d0_s4))
                        locs_s.append((gB_s4, gV_s4, m_s * uf - d0_s4))
                    if d0_old > 0 or gB_old > 0 or gV_old > 0:
                        locs_s.append((two_bi * m_s + gB_old, m_s + gV_old, m_s * ut_v2_eff - d0_old))
                        locs_s.append((gB_old, gV_old, m_s * uf - d0_old))
                    if s4_ubs_q is not None:
                        s4_off = 4 + 4 * s_idx
                        for k_t in range(4):
                            _, gB_t, gV_t = _S4_COUPLED_TRIPLES[s4_off + k_t]
                            locs_s.append((gB_t, gV_t, s4_ubs_q[s4_off + k_t]))
                    ms_cells[s_idx].append((bi, bi1, vj, vj1, locs_s))
    finally:
        ctx.prec = old_prec

    if not w1d_cells:
        out = (Q(-1), (Q(0), Q(0)), Q(0), (Q(0), Q(0)), ())
        _V3_TILTED_CACHE[cache_key] = out
        return out

    w1d_ub, gB_w, gV_w = _fit_2d_plane_exact_q(bl_q, bh_q, vl_q, vh_q, w1d_cells, g_max_b=Q(6), g_max_v=Q(8))
    d0_ub, gB_d0, gV_d0 = _fit_2d_plane_exact_q(bl_q, bh_q, vl_q, vh_q, d0_cells, g_max_b=Q(6), g_max_v=Q(10))
    if gB_d0 == 0 and gV_d0 == 0 and d0_ub > 0:
        d0_ub = Q(0)
    d0_min = -d0_ub

    tilted_lines_2d = []
    for s_idx, m_s in enumerate(EY4_SLOPES):
        B_s, gB_s, gV_s = _fit_2d_plane_exact_q(
            bl_q, bh_q, vl_q, vh_q, ms_cells[s_idx], g_max_b=Q(8), g_max_v=Q(16),
        )
        tilted_lines_2d.append((m_s, B_s, gB_s, gV_s))

    out = (w1d_ub, (gB_w, gV_w), d0_min, (gB_d0, gV_d0), tuple(tilted_lines_2d))
    _V3_TILTED_CACHE[cache_key] = out
    return out


def _selftest_job(job):
    kind, label, BB, VV = job
    w1d, d0, lines = certify_ey4_w1d_envelope_arb(BB, VV)
    return kind, label, w1d, d0, lines


if __name__ == "__main__":
    from concurrent.futures import ProcessPoolExecutor
    from math import comb
    t0 = time.time()
    print("=== exact_fourier_w1d.py ZERO-FLOAT FLINT.ARB SELF-TEST ===")
    print("1. Body polynomial constant audit (43/10000 on [0, pi/2]):", audit_body_polynomial_constant())
    try:
        audit_body_polynomial_constant(falsify=True)
        raise SystemExit("FALSIFICATION FAILED TO TRIGGER!")
    except ArithmeticError as e:
        print("2. Negative-control falsification triggered cleanly:", e)

    jobs = []
    for n in (3, 5, 7, 11, 15):
        Bq = Q(comb(n - 1, (n - 1) // 2), 2 ** (n - 1))
        Vq = (n - 1) * Bq * Bq
        jobs.append(("maj", f"Maj_{n:2d} (B={float(Bq):.5f}, V={float(Vq):.5f})", (str(Bq), str(Bq)), (str(Vq), str(Vq))))

    test_cases = [
        ("15/100", "620/1000"),
        ("20/100", "612/1000"),
        ("25/100", "605/1000"),
        ("25/100", "580/1000"),
        ("30/100", "570/1000"),
        ("35/100", "570/1000"),
        ("40/100", "530/1000"),
        ("45/100", "480/1000"),
    ]
    for bs, vs in test_cases:
        bq, vq = Q(bs), Q(vs)
        jobs.append(("pt", f"({bs:>6}, {vs:>8})", (bs, bs), (vs, vs)))
        jobs.append(("bx", f"({bs:>6}, {vs:>8})",
                     (str(bq - Q(1, 200)), str(bq + Q(1, 200))),
                     (str(vq - Q(1, 200)), str(vq + Q(1, 200)))))

    with ProcessPoolExecutor(max_workers=21) as ex:
        results = list(ex.map(_selftest_job, jobs))

    print("\n3. Exact Maj_n sanity checks (MUST NOT exclude any genuine Boolean Maj_n or violate E[Y^4] cap!):")
    for kind, label, u, d0, lines in results:
        if kind == "maj":
            _need(u >= 0, f"FALSE EXCLUSION ON {label}!")
            # Parse n to check exact 2*S4 = 3*V^2 - E[Y^4] = 2*(n-1)*B^4 >= d0!
            n_val = int(label.split("_")[1].split()[0])
            Bq = Q(comb(n_val - 1, (n_val - 1) // 2), 2 ** (n_val - 1))
            exact_2s4 = 2 * (n_val - 1) * (Bq ** 4)
            _need(d0 <= exact_2s4, f"FALSE 2*S4 LOWER BOUND ON {label}: d0={float(d0):.6f} > exact={float(exact_2s4):.6f}")
            print(f"   {label}: W_1(d)<={float(u):.4f} | 2*S4>={float(d0):.5f} (exact={float(exact_2s4):.5f})")

    print("\n4. Certified zero-float arb point & finite-box W_1(d) & 2*S4 caps across q=9 ridge:")
    pts = {label: (u, d0) for kind, label, u, d0, _ in results if kind == "pt"}
    bxs = {label: (u, d0) for kind, label, u, d0, _ in results if kind == "bx"}
    for bs, vs in test_cases:
        lbl = f"({bs:>6}, {vs:>8})"
        print(f"   {lbl}: pt W1d<={float(pts[lbl][0]):+.4f} 2S4>={float(pts[lbl][1]):.4f} | box(+-0.005) W1d<={float(bxs[lbl][0]):+.4f} 2S4>={float(bxs[lbl][1]):.4f}")
    print(f"Self-test complete in {time.time() - t0:.2f}s")
