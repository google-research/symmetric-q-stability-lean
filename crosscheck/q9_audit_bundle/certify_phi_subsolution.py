# Copyright 2026 Google LLC
# Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
"""Rigorous zero-float flint.arb certifier for the 2-point tensorization subsolution

    Phi_{r, r', c}(a, b) = c * Lambda_{r'}^{Gauss}(a, b) + (1 - c) * max(0, a + b - 1),
    c = c_sh * ((1 - r) / 4) / (arccos(r') / (2*pi)),   c_sh in (0, 1).

Components:
  1. Zero-float flint.arb enclosure of Phi^{-1}(p) (untrusted seed strictly verified
     via pure-arb monotonicity arb_Phi(x - eps) <= p <= arb_Phi(x + eps)).
  2. Rigorous Plackett quadrature for Lambda_{r'}^{Gauss}(a, b) using midpoint rule
     plus exact 2nd-derivative ball remainder (h^3 / 24) * g''([theta_k, theta_{k+1}]).
  3. Exact 4D (u_+, u_-, v_+, v_-) certifier combining:
       - Exact rational linear constraint propagation,
       - Factored F''_smooth > 0 filter (eliminating A/B/C cancellation),
       - 2nd-order Taylor + exact 4x4 arb Cholesky completing-the-square lower bound
         on the signed Hessian of Delta_r Phi_{r, r', c} (with exact convex
         subgradients of (1 - c) * Delta_r M_0 on Omega_+).
  4. Exact 5-point closed-form flint.arb Legendre upper bound U_{r, r', c}(tau; mu)
     certified as a rational upper bound Q.

Zero intermediate 53-bit float casts are used in any bound, comparison, or decision.
"""

from __future__ import annotations

if not __debug__:
    raise SystemExit("REFUSED: Phi subsolution certification requires nonoptimized Python (no -O)")

import math
import time
from fractions import Fraction as Q
from functools import lru_cache
from pathlib import Path
from flint import arb, ctx

BUNDLE_DIR = Path(__file__).resolve().parent

def _need(cond: bool, msg: str = "Verification check failed") -> None:
    if not cond:
        raise ArithmeticError(msg)


ctx.dps = 20
SQRT2 = arb(2).sqrt()
TWO_PI = 2 * arb.pi()
INV_SQRT2PI = TWO_PI.sqrt() ** (-1)
HALF = arb(1) / 2


def q_to_arb(q: Q) -> arb:
    return arb(q.numerator) / arb(q.denominator)


def arb_upper_to_q(x: arb, bits: int = 40) -> Q:
    """Strict rational upper bound on arb ball x (zero float, dyadic man_exp rounding)."""
    _need(x.is_finite(), f"Non-finite arb value in arb_upper_to_q: {x}")
    u = arb(x.upper())
    scale = 1 << bits
    y = u * arb(scale)
    m, e = y.ceil().mid().man_exp()
    mi, ei = int(m), int(e)
    n = (mi << ei) if ei >= 0 else ((mi >> (-ei)) + 1)
    while not bool(arb(n) / arb(scale) >= u):
        n += 1
    while bool(arb(n - 1) / arb(scale) >= u):
        n -= 1
    out = Q(n, scale)
    _need(bool(q_to_arb(out) >= u), "Rational upper bound verification failed")
    return out


def arb_Phi(x: arb) -> arb:
    return HALF * (-x / SQRT2).erfc()


def arb_phi(x: arb) -> arb:
    return INV_SQRT2PI * (-(x * x) / 2).exp()


def _untrusted_ppf_seed(p: float) -> float:
    """Fast untrusted Acklam rational seed for Phi^{-1}(p); ALWAYS strictly verified in pure arb."""
    if not (0.0 < p < 1.0):
        return 0.0
    a = (-3.969683028665376e+01, 2.209460984245205e+02, -2.759285104469687e+02,
         1.383577518672690e+02, -3.066479806614716e+01, 2.506628277459239e+00)
    b = (-5.447609879822406e+01, 1.615858368580409e+02, -1.556989798598866e+02,
         6.680131188771972e+01, -1.328068155288572e+01)
    c = (-7.784894002430293e-03, -3.223964580411365e-01, -2.400758277161838e+00,
         -2.549732539343734e+00, 4.374664141464968e+00, 2.938163982698783e+00)
    d = (7.784695709041462e-03, 3.224671290700398e-01, 2.445134137142996e+00, 3.754408661907416e+00)
    plow, phigh = 0.02425, 1.0 - 0.02425
    if p < plow:
        q = math.sqrt(-2.0 * math.log(p))
        return (((((c[0]*q+c[1])*q+c[2])*q+c[3])*q+c[4])*q+c[5]) / ((((d[0]*q+d[1])*q+d[2])*q+d[3])*q+1.0)
    if p <= phigh:
        q = p - 0.5
        r = q * q
        return (((((a[0]*r+a[1])*r+a[2])*r+a[3])*r+a[4])*r+a[5])*q / (((((b[0]*r+b[1])*r+b[2])*r+b[3])*r+b[4])*r+1.0)
    q = math.sqrt(-2.0 * math.log(1.0 - p))
    return -(((((c[0]*q+c[1])*q+c[2])*q+c[3])*q+c[4])*q+c[5]) / ((((d[0]*q+d[1])*q+d[2])*q+d[3])*q+1.0)


def _untrusted_ppf_seed_q(p: Q) -> float:
    """Fast untrusted Acklam/asymptotic seed for Phi^{-1}(p) with p in (0, 1/2]; never underflows."""
    if p <= 0:
        return -50.0
    if p >= Q(1, 2):
        return 0.0
    if p < Q(1, 10 ** 10):
        # Asymptotic tail: Phi(-z) ~ exp(-z^2/2) / (z * sqrt(2*pi))
        lp = math.log(p.numerator) - math.log(p.denominator)
        t = math.sqrt(max(1.0, -2.0 * lp))
        return -(t - (math.log(t) + 0.5 * math.log(2.0 * math.pi)) / t)
    return _untrusted_ppf_seed(p.numerator / p.denominator)


def _invert_small_p_arb(pt: arb, seed_f: float) -> arb:
    """Strictly verified zero-float arb enclosure of Phi^{-1}(pt) for pt in (0, 1/2].
    Never loops unboundedly: uses exact erfc tail, finite-guard Newton, and precision escalation."""
    if not math.isfinite(seed_f):
        seed_f = -1.0
    x = arb(str(round(seed_f, 12)))
    for _ in range(4):
        fx = arb_Phi(x)
        dfx = arb_phi(x)
        if not (bool(fx.is_finite()) and bool(dfx.is_finite()) and bool(arb(dfx.lower()) > 0)):
            break
        xn = (x - (fx - pt) / dfx).mid()
        if not bool(xn.is_finite()):
            break
        x = xn
    eps = arb(1) / (1 << 48)
    for _ in range(36):
        if bool(arb_Phi(x - eps) <= pt):
            break
        eps *= 8
    eps_hi = eps
    for _ in range(36):
        if bool(arb_Phi(x + eps_hi) >= pt):
            break
        eps_hi *= 8
    if bool(arb_Phi(x - eps) <= pt) and bool(arb_Phi(x + eps_hi) >= pt):
        return (x - eps).union(x + eps_hi)
    # Precision escalation fallback (handles extreme tails or tiny-rad balls without ever hanging!)
    old_dps = ctx.dps
    try:
        ctx.dps = max(old_dps * 3, 60)
        sq2_hi = arb(2).sqrt()
        half_hi = arb(1) / 2
        def _phi_hi(z: arb) -> arb:
            return half_hi * (-z / sq2_hi).erfc()
        lo_b = arb(-200)
        hi_b = arb(1)
        if not bool(_phi_hi(lo_b) <= pt):
            lo_b = arb(-2000)
        _need(bool(_phi_hi(lo_b) <= pt) and bool(_phi_hi(hi_b) >= pt), f"ppf bracket failed for {pt}")
        for _ in range(100):
            mid = ((lo_b + hi_b) / 2).mid()
            fm = _phi_hi(mid)
            if bool(fm <= pt):
                lo_b = mid
            elif bool(fm >= pt):
                hi_b = mid
            else:
                break
        res = lo_b.union(hi_b)
        _need(bool(_phi_hi(arb(res.lower())) <= pt) and bool(_phi_hi(arb(res.upper())) >= pt), "ppf enclosure verification failed")
        return res
    finally:
        ctx.dps = old_dps


def arb_ppf_ball(pa: arb) -> arb:
    """Strictly verified arb enclosure of Phi^{-1}(p) for any arb ball pa in (0, 1)."""
    p_lo = arb(pa.lower())
    p_hi = arb(pa.upper())
    _need(bool(p_lo > 0) and bool(p_hi < 1), "ppf argument must lie strictly in (0, 1)")

    def invert_exact_point(pt: arb) -> arb:
        if bool(pt == HALF):
            return arb(0)
        if bool(pt > HALF):
            qt = arb(1) - pt
            s_qt = qt.str(17, radius=False)
            try:
                seed = _untrusted_ppf_seed(float(Q(s_qt)))
            except Exception:
                seed = -1.0
            return -_invert_small_p_arb(qt, seed)
        s_pt = pt.str(17, radius=False)
        try:
            seed = _untrusted_ppf_seed(float(Q(s_pt)))
        except Exception:
            seed = -1.0
        return _invert_small_p_arb(pt, seed)

    if bool(p_lo == p_hi):
        return invert_exact_point(p_lo)
    return invert_exact_point(p_lo).union(invert_exact_point(p_hi))


@lru_cache(maxsize=262144)
def ppf_q(p: Q) -> arb:
    """Cached strictly verified arb enclosure of Phi^{-1}(p) for exact rational p in (0, 1).
    Uses exact reflection Phi^{-1}(1 - p) = -Phi^{-1}(p) so p -> 1^- has full relative precision!"""
    if p <= 0 or p >= 1:
        raise ArithmeticError(f"ppf_q argument out of (0, 1): {p}")
    if p == Q(1, 2):
        return arb(0)
    if p > Q(1, 2):
        return -ppf_q(Q(1) - p)
    pa = q_to_arb(p)
    seed = _untrusted_ppf_seed_q(p)
    return _invert_small_p_arb(pa, seed)


def make_plackett_oracle(rp_q: Q, panels: int = 8):
    """Build rigorous Plackett quadrature oracle for Lambda_{r'}^{Gauss}(a, b)."""
    rp = q_to_arb(rp_q)
    th_max = rp.asin()
    h = th_max / panels
    h3_24 = (h * h * h) / 24
    pdata = []
    for k in range(panels):
        t0 = h * k
        t1 = h * (k + 1)
        tm = (t0 + t1) / 2
        ti = t0.union(t1)
        sm = tm.sin()
        cm2 = tm.cos() ** 2
        si = ti.sin()
        ci = ti.cos()
        ci2 = ci * ci
        pdata.append((sm, cm2, si, ci2, ci2 * ci, ci2 * ci2))

    def Lambda_xy(a_arb: arb, b_arb: arb, x: arb, y: arb) -> arb:
        A = x * x + y * y
        B = 2 * x * y
        tot = arb(0)
        for sm, cm2, si, ci2, ci3, ci4 in pdata:
            gm = (-(A + B * sm) / (2 * cm2)).exp()
            Qi = (A + B * si) / (2 * ci2)
            Qpi = (B * (1 + si * si) + 2 * A * si) / (2 * ci3)
            Qppi = (2 * A * (1 + 2 * si * si) + B * si * (5 + si * si)) / (2 * ci4)
            tot += h * gm + h3_24 * (Qpi * Qpi - Qppi) * (-Qi).exp()
        return a_arb * b_arb - tot / TWO_PI

    @lru_cache(maxsize=262144)
    def Lambda_q(a: Q, b: Q) -> arb:
        if a <= 0 or b <= 0:
            return arb(0)
        if a >= 1:
            return q_to_arb(b)
        if b >= 1:
            return q_to_arb(a)
        if a > b:
            a, b = b, a
        return Lambda_xy(q_to_arb(a), q_to_arb(b), ppf_q(a), ppf_q(b))

    return Lambda_q, Lambda_xy


def cholesky_4x4(M):
    """Exact arb Cholesky L of 4x4 symmetric M (L L^T = M). Returns L iff strictly PD."""
    L = [[arb(0)] * 4 for _ in range(4)]
    for i in range(4):
        for j in range(i):
            s = M[i][j]
            for k in range(j):
                s -= L[i][k] * L[j][k]
            L[i][j] = s / L[j][j]
        d = M[i][i]
        for k in range(i):
            d -= L[i][k] * L[i][k]
        if not bool(arb(d.lower()) > 0):
            return None
        L[i][i] = d.sqrt()
    return L


def solve_L_norm2(L, g) -> arb:
    """Compute ||L^{-1} g||^2 rigorously in arb via forward substitution."""
    z = [arb(0)] * 4
    tot = arb(0)
    for i in range(4):
        s = g[i]
        for j in range(i):
            s -= L[i][j] * z[j]
        z[i] = s / L[i][i]
        tot += z[i] * z[i]
    return tot


def taylor2_lower_4x4(g0, H, r_vec) -> arb:
    """Rigorous arb lower bound on min_{|d_i| <= r_i} (g0^T d + 0.5 d^T H d).

    Uses exact arb Cholesky completing-the-square on scaled midpoint matrix
    S_ij = r_i * mid(H_ij) * r_j plus interval-radius penalty -0.5 * sum R_ij r_i r_j.
    """
    S = [[arb(0)] * 4 for _ in range(4)]
    gt = [g0[i] * r_vec[i] for i in range(4)]
    rad_sum = arb(0)
    gersh_neg = arb(0)
    for i in range(4):
        row_abs = arb(0)
        for j in range(4):
            hm = H[i][j].mid()
            hr = H[i][j].rad()
            sij = r_vec[i] * hm * r_vec[j]
            S[i][j] = sij
            rad_sum += hr * r_vec[i] * r_vec[j]
            if j != i:
                row_abs += abs(sij)
        g_i = row_abs - S[i][i]
        if bool(arb(g_i.upper()) > gersh_neg):
            gersh_neg = arb(g_i.upper())

    L = cholesky_4x4(S)
    if L is not None:
        mu = arb(0)
    else:
        lo_m = arb(0)
        hi_m = arb((gersh_neg * arb(101) / 100 + arb(1) / (1 << 40)).upper())
        best_L = cholesky_4x4(
            [[S[i][j] + (hi_m if i == j else arb(0)) for j in range(4)] for i in range(4)]
        )
        for _ in range(7):
            mid_m = ((lo_m + hi_m) / 2).mid()
            Lm = cholesky_4x4(
                [[S[i][j] + (mid_m if i == j else arb(0)) for j in range(4)] for i in range(4)]
            )
            if Lm is not None:
                hi_m = mid_m
                best_L = Lm
            else:
                lo_m = mid_m
        mu = hi_m
        L = best_L

    lin_pen = abs(gt[0]) + abs(gt[1]) + abs(gt[2]) + abs(gt[3])
    best_lb = -lin_pen - 2 * mu - rad_sum / 2
    if L is not None:
        cand = -solve_L_norm2(L, gt) / 2 - 2 * mu - rad_sum / 2
        if bool(arb(cand.lower()) > arb(best_lb.lower())):
            best_lb = cand
        nu = arb((mu + lin_pen / 4 + arb(1) / (1 << 40)).upper())
        Lnu = cholesky_4x4(
            [[S[i][j] + (nu if i == j else arb(0)) for j in range(4)] for i in range(4)]
        )
        if Lnu is not None:
            cand2 = -solve_L_norm2(Lnu, gt) / 2 - 2 * nu - rad_sum / 2
            if bool(arb(cand2.lower()) > arb(best_lb.lower())):
                best_lb = cand2
    return best_lb


def min_z_plus_inv(z: arb) -> arb:
    """Exact arb lower bound on z + 1/z over positive interval z."""
    zlo = arb(z.lower())
    zhi = arb(z.upper())
    if bool(zlo <= 1) and bool(zhi >= 1):
        return arb(2)
    if bool(zlo > 1):
        return arb((zlo + arb(1) / zlo).lower())
    return arb((zhi + arb(1) / zhi).lower())


def certify_U_phi_arb(r_q: Q, rp_q: Q, c_sh_q: Q, mu_q: Q, tau_q: Q, panels: int = 16) -> tuple[arb, Q]:
    """Rigorous flint.arb enclosure and rational upper bound for the exact Legendre transform:

        U_{r, r', c}(tau; mu) = max_{alpha in [0, 1]} (alpha * (1 - tau) - Phi_{r, r', c}(alpha, 1 - mu)).

    Proof of exact 5-point reduction:
      Since Lambda_{aa}(alpha, 1 - mu) > 0 strictly for all alpha in (0, 1),
      h(alpha) = alpha*(1 - tau) - c*Lambda_{r'}(alpha, 1 - mu) - (1 - c)*max(0, alpha - mu)
      is STRICTLY CONCAVE on [0, mu] and STRICTLY CONCAVE on [mu, 1].
      Hence its global maximum on [0, 1] is attained at one of the 5 points:
        {0, alpha_1, mu, alpha_2, 1},
      where alpha_1 in (0, mu) solves c*Phi((y + r'*x)/s) = 1 - tau (if (1-tau)/c in (0,1)),
      and   alpha_2 in (mu, 1) solves c*Phi((y + r'*x)/s) = c - tau (if 1 - tau/c in (0,1)),
      with y = Phi^{-1}(1 - mu), s = sqrt(1 - r'^2).
    """
    r = q_to_arb(r_q)
    rp = q_to_arb(rp_q)
    s = (1 - rp * rp).sqrt()
    p0 = (1 - r) / 4
    c = q_to_arb(c_sh_q) * p0 / (rp.acos() / TWO_PI)
    _need(bool(arb(c.upper()) <= 1), "c must satisfy c <= 1")
    omc = 1 - c
    tau = q_to_arb(tau_q)

    if mu_q <= 0:
        return arb(0), Q(0)
    if mu_q >= 1:
        val = max(Q(0), 1 - tau_q)
        return q_to_arb(val), val

    mu = q_to_arb(mu_q)
    one_m_mu = q_to_arb(1 - mu_q)
    y = ppf_q(1 - mu_q)
    Lambda_q, Lambda_xy = make_plackett_oracle(rp_q, panels=panels)

    # Candidate 1: alpha = 0 -> h(0) = 0
    best = arb(0)

    def update_best(val: arb):
        nonlocal best
        _need(val.is_finite(), f"Non-finite candidate in certify_U_phi_arb: {val}")
        if bool(arb(val.upper()) > arb(best.upper())):
            best = best.union(val) if bool(arb(val.lower()) <= arb(best.upper())) else val
        elif bool(arb(val.upper()) > arb(best.lower())):
            best = best.union(val)

    # Candidate 2: alpha = 1 -> h(1) = (1 - tau) - (1 - mu) = mu - tau
    update_best(mu - tau)

    # Candidate 3: alpha = mu -> h(mu) = mu*(1 - tau) - c*Lambda(mu, 1 - mu)
    update_best(mu * (1 - tau) - c * Lambda_q(mu_q, 1 - mu_q))

    # Candidate 4: interior stationary point alpha_1 on (0, mu): p1 = (1 - tau) / c
    p1_arg = (1 - tau) / c
    if bool(arb(p1_arg.upper()) > 0) and bool(arb(p1_arg.lower()) < 1):
        _need(bool(arb(p1_arg.lower()) > 0) and bool(arb(p1_arg.upper()) < 1), "p1_arg straddles 0 or 1")
        z1 = arb_ppf_ball(p1_arg)
        x1 = (s * z1 - y) / rp
        a1 = arb_Phi(x1)
        if bool(arb(a1.lower()) > 0) and bool(arb(a1.upper()) < 1):
            lam1 = Lambda_xy(a1, one_m_mu, x1, y)
            m0_lb = omc * (a1 - mu) if bool(arb((a1 - mu).lower()) > 0) else arb(0)
            update_best(a1 * (1 - tau) - c * lam1 - m0_lb)
        else:
            # Conservative valid upper bound (since Lambda >= 0 and m0 >= 0) if a1 underflows near 0
            update_best(a1 * (1 - tau))

    # Candidate 5: interior stationary point alpha_2 on (mu, 1): p2 = 1 - tau / c
    p2_arg = 1 - tau / c
    if bool(arb(p2_arg.upper()) > 0) and bool(arb(p2_arg.lower()) < 1):
        _need(bool(arb(p2_arg.lower()) > 0) and bool(arb(p2_arg.upper()) < 1), "p2_arg straddles 0 or 1")
        z2 = arb_ppf_ball(p2_arg)
        x2 = (s * z2 - y) / rp
        a2 = arb_Phi(x2)
        if bool(arb(a2.lower()) > 0) and bool(arb(a2.upper()) < 1):
            lam2 = Lambda_xy(a2, one_m_mu, x2, y)
            m0_lb = omc * (a2 - mu) if bool(arb((a2 - mu).lower()) > 0) else arb(0)
            update_best(a2 * (1 - tau) - c * lam2 - m0_lb)
        else:
            update_best(a2 * (1 - tau))

    return best, arb_upper_to_q(best, bits=36)


def certify_region_cholesky(
    r_q: Q,
    rp_q: Q,
    c_sh_q: Q,
    root_box: tuple[Q, Q, Q, Q, Q, Q, Q, Q],
    up_vp_min: Q = Q(0),
    up_vp_max: Q = Q(2),
    two_h_min: Q = Q(0),
    two_h_max: Q = Q(1),
    two_l_min: Q = Q(0),
    two_l_max: Q = Q(1),
    allow_fpp: bool = False,
    max_time: float = 8.5,
):
    """Certify Delta_r Phi_{r, r', c} > 0 directly (or F''_smooth > 0 OR Delta_r Phi > 0 if allow_fpp=True)
    on a compact region in (u_+, u_-, v_+, v_-) coordinates with zero intermediate floats.

    root_box = (upl, uph, uml, umh, vpl, vph, vml, vmh).
    """
    t0 = time.time()
    r = q_to_arb(r_q)
    rp = q_to_arb(rp_q)
    rp2 = rp * rp
    s2 = 1 - rp2
    s = s2.sqrt()
    inv_2s2 = arb(1) / (2 * s2)
    p1 = (1 + r) / 4
    p0 = (1 - r) / 4
    c = q_to_arb(c_sh_q) * p0 / (rp.acos() / TWO_PI)
    omc = 1 - c

    L_fast, _ = make_plackett_oracle(rp_q, panels=6)
    L_fine, _ = make_plackett_oracle(rp_q, panels=12)

    @lru_cache(maxsize=262144)
    def dL_pt(u: Q, v: Q):
        x, y = ppf_q(u), ppf_q(v)
        return arb_Phi((y + rp * x) / s), arb_Phi((x + rp * y) / s)

    def hess_int(x: arb, y: arb):
        x2, y2, xy = x * x, y * y, x * y
        return (
            (rp / s) * (((1 - 2 * rp2) * x2 - y2 - 2 * rp * xy) * inv_2s2).exp(),
            (arb(1) / s) * (-(rp2 * (x2 + y2) + 2 * rp * xy) * inv_2s2).exp(),
            (rp / s) * (((1 - 2 * rp2) * y2 - x2 - 2 * rp * xy) * inv_2s2).exp(),
        )

    stack = [root_box]
    cert_fpp = cert_t2 = pruned = proc = 0
    min_lb = arb(100)

    while stack:
        if proc % 100 == 0 and time.time() - t0 > max_time:
            break
        upl, uph, uml, umh, vpl, vph, vml, vmh = stack.pop()
        proc += 1

        # Exact rational constraint propagation in (up, um, vp, vm)
        for _ in range(3):
            # up_vp_min <= up + vp <= up_vp_max
            if upl < up_vp_min - vph: upl = up_vp_min - vph
            if vpl < up_vp_min - uph: vpl = up_vp_min - uph
            if uph > up_vp_max - vpl: uph = up_vp_max - vpl
            if vph > up_vp_max - upl: vph = up_vp_max - upl
            # two_h_min <= up - um <= two_h_max
            if upl < uml + two_h_min: upl = uml + two_h_min
            if umh > uph - two_h_min: umh = uph - two_h_min
            if uph > umh + two_h_max: uph = umh + two_h_max
            if uml < upl - two_h_max: uml = upl - two_h_max
            # two_l_min <= vp - vm <= two_l_max
            if vpl < vml + two_l_min: vpl = vml + two_l_min
            if vmh > vph - two_l_min: vmh = vph - two_l_min
            if vph > vmh + two_l_max: vph = vmh + two_l_max
            if vml < vpl - two_l_max: vml = vpl - two_l_max
            # a <= b <=> up + um <= vp + vm
            if uph > vph + vmh - uml: uph = vph + vmh - uml
            if umh > vph + vmh - upl: umh = vph + vmh - upl
            if vpl < upl + uml - vmh: vpl = upl + uml - vmh
            if vml < upl + uml - vph: vml = upl + uml - vph
            # a + b <= 1 <=> up + um + vp + vm <= 2
            if uph > Q(2) - uml - vpl - vml: uph = Q(2) - uml - vpl - vml
            if umh > Q(2) - upl - vpl - vml: umh = Q(2) - upl - vpl - vml
            if vph > Q(2) - upl - uml - vml: vph = Q(2) - upl - uml - vml
            if vmh > Q(2) - upl - uml - vpl: vmh = Q(2) - upl - uml - vpl
            if upl > uph or uml > umh or vpl > vph or vml > vmh:
                break
        if upl > uph or uml > umh or vpl > vph or vml > vmh:
            pruned += 1
            continue

        if uml <= 0 or uph >= 1 or vml <= 0 or vph >= 1:
            widths = [uph - upl, umh - uml, vph - vpl, vmh - vml]
            ax = max(range(4), key=lambda k: widths[k])
            b1 = [upl, uph, uml, umh, vpl, vph, vml, vmh]
            b2 = b1.copy()
            m = (b1[2 * ax] + b1[2 * ax + 1]) / 2
            b1[2 * ax + 1] = m
            b2[2 * ax] = m
            stack.append(tuple(b1))
            stack.append(tuple(b2))
            continue

        xp = ppf_q(upl).union(ppf_q(uph))
        xm = ppf_q(uml).union(ppf_q(umh))
        yp = ppf_q(vpl).union(ppf_q(vph))
        ym = ppf_q(vml).union(ppf_q(vmh))

        # Optional Check 1 (inside u_+ + v_+ <= 1): Factored F''_smooth > 0!
        if allow_fpp and uph + vph <= 1:
            hl_lo, hl_hi = upl - umh, uph - uml
            ll_lo, ll_hi = vpl - vmh, vph - vml
            if hl_lo > 0 and ll_lo > 0:
                t_int = (q_to_arb(hl_lo) / q_to_arb(ll_hi)).union(q_to_arb(hl_hi) / q_to_arb(ll_lo))
                r_pm = ((rp * (yp - ym) * (rp * (yp + ym) + 2 * xp)) * inv_2s2).exp()
                r_mp = ((rp * (xp - xm) * (rp * (xp + xm) + 2 * yp)) * inv_2s2).exp()
                r_mm = ((rp2 * (xp * xp - xm * xm + yp * yp - ym * ym) + 2 * rp * (xp * yp - xm * ym)) * inv_2s2).exp()
                psi_pm = rp * min_z_plus_inv(((xp * xp - ym * ym) / 2).exp() * t_int) - 2
                psi_mp = rp * min_z_plus_inv(((xm * xm - yp * yp) / 2).exp() * t_int) - 2
                psi_pp = rp * min_z_plus_inv(((xp * xp - yp * yp) / 2).exp() * t_int) + 2
                psi_mm = rp * min_z_plus_inv(((xm * xm - ym * ym) / 2).exp() * t_int) + 2
                val_fpp = (
                    p1 * (arb(r_pm.lower()) if bool(psi_pm >= 0) else arb(r_pm.upper())) * psi_pm
                    + p1 * (arb(r_mp.lower()) if bool(psi_mp >= 0) else arb(r_mp.upper())) * psi_mp
                    + p0 * psi_pp
                    + p0 * arb(r_mm.lower()) * psi_mm
                )
                if bool(arb(val_fpp.lower()) > 0):
                    cert_fpp += 1
                    continue

        # Check 2: Exact 4x4 Cholesky completing-the-square on Delta_r Phi = c*L + (1-c)*M0!
        x0 = ppf_q((upl + uml) / 2).union(ppf_q((uph + umh) / 2))
        y0 = ppf_q((vpl + vml) / 2).union(ppf_q((vph + vmh) / 2))
        pm = hess_int(xp, ym)
        mp = hess_int(xm, yp)
        pp = hess_int(xp, yp)
        mm = hess_int(xm, ym)
        z0 = hess_int(x0, y0)
        H = [[arb(0)] * 4 for _ in range(4)]
        for wt, (aa, ab, bb), du, dv in (
            (c * p1, pm, (1, 0, 0, 0), (0, 0, 0, 1)),
            (c * p1, mp, (0, 1, 0, 0), (0, 0, 1, 0)),
            (c * p0, pp, (1, 0, 0, 0), (0, 0, 1, 0)),
            (c * p0, mm, (0, 1, 0, 0), (0, 0, 0, 1)),
            (-c, z0, (HALF, HALF, 0, 0), (0, 0, HALF, HALF)),
        ):
            for i in range(4):
                for j in range(i, 4):
                    v = wt * (aa * du[i] * du[j] + ab * (du[i] * dv[j] + dv[i] * du[j]) + bb * dv[i] * dv[j])
                    H[i][j] += v
                    if i != j:
                        H[j][i] += v

        upm, umm, vpm, vmm = (upl + uph) / 2, (uml + umh) / 2, (vpl + vph) / 2, (vml + vmh) / 2
        am, bm = (upm + umm) / 2, (vpm + vmm) / 2
        r_vec = [
            q_to_arb((uph - upl) / 2),
            q_to_arb((umh - uml) / 2),
            q_to_arb((vph - vpl) / 2),
            q_to_arb((vmh - vml) / 2),
        ]
        da_pm, db_pm = dL_pt(upm, vmm)
        da_mp, db_mp = dL_pt(umm, vpm)
        da_pp, db_pp = dL_pt(upm, vpm)
        da_mm, db_mm = dL_pt(umm, vmm)
        da_0, db_0 = dL_pt(am, bm)
        g0 = [
            c * (p1 * da_pm + p0 * da_pp - HALF * da_0),
            c * (p1 * da_mp + p0 * da_mm - HALF * da_0),
            c * (p1 * db_mp + p0 * db_pp - HALF * db_0),
            c * (p1 * db_pm + p0 * db_mm - HALF * db_0),
        ]
        # Convex subgradient of (1 - c) * Delta_r M0 on Omega (a + b <= 1)!
        m0_val = arb(0)
        if upm + vpm > 1:
            m0_val += omc * p0 * q_to_arb(upm + vpm - 1)
            g0[0] += omc * p0
            g0[2] += omc * p0
        if upm + vmm > 1:
            m0_val += omc * p1 * q_to_arb(upm + vmm - 1)
            g0[0] += omc * p1
            g0[3] += omc * p1
        if umm + vpm > 1:
            m0_val += omc * p1 * q_to_arb(umm + vpm - 1)
            g0[1] += omc * p1
            g0[2] += omc * p1

        t2_lb = taylor2_lower_4x4(g0, H, r_vec)
        L0 = (
            p1 * (L_fast(upm, vmm) + L_fast(umm, vpm))
            + p0 * (L_fast(upm, vpm) + L_fast(umm, vmm))
            - L_fast(am, bm)
        )
        base = c * L0 + m0_val
        if bool(arb((base + t2_lb).lower()) <= 0) and bool(arb((base + t2_lb).upper()) > 0):
            L0 = (
                p1 * (L_fine(upm, vmm) + L_fine(umm, vpm))
                + p0 * (L_fine(upm, vpm) + L_fine(umm, vmm))
                - L_fine(am, bm)
            )
            base = c * L0 + m0_val
        enc = arb((base + t2_lb).lower())
        if bool(enc > 0):
            cert_t2 += 1
            if bool(enc < min_lb):
                min_lb = enc
            continue

        widths = [uph - upl, umh - uml, vph - vpl, vmh - vml]
        ax = max(range(4), key=lambda k: widths[k])
        b1 = [upl, uph, uml, umh, vpl, vph, vml, vmh]
        b2 = b1.copy()
        m = (b1[2 * ax] + b1[2 * ax + 1]) / 2
        b1[2 * ax + 1] = m
        b2[2 * ax] = m
        stack.append(tuple(b1))
        stack.append(tuple(b2))

    return {
        "done": len(stack) == 0,
        "proc": proc,
        "cert_fpp": cert_fpp,
        "cert_t2": cert_t2,
        "pruned": pruned,
        "left": len(stack),
        "min_lb": str(min_lb),
        "seconds": round(time.time() - t0, 2),
    }


def self_test():
    r_q, rp_q, c_sh_q = Q(3, 5), Q(62, 100), Q(199, 200)
    print(f"=== Self-Test at r={r_q}, r'={rp_q}, c_sh={c_sh_q} ===")

    # 1. Exact uniform small-(h, l) threshold: exp(2*eta) < (1 + 2*r' - r)/(1 + r)
    r_a, rp_a = q_to_arb(r_q), q_to_arb(rp_q)
    eta_max = ((1 + 2 * rp_a - r_a) / (1 + r_a)).log() / 2
    print(f"[1] Uniform small-(h, l) exponent-drift threshold eta_max = {eta_max}")

    # 2. Exact (1/2, 1/2; 1/2, 1/2) corner margin: (1 - c_sh) * (1 - r) / 4
    corner_margin = (1 - q_to_arb(c_sh_q)) * (1 - r_a) / 4
    print(f"[2] Corner (1/2,1/2; 1/2,1/2) exact margin = {corner_margin}")

    # 3. Rigorous flint.arb 5-point Legendre upper bounds U_{r, r', c}(tau; 1/2)
    print("[3] Certified flint.arb U_{3/5, 62/100, 199/200}(tau; 1/2):")
    for tau_q in [Q(65, 100), Q(75, 100), Q(82, 100), Q(91, 100), Q(96, 100)]:
        u_arb, u_q = certify_U_phi_arb(r_q, rp_q, c_sh_q, Q(1, 2), tau_q, panels=16)
        dict_exact = max(Q(0), Q(1, 2) * (Q(4, 5) - tau_q))
        _need(u_q >= dict_exact, f"Violated Dictator at tau={tau_q}!")
        print(f"    tau={float(tau_q):.2f}: arb={u_arb} -> Q_up={float(u_q):.10f} (Dictator={float(dict_exact):.6f})")

    # 4. Full 4D certification of non-convex island K0 inside Omega_-
    k0_box = (Q(14, 100), Q(52, 100), Q(3, 100), Q(35, 100),
              Q(46, 100), Q(87, 100), Q(19, 100), Q(70, 100))
    res = certify_region_cholesky(
        r_q, rp_q, c_sh_q, k0_box,
        up_vp_min=Q(90, 100), up_vp_max=Q(1),
        two_h_min=Q(8, 100), two_h_max=Q(34, 100),
        two_l_min=Q(12, 100), two_l_max=Q(38, 100),
        max_time=30.0,
    )
    print(f"[4] 4D non-convex island K0 certification: {res}")
    _need(res["done"], "K0 certification did not finish!")
    print("=== ALL SELF-TESTS PASSED ===")


if __name__ == "__main__":
    self_test()
