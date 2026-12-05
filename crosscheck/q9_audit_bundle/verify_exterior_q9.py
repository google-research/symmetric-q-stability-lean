# Copyright 2026 Google LLC
# Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
"""Self-contained zero-float verifier for all five exterior q = 9 claims of Lemma 1.2(3).

Proves, with ZERO floating-point casts in the trusted kernel and ZERO Hellinger assumptions
(neither biased nor balanced Hellinger):
  (1) Structural implication: for balanced monotone g with d(g) >= 1/32,
      beta <= 15/16 and W_1(g) <= 29/32 (via Holder + exact_refined.py Peano-Stein-Fejer).
  (2) Small correlation: rho <= 3/20 => E[F_9(T_rho g)] <= F_9(rho) for every balanced
      monotone Boolean g (elementary monotone Parseval beta + v <= 1 + Bonami-Beckner).
  (3) Near-dictator: d(g) <= 1/32 => E[F_9(T_rho g)] <= F_9(rho) for every rho in [3/20, 1]
      (pure classical Bonami-Beckner: 16 exact rational 3D Bernstein dual intervals on
      [3/20, 15/16] + 1 closed-form 3D Bernstein/arb analytic certificate on [15/16, 1)).
  (4) Small level-1 weight: W_1(g) <= 2/5 => E[F_9(T_rho g)] <= F_9(rho) for every
      rho in [3/20, 99/100] (scalar L2 / u^2 - r^2|u| / Bonami-Beckner / certified ell_exp
      Lorenz duals on [3/20, 1/4] and [42/100, 99/100], plus zero-Hellinger, zero-lam[6],
      zero-Row-68..75/97 exact_q9 section certificates on [1/4, 42/100] x {B^2 + V <= 2/5}).
  (5) High correlation: rho in [15/16, 1] and W_1(g) <= 29/32 => E[F_9(T_rho g)] <= F_9(rho)
      (zero-Hellinger, zero-Row-68..75/97 exact_q9 section cover on [15/16, 99/100], 10 exact arb
      Courtade-Kumar [arXiv:2609.24931, Lean-4 verified] dual intervals on [99/100, 9999/10000],
      and 1 closed-form analytic Courtade-Kumar tail certificate covering all of [9999/10000, 1)).
"""

from __future__ import annotations

if not __debug__:
    raise SystemExit("REFUSED: verify_exterior_q9 requires nonoptimized Python (no -O)")

import argparse
import json
import math
import sys
import tempfile
import time
from fractions import Fraction as Q
from pathlib import Path

from flint import arb, ctx

BASE_DIR = Path(__file__).resolve().parent
MOD_DIR = BASE_DIR / "base_modules"
for _p in (str(BASE_DIR), str(MOD_DIR)):
    if _p not in sys.path:
        sys.path.insert(0, _p)

import exact_coupled as C
import exact_refined as REF
from exact_coupled import F, P, variable


def _need(cond: bool, msg: str) -> None:
    if not cond:
        raise ArithmeticError(msg)


def _q_exact(x, label: str = "value") -> Q:
    if isinstance(x, bool) or not isinstance(x, (str, int, Q)):
        raise ArithmeticError(f"Non-exact rational input for {label}: {type(x).__name__}")
    return x if isinstance(x, Q) else Q(x)


def _reject_json_float(s: str):
    raise ArithmeticError(f"Floating-point JSON literal rejected in exterior certificate: {s!r}")


def _q_to_arb(q: Q) -> arb:
    return arb(q.numerator) / arb(q.denominator)


def _req_finite(x: arb, label: str = "arb") -> arb:
    if not x.is_finite():
        raise ArithmeticError(f"Non-finite arb enclosure in {label}: {x}")
    return x


def _fmt_arb_upper(x: arb, digits: int, *, signed: bool = False) -> str:
    """Strictly outward (ceiling) decimal string for an upper bound in exact arb arithmetic."""
    x_hi = _req_finite(arb(x.upper()), "fmt_upper")
    scale = 10 ** digits
    y = x_hi * arb(scale)
    ym, ye = arb(y.upper()).man_exp()
    if ye >= 0:
        n = int(ym) << int(ye)
    else:
        n = -((-int(ym)) >> (-int(ye)))
    while bool(arb(n) < y):
        n += 1
    while bool(arb(n - 1) >= y):
        n -= 1
    sign = "-" if n < 0 else ("+" if signed else "")
    an = abs(n)
    return f"{sign}{an // scale}.{an % scale:0{digits}d}"


def _fmt_arb_lower(x: arb, digits: int, *, signed: bool = False) -> str:
    """Strictly outward (floor) decimal string for a lower bound in exact arb arithmetic."""
    x_lo = _req_finite(arb(x.lower()), "fmt_lower")
    scale = 10 ** digits
    y = x_lo * arb(scale)
    ym, ye = arb(y.lower()).man_exp()
    if ye >= 0:
        n = int(ym) << int(ye)
    else:
        n = int(ym) >> (-int(ye))
    while bool(arb(n) > y):
        n -= 1
    while bool(arb(n + 1) <= y):
        n += 1
    sign = "-" if n < 0 else ("+" if signed else "")
    an = abs(n)
    return f"{sign}{an // scale}.{an % scale:0{digits}d}"


def _f9_arb(t: arb) -> arb:
    t2 = t * t
    return t2 * (36 + t2 * (126 + t2 * (84 + 9 * t2)))


def _h2_nat_arb(p: arb) -> arb:
    """Natural-log binary entropy -p*ln(p) - (1-p)*ln(1-p) on p in [0, 1]."""
    p_lo = arb(p.lower())
    p_hi = arb(p.upper())
    _need(bool(p_lo >= 0) and bool(p_hi <= 1), f"h2 domain error: {p}")
    # Handle boundary endpoints safely: p*ln(p) -> 0 as p -> 0+
    if bool(p_hi == 0) or bool(p_lo == 1):
        return arb(0)
    # On [0, 1/2], h2 is strictly increasing; on [1/2, 1], strictly decreasing!
    half = arb(1) / 2
    def _pt(x: arb) -> arb:
        if bool(x <= 0) or bool(x >= 1):
            return arb(0)
        return -(x * x.log() + (1 - x) * (1 - x).log())
    v_lo = _pt(p_lo)
    v_hi = _pt(p_hi)
    res = v_lo.union(v_hi)
    if bool(p_lo < half) and bool(p_hi > half):
        res = res.union(arb(2).log())
    return _req_finite(res, "h2_nat_arb")


# ---------------------------------------------------------------------------
# Part 1: Structural implication d(g) >= 1/32 => beta <= 15/16, W_1(g) <= 29/32
# ---------------------------------------------------------------------------

def _w1_cap_on_beta_interval(b_lo: Q, b_hi: Q, w_cap: Q) -> bool:
    """Certify in flint.arb that every balanced monotone g with beta in [b_lo, b_hi]
    satisfies W_1(g) < w_cap using the audited Stein-Peano-Fejer cap (exact_refined.py)."""
    ctx.dps = 30
    # If W_1 >= w_cap, then delta = beta / sqrt(W_1) <= b_hi / sqrt(w_cap) < 1,
    # and kappa * (1 + (1/(2*sqrt(1 - delta^2)) - 1/8) * delta^2) < sqrt(w_cap), contradiction!
    kap = _q_to_arb(REF.KAPPA)
    w_a = _q_to_arb(w_cap)
    bh_a = _q_to_arb(b_hi)
    d2 = (bh_a * bh_a) / w_a
    if not bool(arb((1 - d2).lower()) > 0):
        return False
    rhs = kap * (1 + (arb(1) / (2 * (1 - d2).sqrt()) - arb(1) / 8) * d2)
    lhs = w_a.sqrt()
    _req_finite(rhs, "w1_cap_rhs")
    return bool(arb((lhs - rhs).lower()) > 0)


def verify_structural_w1_cap(*, falsify: bool = False) -> dict:
    """Certify d(g) >= 1/32 => beta <= 15/16 and W_1(g) <= 29/32, plus a certified
    piecewise upper envelope W_{1,max}(beta) on [0, 1/2] used by verify_small_rho_q9."""
    ctx.dps = 30
    REF.constants_audit()
    target = Q(9, 10) if falsify else Q(29, 32)
    target_a = _q_to_arb(target)

    # Case A: beta in [1/2, 15/16]. By Holder (p=4/3, q=4) + E[Y^4] <= 3*v^2:
    #   v = E[c*Y] <= (1 - beta)^(3/4) * (3*v^2)^(1/4)  =>  v <= sqrt(3) * (1 - beta)^(3/2).
    # Function g(b) = b^2 + sqrt(3)*(1 - b)^(3/2) has g''(b) = 2 + (3*sqrt(3)/4)*(1-b)^(-1/2) > 0,
    # so max on [1/2, 15/16] is attained at endpoints b = 1/2 and b = 15/16.
    s3 = arb(3).sqrt()
    for b_end in (Q(1, 2), Q(15, 16)):
        ba = _q_to_arb(b_end)
        val = ba * ba + s3 * ((1 - ba) ** (arb(3) / 2))
        _need(bool(arb((target_a - val).lower()) > 0), f"Holder cap failed at beta={b_end}: {val} >= {target}")

    # Case B: beta in [0, 1/2]. Audited Stein-Peano-Fejer cap proves W_1 < 29/32!
    _need(_w1_cap_on_beta_interval(Q(0), Q(1, 2), target), f"Peano-Stein-Fejer W_1 cap failed for target={target}")

    # Also build & certify a tight 10-piece W_1 upper envelope on [0, 1/2] for Part 2 (small rho)
    # Using exact rational caps strictly proved by _w1_cap_on_beta_interval:
    env_specs = [
        (Q(0, 20), Q(1, 20), Q(645, 1000)),
        (Q(1, 20), Q(2, 20), Q(655, 1000)),
        (Q(2, 20), Q(3, 20), Q(665, 1000)),
        (Q(3, 20), Q(4, 20), Q(680, 1000)),
        (Q(4, 20), Q(5, 20), Q(695, 1000)),
        (Q(5, 20), Q(6, 20), Q(715, 1000)),
        (Q(6, 20), Q(7, 20), Q(740, 1000)),
        (Q(7, 20), Q(8, 20), Q(770, 1000)),
        (Q(8, 20), Q(9, 20), Q(805, 1000)),
        (Q(9, 20), Q(10, 20), Q(850, 1000)),
    ]
    for bl, bh, wc in env_specs:
        _need(_w1_cap_on_beta_interval(bl, bh, wc), f"Envelope W_1 cap {wc} failed on [{bl}, {bh}]")

    return {"pass": True, "w1_cap": str(target), "beta_envelope_pieces": len(env_specs), "envelope": env_specs}


# ---------------------------------------------------------------------------
# Part 2: Small correlation rho <= 3/20 (100% elementary monotone FKN + Bonami-Beckner)
# ---------------------------------------------------------------------------

def _arb_sqrt_nonneg(x: arb) -> arb:
    """Exact arb enclosure of sqrt(x) on a nonnegative ball x >= 0 (safe when 0 in x)."""
    lo = arb(x.lower())
    hi = arb(x.upper())
    _need(bool(hi >= 0), f"Negative upper endpoint in sqrt: {x}")
    s_lo = lo.sqrt() if bool(lo > 0) else arb(0)
    s_hi = hi.sqrt() if bool(hi > 0) else arb(0)
    return _req_finite(s_lo.union(s_hi), "arb_sqrt_nonneg")


def _arb_half_pow_nonneg(x: arb, k: int) -> arb:
    """Exact arb enclosure of x^(k/2) for integer k >= 0 and nonnegative ball x >= 0."""
    if k % 2 == 0:
        return x ** (k // 2)
    return (x ** (k // 2)) * _arb_sqrt_nonneg(x)


def _dfact(n: int) -> int:
    out = 1
    for i in range(n, 0, -2):
        out *= i
    return out


def verify_small_rho_q9(env_specs: list[tuple[Q, Q, Q]], *, falsify: bool = False) -> dict:
    """Self-contained zero-float flint.arb proof that E[F_9(T_rho g)] <= F_9(rho)
    for every balanced monotone Boolean g and every rho in [0, 3/20].

    Uses only:
      - Parseval on monotone section g = c + x_1 d: beta + v <= 1 and W_1 = beta^2 + v = 1 - eps;
      - Rademacher moments of Y = sum_{i>=2} a_i z_i: E[Y^{2k}] <= (2k-1)!! * v^k;
      - Audited Peano-Stein-Fejer W_1 envelope on beta in [0, 1/2];
      - Classical Bonami-Beckner hypercontractivity: ||T_rho H||_m <= (m-1)*rho^2*sqrt(eps)
        for rho <= 3/20 < 1/sqrt(7) and m in {4, 6, 8}.
    """
    ctx.dps = 30
    r_max_q = Q(1, 4) if falsify else Q(3, 20)
    r_a = _q_to_arb(r_max_q)
    _need(bool(arb((arb(1) - 7 * r_a * r_a).lower()) > 0), "r_max exceeds hypercontractive 1/sqrt(7) limit")

    # Step A: Certify global upper bounds K_m >= (E[L^m]_ub - 1) / eps and M_m >= ||(L^{m-1})^{>=3}||_2 / sqrt(eps)
    # over ALL monotone (beta, v) with beta in [0, 1], 0 <= v <= min(1 - beta, W_max(beta) - beta^2), eps = 1 - b^2 - v > 0.
    #
    # On beta in [1/2, 1], reparameterize v = t * (1 - beta) with t in [0, 1], eta = 1 - beta in (0, 1/2]!
    # Then:
    #   eps = 1 - (1 - eta)^2 - t*eta = eta * (2 - t - eta)  >=  eta * (1 - eta)  (EXACT cancellation of eta = 1 - beta!!)
    #   (b^4 + 6 b^2 v + 3 v^2 - 1) / eps = ((-4 + 6*t) + (6 - 12*t + 3*t^2)*eta + (-4 + 6*t)*eta^2 + eta^3) / (2 - t - eta)
    # Zero 0/0 singularity at beta = 1!
    K_hi = {4: arb(0), 6: arb(0), 8: arb(0)}
    M_hi = {4: arb(0), 6: arb(0), 8: arb(0)}

    # Exact polynomial expansion of (E[L^m]_ub - 1) / eta in (eta, t) for beta = 1 - eta, v = t*eta:
    # We compute exact rational polynomial coefficients in (eta, t) once via simple integer arithmetic!
    def _poly_add(a, b):
        out = dict(a)
        for k, v in b.items():
            out[k] = out.get(k, 0) + v
        return {k: v for k, v in out.items() if v != 0}

    def _poly_mul(a, b):
        out = {}
        for (e1, t1), v1 in a.items():
            for (e2, t2), v2 in b.items():
                k = (e1 + e2, t1 + t2)
                out[k] = out.get(k, 0) + v1 * v2
        return {k: v for k, v in out.items() if v != 0}

    def _poly_pow(a, p):
        res = {(0, 0): 1}
        for _ in range(p):
            res = _poly_mul(res, a)
        return res

    b_poly = {(0, 0): 1, (1, 0): -1}      # 1 - eta
    v_poly = {(1, 1): 1}                  # t * eta
    quot_polys = {}
    for m in (4, 6, 8):
        num_p = {(0, 0): -1}
        for k in range(0, m + 1, 2):
            c_mk = math.comb(m, k) * _dfact(k - 1) if k > 0 else 1
            term = _poly_mul(_poly_pow(b_poly, m - k), _poly_pow(v_poly, k // 2))
            num_p = _poly_add(num_p, {kk: c_mk * vv for kk, vv in term.items()})
        _need((0, 0) not in num_p, f"Constant term did not cancel for m={m}")
        # Divide exact polynomial by eta (shift e -> e - 1)
        quot_polys[m] = {(e - 1, t): v for (e, t), v in num_p.items()}

    def _eval_poly_et(poly, eta_i: arb, t_i: arb) -> arb:
        acc = arb(0)
        for (e, tp), cf in poly.items():
            acc += arb(cf) * (eta_i ** e) * (t_i ** tp)
        return acc

    # Subdivide (eta, t) in [0, 1/2] x [0, 1] into 32 x 32 arb boxes for beta in [1/2, 1]:
    N_et = 32
    for ie in range(N_et):
        eta_i = _q_to_arb(Q(ie, 2 * N_et)).union(_q_to_arb(Q(ie + 1, 2 * N_et)))
        b_i = 1 - eta_i
        for it in range(N_et):
            t_i = _q_to_arb(Q(it, N_et)).union(_q_to_arb(Q(it + 1, N_et)))
            denom = 2 - t_i - eta_i  # strictly >= 1/2 everywhere on [0, 1/2] x [0, 1]!
            _need(bool(arb(denom.lower()) > 0), "Non-positive denominator in monotone FKN")
            for m in (4, 6, 8):
                val = _eval_poly_et(quot_polys[m], eta_i, t_i) / denom
                v_hi = _req_finite(arb(val.upper()), f"K_hi_m{m}")
                if bool(v_hi > K_hi[m]):
                    K_hi[m] = v_hi
                # Cross term ||(L^{m-1})^{>=3}||_2 / sqrt(eps):
                # Since v = t*eta and eps = eta*(2 - t - eta),
                #   v / sqrt(eps) = t * sqrt(eta) / sqrt(2 - t - eta),
                #   v^(k/2) / sqrt(eps) = t^(k/2) * eta^((k-1)/2) / sqrt(2 - t - eta)  (k >= 3)!
                acc_m = arb(0)
                sd = denom.sqrt()
                for k in range(2, m):
                    fac = arb(math.comb(m - 1, k)) * (b_i ** (m - 1 - k))
                    if k == 2:
                        yk_rat = arb(2).sqrt() * t_i * _arb_sqrt_nonneg(eta_i) / sd
                    else:
                        yk_rat = arb(_dfact(2 * k - 1)).sqrt() * _arb_half_pow_nonneg(t_i, k) * _arb_half_pow_nonneg(eta_i, k - 1) / sd
                    acc_m += fac * yk_rat
                m_hi_v = _req_finite(arb(acc_m.upper()), f"M_hi_m{m}")
                if bool(m_hi_v > M_hi[m]):
                    M_hi[m] = m_hi_v

    # On beta in [0, 1/2], subdivide each certified W_1 envelope piece (bl, bh, w_cap):
    # Here eps = 1 - b^2 - v >= 1 - w_cap >= 3/20 > 0 strictly bounded away from 0!
    N_b_sub = 8
    N_v_sub = 16
    for bl, bh, w_cap in env_specs:
        for ib in range(N_b_sub):
            b0 = bl + (bh - bl) * Q(ib, N_b_sub)
            b1 = bl + (bh - bl) * Q(ib + 1, N_b_sub)
            b_i = _q_to_arb(b0).union(_q_to_arb(b1))
            v_max_q = min(Q(1) - b0, w_cap - b0 * b0)
            if v_max_q <= 0:
                continue
            for iv in range(N_v_sub):
                v0 = v_max_q * Q(iv, N_v_sub)
                v1 = v_max_q * Q(iv + 1, N_v_sub)
                # Skip sub-boxes strictly exceeding w_cap
                if b0 * b0 + v0 > w_cap:
                    continue
                v_i = _q_to_arb(v0).union(_q_to_arb(v1))
                # eps = 1 - b^2 - v >= max(1 - w_cap, 1 - b1^2 - v1)
                eps_lo_a = max(_q_to_arb(Q(1) - w_cap), arb((1 - b_i * b_i - v_i).lower()))
                _need(bool(eps_lo_a > 0), "Non-positive eps_lo on beta <= 1/2")
                eps_i = eps_lo_a.union(arb(1))
                for m in (4, 6, 8):
                    ub_m = arb(0)
                    for k in range(0, m + 1, 2):
                        c_mk = math.comb(m, k) * _dfact(k - 1) if k > 0 else 1
                        ub_m += arb(c_mk) * (b_i ** (m - k)) * (v_i ** (k // 2))
                    rat = (ub_m - 1) / eps_i
                    v_hi = _req_finite(arb(rat.upper()), f"K_lo_m{m}")
                    if bool(v_hi > K_hi[m]):
                        K_hi[m] = v_hi
                    acc_m = arb(0)
                    se = eps_lo_a.sqrt()
                    for k in range(2, m):
                        fac = arb(math.comb(m - 1, k)) * (b_i ** (m - 1 - k))
                        yk = (arb(2).sqrt() * v_i) if k == 2 else (arb(_dfact(2 * k - 1)).sqrt() * _arb_half_pow_nonneg(v_i, k))
                        acc_m += fac * yk / se
                    m_hi_v = _req_finite(arb(acc_m.upper()), f"M_lo_m{m}")
                    if bool(m_hi_v > M_hi[m]):
                        M_hi[m] = m_hi_v

    # Step B: Combine all m in {4, 6, 8} terms and check total < 36:
    #   E[F_9(u)] - F_9(r) <= r^2 * eps * ( -(36*(1 - r^2)) + sum_{m in {4,6,8}} c_m * (t1_m + t2_m + t3_m) )
    tot = arb(0)
    per_m = {}
    for m, c_m in ((4, 126), (6, 84), (8, 9)):
        t1 = K_hi[m] * (r_a ** (m - 2))
        t2 = arb(m) * M_hi[m] * (r_a ** m)
        Am = arb(_dfact(m - 1)) ** (arb(1) / m)
        t3 = arb(0)
        for j in range(2, m + 1):
            t3 += arb(math.comb(m, j)) * (Am ** (m - j)) * (arb(m - 1) ** j) * (r_a ** (m + j - 2))
        contrib = arb(c_m) * (t1 + t2 + t3) / (1 - r_a * r_a)
        tot += contrib
        per_m[str(m)] = {
            "K_m": _fmt_arb_upper(K_hi[m], 4),
            "M_m": _fmt_arb_upper(M_hi[m], 4),
            "contrib": _fmt_arb_upper(contrib, 4),
        }
    margin = arb(36) - tot
    _req_finite(margin, "small_rho_margin")
    _need(bool(arb(margin.lower()) > 0), f"Small-rho bound failed at r<={r_max_q}: total={tot} >= 36")
    return {
        "pass": True,
        "r_max": str(r_max_q),
        "weighted_deficit_upper": _fmt_arb_upper(tot, 6),
        "margin_below_36": _fmt_arb_lower(margin, 6),
        "per_m": per_m,
    }


# ---------------------------------------------------------------------------
# Part 3: Near-dictator d(g) <= 1/32 for all rho in [3/20, 1] (pure Bonami-Beckner)
# ---------------------------------------------------------------------------

def _verify_near_dictator_tail_analytic(*, falsify: bool = False) -> dict:
    """Single closed-form exact rational 3D Bernstein + flint.arb proof that
    d(g) <= 1/32 => E[F_9(T_rho g)] <= F_9(rho) for EVERY rho in [15/16, 1)."""
    ctx.dps = 30
    c1 = Q(300) if falsify else Q(450)
    c2 = Q(1152)

    # Change variables to unit cube [0, 1]^3:
    #   s in [0, 1], u in [0, 1]  ==>  p = s*u, q = s*(1 - u)  (covers exact simplex p, q >= 0, p + q <= 1!)
    #   r in [15/16, 1]
    # Because H_r(p, q) vanishes identically at s = 0, dividing by s = p + q is an EXACT polynomial
    # in (s, u, r):
    #   poly(s, u, r) = -c1*(u*(1 - s*u) + (1 - u)*(1 - s*(1 - u))) + c2*(1 - r) - H_r(s*u, s*(1-u))/s >= 0!
    s, u, r, _ = [variable(i) for i in range(4)]
    p = s * u
    q = s * (1 - u)
    tp = r * (1 - s) + (p - q)
    tm = r * (1 - s) - (p - q)
    H_num = (F(tp, 9) + F(tm, 9)) * Q(1, 2) - F(r, 9)
    # Exact algebraic division by s (verify every term has s-degree >= 1!)
    H_div_s_dict = {}
    for mon, cf in H_num.p.items():
        _need(mon[0] >= 1, f"H_r(p, q) has nonzero s^0 term {mon}: {cf}")
        H_div_s_dict[(mon[0] - 1, mon[1], mon[2], mon[3])] = cf
    H_div_s = P(H_div_s_dict)

    rhs_div_s = -c1 * (u * (1 - p) + (1 - u) * (1 - q)) + c2 * (1 - r)
    diff_poly = rhs_div_s - H_div_s
    z = C.positive(diff_poly, [(0, 1), (0, 1), (Q(15, 16), Q(1)), (0, 0)], axes=(0, 1, 2), maxdepth=28, maxnodes=20000)
    _need(bool(z["pass"]), f"Near-dictator [15/16, 1] polynomial Bernstein proof failed: {z}")

    # Expectation step via classical Bonami-Beckner:
    #   E[p^2] <= delta^(2/(1+r^2)), E[q^2] <= delta^(2/(1+r^2)) with delta <= 1/32,
    #   (1 - r^2)/(1 + r^2) = (1 - r)*(1 + r)/(1 + r^2) >= 1 - r on [0, 1],
    #   1 - 32^(-(1-r)) >= 16*(1 - 32^(-1/16))*(1 - r) on r in [15/16, 1] (concavity of 1 - 32^(-x))!
    fac32 = arb(16) * (1 - arb(32) ** (-arb(1) / 16))
    exp_coeff = -_q_to_arb(c1) * fac32 + _q_to_arb(c2)
    _req_finite(exp_coeff, "nd_tail_exp_coeff")
    _need(bool(arb(exp_coeff.upper()) < 0), f"Near-dictator [15/16, 1] expectation check failed: {exp_coeff}")
    return {
        "pass": True,
        "R": ["15/16", "1"],
        "c1": str(c1),
        "c2": str(c2),
        "bernstein_nodes": z["nodes"],
        "bernstein_depth": z["depth"],
        "margin_per_1_minus_r": _fmt_arb_upper(exp_coeff, 4, signed=True),
    }


def verify_near_dictator_q9(certs_data: dict, *, falsify: bool = False) -> dict:
    """Verify d(g) <= 1/32 across ALL rho in [3/20, 1]:
      - [3/20, 15/16]: exact rational 3D Bernstein + arb Bonami-Beckner expectation check;
      - [15/16, 1): closed-form analytic 3D Bernstein + arb proof."""
    ctx.dps = 30
    tail_res = _verify_near_dictator_tail_analytic(falsify=falsify)
    boxes = certs_data["near_dictator_boxes"]
    _need(isinstance(boxes, list) and len(boxes) > 0, "Missing near_dictator_boxes")

    s, u, r, _ = [variable(i) for i in range(4)]
    p = s * u
    q = s * (1 - u)
    a = p - q
    tp = r * (1 - s) + a
    tm = r * (1 - s) - a
    H_num = (F(tp, 9) + F(tm, 9)) * Q(1, 2) - F(r, 9)
    H_div_s = P({(m[0] - 1, m[1], m[2], m[3]): cf for m, cf in H_num.p.items()})

    # Basis polynomials divided by s (all exact polynomials in (s, u)!):
    #   b0 = 1
    #   b1 = (p^2 + q^2)/s = s*(u^2 + (1-u)^2)
    #   b2 = (p^3 + q^3)/s = s^2*(u^3 + (1-u)^3)
    #   b3 = (p^4 + q^4)/s = s^3*(u^4 + (1-u)^4)
    #   b4 = s
    #   b5 = s^2
    #   b6 = a^2 / s = s*(2u - 1)^2
    u2_sym = u * u + (1 - u) * (1 - u)
    u3_sym = u * u * u + (1 - u) * (1 - u) * (1 - u)
    u4_sym = (u * u) * (u * u) + ((1 - u) * (1 - u)) * ((1 - u) * (1 - u))
    basis = [
        P({(0, 0, 0, 0): Q(1)}),
        s * u2_sym,
        (s * s) * u3_sym,
        (s * s * s) * u4_sym,
        s,
        s * s,
        s * ((2 * u - 1) * (2 * u - 1)),
    ]

    cur = Q(3, 20)
    d_a = arb(1) / 32
    d2_a = arb(1) / 16
    worst_gap = None
    total_nodes = 0
    for idx, bx in enumerate(boxes):
        rl = _q_exact(bx["R"][0], "nd.R[0]")
        rh = _q_exact(bx["R"][1], "nd.R[1]")
        _need(rl == cur and rh > rl, f"Near-dictator R partition gap at box {idx}: expected {cur}, got [{rl}, {rh}]")
        cur = rh
        du = [_q_exact(v, f"nd.dual[{j}]") for j, v in enumerate(bx["dual"])]
        _need(len(du) == 7 and all(v >= 0 for v in du[1:]), f"Invalid near-dictator dual at box {idx}")

        # Expectation upper bound at worst r = rh (every Bonami-Beckner bound is increasing in r,
        # since the exponents (k-1)*(1-r^2)/(1+(k-1)*r^2) are decreasing in r and base delta < 1):
        rh_a = _q_to_arb(rh)
        rh2 = rh_a * rh_a
        rhs_vec = [
            arb(1),
            d_a ** ((1 - rh2) / (1 + rh2)),
            d_a ** (2 * (1 - rh2) / (1 + 2 * rh2)),
            d_a ** (3 * (1 - rh2) / (1 + 3 * rh2)),
            d2_a ** ((1 - rh2) / (1 + rh2)),
            d2_a ** (2 * (1 - rh2) / (1 + 2 * rh2)),
            rh2,
        ]
        gap_a = arb(0)
        for cj, rj in zip(du, rhs_vec):
            gap_a += _q_to_arb(cj) * rj
        _req_finite(gap_a, f"nd_gap_{idx}")
        _need(bool(arb(gap_a.upper()) < 0), f"Near-dictator expectation gap >= 0 at box {idx}: {gap_a}")
        if worst_gap is None or bool(arb(gap_a.upper()) > worst_gap):
            worst_gap = arb(gap_a.upper())

        pp = -H_div_s
        for cj, bj in zip(du, basis):
            if cj:
                pp += cj * bj
        z = C.positive(pp, [(0, 1), (0, 1), (rl, rh), (0, 0)], axes=(0, 1, 2), maxdepth=24, maxnodes=15000)
        _need(bool(z["pass"]), f"Near-dictator Bernstein failed at box {idx} [{rl},{rh}]: {z}")
        total_nodes += z["nodes"]

    _need(cur == Q(15, 16), f"Near-dictator [3/20, 15/16] endpoint mismatch: {cur}")
    return {
        "pass": True,
        "interior_boxes": len(boxes),
        "interior_bernstein_nodes": total_nodes,
        "interior_worst_gap": _fmt_arb_upper(worst_gap, 5, signed=True),
        "tail_15_16_to_1": tail_res,
    }


# ---------------------------------------------------------------------------
# Part 5: High correlation rho in [15/16, 1] with W_1(g) <= 29/32
#   - [15/16, 99/100]: zero-Hellinger, zero-Row-97 exact_q9 section cover
#   - [99/100, 9999/10000]: 10 exact arb Courtade-Kumar [arXiv:2609.24931] intervals
#   - [9999/10000, 1): closed-form analytic Courtade-Kumar tail certificate
# ---------------------------------------------------------------------------

def _arb_max_ck_body(c2_a: arb, c3_a: arb, rl_a: arb, u_lo: Q, u_hi: Q, n_sub: int = 256) -> arb:
    """Rigorous arb UPPER bound on max_{u in [u_lo, u_hi]} [ c2*(1-u)*(1+u-rl^2) + c3*h2((1+u)/2) - (255 - F9(u)) ]
    using exact 1D interval subdivision + convexity/monotonicity enclosures."""
    rl2 = rl_a * rl_a
    # Subdivide [u_lo, u_hi] adaptively on 1D arb intervals!
    stack = []
    w = (u_hi - u_lo) / n_sub
    for i in range(n_sub):
        stack.append((u_lo + w * i, u_lo + w * (i + 1)))
    best_lo = arb(-10**9)
    g_hi = arb(-10**9)
    tol = arb(1) / (1 << 18)

    def _eval_int(a_q: Q, b_q: Q) -> arb:
        u_i = _q_to_arb(a_q).union(_q_to_arb(b_q))
        # Exact monotonic enclosure of each component:
        #   F9(u) is strictly increasing on [0, 1], so 255 - F9(u) in [255 - F9(b), 255 - F9(a)]
        #   (1 - u)*(1 + u - rl^2) = (1 - rl^2) + rl^2*u - u^2 (quadratic, vertex at rl^2/2!)
        f9_i = _f9_arb(_q_to_arb(a_q)).union(_f9_arb(_q_to_arb(b_q)))
        # Tighten quadratic via endpoints + fail-closed interval-overlap vertex check at rl^2/2
        a_a, b_a = _q_to_arb(a_q), _q_to_arb(b_q)
        qa = (1 - rl2) + rl2 * a_a - a_a ** 2
        qb = (1 - rl2) + rl2 * b_a - b_a ** 2
        q_tight = qa.union(qb)
        vtx = _req_finite(rl2 / 2, "ck_body_vtx")
        if not (bool(arb(b_a.upper()) < arb(vtx.lower())) or bool(arb(vtx.upper()) < arb(a_a.lower()))):
            q_tight = q_tight.union((1 - rl2) + rl2 * rl2 / 4)
        h2_i = _h2_nat_arb((1 + u_i) / 2)
        val = c2_a * q_tight + c3_a * h2_i - (arb(255) - f9_i)
        return _req_finite(val, "ck_body_int")

    def _eval_pt(x_q: Q) -> arb:
        x_a = _q_to_arb(x_q)
        return _req_finite(c2_a * (1 - x_a) * (1 + x_a - rl2) + c3_a * _h2_nat_arb((1 + x_a) / 2) - (arb(255) - _f9_arb(x_a)), "ck_pt")

    for a_q, b_q in stack[:]:
        vp = arb(_eval_pt(a_q).lower())
        if bool(vp > best_lo):
            best_lo = vp
    vp_end = arb(_eval_pt(u_hi).lower())
    if bool(vp_end > best_lo):
        best_lo = vp_end

    while stack:
        a_q, b_q = stack.pop()
        vi = _eval_int(a_q, b_q)
        hi = arb(vi.upper())
        if bool(hi <= best_lo):
            continue
        m_q = (a_q + b_q) / 2
        vm = arb(_eval_pt(m_q).lower())
        if bool(vm > best_lo):
            best_lo = vm
        if bool(hi - best_lo <= tol) or (b_q - a_q) <= Q(1, 1 << 34):
            if bool(hi > g_hi):
                g_hi = hi
            continue
        stack.append((a_q, m_q))
        stack.append((m_q, b_q))
    return best_lo if bool(best_lo > g_hi) else g_hi


def _verify_ck_tail_analytic(*, falsify: bool = False) -> dict:
    """Closed-form zero-float flint.arb proof via Lean-4 verified Courtade-Kumar (arXiv:2609.24931)
    that E[F_9(T_rho g)] <= F_9(rho) for EVERY rho in [9999/10000, 1) and W_1(g) <= 29/32."""
    ctx.dps = 30
    r_cut = Q(9999, 10000)
    eps_max = Q(1) - r_cut  # 1/10000
    c2_q = Q(780)
    A_q = Q(500) if falsify else Q(650)
    eta0_q = Q(1, 100)  # split u in [0, 99/100] and u = 1 - eta in [99/100, 1]
    W_a = _q_to_arb(Q(29, 32))

    # For EVERY eps = 1 - r in (0, 1/10000]:
    #   c3(eps) = A / ln(2 / eps) <= A / ln(20000) =: c3_max!
    eps_max_a = _q_to_arb(eps_max)
    c2_a = _q_to_arb(c2_q)
    A_a = _q_to_arb(A_q)
    c3_max = A_a / (arb(2) / eps_max_a).log()
    _req_finite(c3_max, "ck_tail_c3_max")

    # 1. On u in [0, 99/100]: since r >= r_cut and c3(eps) <= c3_max,
    #      c2*(1-u)*(1+u-r^2) + c3(eps)*h2((1+u)/2) - (255 - F9(u))
    #      <= c2*(1-u)*(1+u-r_cut^2) + c3_max*h2((1+u)/2) - (255 - F9(u)) <= body_max!
    body_max = _arb_max_ck_body(c2_a, c3_max, _q_to_arb(r_cut), Q(0), Q(1) - eta0_q, n_sub=256)
    _need(bool(arb(body_max.upper()) <= 0), f"CK analytic tail body failed: max={body_max} > 0")

    # 2. On u = 1 - eta with eta in [0, 1/100]:
    #    Check by exact rational polynomial that 255 - F9(1 - eta) >= 1152*eta - 2880*eta^2 on [0, 1/100]!
    et, _, _, _ = [variable(i) for i in range(4)]
    p_eta = (Q(255) - F(1 - et, 9)) - (Q(1152) * et - Q(2880) * et * et)
    # Exact Taylor expansion: 255 - F9(1 - et) = 1152*et - 2304*et^2 + 2688*et^3 - 2016*et^4 + ...
    # (conservatively bounded below by 1152*et - 2880*et^2 on [0, 1/100] via exact Bernstein below).
    z_et = C.positive(p_eta, [(0, eta0_q), (0, 0), (0, 0), (0, 0)], axes=(0,), maxdepth=16, maxnodes=2000)
    _need(bool(z_et["pass"]), f"Taylor lower bound on 255 - F9(1 - eta) failed: {z_et}")

    #    And (1-u)*(1+u-r^2) = eta*(2 - eta - r^2) <= eta*(1 + 2*eps_max),
    #    and h2(1 - eta/2) = h2(eta/2) <= (eta/2)*(ln(2/eta) + 1) (since -(1-p)ln(1-p) <= p on [0, 1]!).
    #    Hence for alpha := 1152 - 2880*eta0 - c2*(1 + 2*eps_max):
    #      c2*(1-u)*(1+u-r^2) + c3*h2((1+u)/2) - (255 - F9(u))
    #      <= c3*(eta/2)*(ln(2/eta) + 1) - alpha*eta  <=  c3 * exp(-2*alpha / c3) =: nu(eps)!
    alpha = arb(1152) - arb(2880) * _q_to_arb(eta0_q) - c2_a * (1 + 2 * eps_max_a)
    _need(bool(arb(alpha.lower()) > 0), f"Non-positive alpha={alpha}")
    gamma = (2 * alpha) / A_a  # exponent on (eps/2)^gamma
    _need(bool(arb((gamma - 1).lower()) > 0), f"Tail exponent gamma={gamma} <= 1")

    #    Since gamma > 1 and eps <= eps_max:
    #      nu(eps) / eps = (A / ln(2/eps)) * (eps/2)^gamma / eps = (A / (2 * ln(2/eps))) * (eps/2)^(gamma - 1)
    #      is STRICTLY INCREASING in eps on (0, eps_max], hence <= its value at eps = eps_max!
    nu_div_eps_hi = (A_a / (2 * (arb(2) / eps_max_a).log())) * ((eps_max_a / 2) ** (gamma - 1))
    #    Also h2((1+r)/2) = h2(eps/2) >= (eps/2)*ln(2/eps), so c3(eps)*h2((1+r)/2)/eps >= A/2!
    #    And (255 - F9(r))/(1 - r) <= F9'(1) = 1152 (by convexity of F9 on [0, 1]!),
    #    and 1 + r - W*r^2 >= 2 - W = 35/32 on [r_cut, 1] (decreasing in r for r > 16/29)!
    margin_per_eps = c2_a * (2 - W_a) + A_a / 2 - nu_div_eps_hi - arb(1152)
    _req_finite(margin_per_eps, "ck_tail_margin")
    _need(bool(arb(margin_per_eps.lower()) > 0), f"CK analytic tail margin <= 0: {margin_per_eps}")
    return {
        "pass": True,
        "R": [str(r_cut), "1"],
        "c2": str(c2_q),
        "A": str(A_q),
        "gamma": _fmt_arb_lower(gamma, 4),
        "body_max_upper": _fmt_arb_upper(body_max, 4, signed=True),
        "nu_div_eps_upper": _fmt_arb_upper(nu_div_eps_hi, 4),
        "margin_per_1_minus_r_lower": _fmt_arb_lower(margin_per_eps, 4, signed=True),
    }


def verify_high_rho_ck_intervals(certs_data: dict, *, falsify: bool = False) -> dict:
    """Verify the discrete Courtade-Kumar (arXiv:2609.24931) intervals covering [99/100, 9999/10000]
    and the closed-form analytic tail on [9999/10000, 1)."""
    ctx.dps = 30
    tail_res = _verify_ck_tail_analytic(falsify=falsify)
    boxes = certs_data["high_rho_ck_boxes"]
    _need(isinstance(boxes, list) and len(boxes) > 0, "Missing high_rho_ck_boxes")
    W_a = _q_to_arb(Q(29, 32))
    cur = Q(99, 100)
    worst_margin = None
    for idx, bx in enumerate(boxes):
        rl = _q_exact(bx["R"][0], "ck.R[0]")
        rh = _q_exact(bx["R"][1], "ck.R[1]")
        _need(rl == cur and rh > rl, f"CK partition gap at {idx}: expected {cur}, got [{rl},{rh}]")
        cur = rh
        c2_q = _q_exact(bx["c2"], "ck.c2")
        c3_q = _q_exact(bx["c3"], "ck.c3")
        _need(c2_q >= 0 and c3_q >= 0, f"Negative CK dual at {idx}")
        rl_a, rh_a = _q_to_arb(rl), _q_to_arb(rh)
        c2_a, c3_a = _q_to_arb(c2_q), _q_to_arb(c3_q)

        # Rigorous arb UPPER bound on dnu = max_{u in [0, 1]} [ c2*(1-u)*(1+u-rl^2) + c3*h2((1+u)/2) - (255-F9(u)) ]
        # Split [0, 1] at u = 1 - 10^(-8) and use analytic bound on [1 - 10^(-8), 1] (zero log(0) singularity!)
        eta_tiny = Q(1, 10**8)
        dnu_body = _arb_max_ck_body(c2_a, c3_a, rl_a, Q(0), Q(1) - eta_tiny, n_sub=128)
        # On eta in [0, 10^-8]: c2*(1-u)*(1+u-rl^2) + c3*h2(eta/2) - (255-F9(1-eta))
        #   <= c2*eta*(2 - rl^2) + c3*(eta/2)*(ln(2/eta)+1) - (1152*eta - 2880*eta^2)
        et_a = _q_to_arb(eta_tiny)
        dnu_tiny = c2_a * et_a * (2 - rl_a * rl_a) + c3_a * (et_a / 2) * ((arb(2) / et_a).log() + 1)
        dnu = dnu_body if bool(arb(dnu_body.upper()) >= arb(dnu_tiny.upper())) else dnu_tiny
        dnu_hi = arb(dnu.upper())
        if bool(dnu_hi < 0):
            dnu_hi = arb(0)

        # Monotonicity on [rl, rh] (all proved on [99/100, 1)):
        #   1 + r - W*r^2 >= 1 + rh - W*rh^2
        #   h2((1+r)/2)/(1-r) >= h2((1+rl)/2)/(1-rl)
        #   (255 - F9(r))/(1-r) <= (255 - F9(rh))/(1-rh)
        margin = (
            c2_a * (1 + rh_a - W_a * rh_a * rh_a)
            + c3_a * _h2_nat_arb((1 + rl_a) / 2) / (1 - rl_a)
            - dnu_hi / (1 - rh_a)
            - (arb(255) - _f9_arb(rh_a)) / (1 - rh_a)
        )
        _req_finite(margin, f"ck_margin_{idx}")
        _need(bool(arb(margin.lower()) > 0), f"CK interval {idx} [{rl},{rh}] failed: margin/eps={margin}")
        if worst_margin is None or bool(arb(margin.lower()) < worst_margin):
            worst_margin = arb(margin.lower())

    _need(cur == Q(9999, 10000), f"CK interval endpoint mismatch: {cur}")
    return {
        "pass": True,
        "ck_intervals": len(boxes),
        "ck_worst_margin_per_eps": _fmt_arb_lower(worst_margin, 4, signed=True),
        "tail_9999_to_1": tail_res,
    }


# ---------------------------------------------------------------------------
# Part 4a/4c: Small W_1 <= 2/5 scalar exact arb/Bernstein certificates on
#             [3/20, 1/4] and [42/100, 99/100] (ZERO Hellinger!)
# ---------------------------------------------------------------------------

def _verify_small_w1_scalar_box(
    bx: dict, anchors_cache: dict, u_cache: dict | None = None, *, falsify: bool = False
) -> dict:
    """Verify one scalar W_1(g) <= 2/5 dual interval [r_lo, r_hi] in exact arb + Bernstein."""
    ctx.dps = 30
    import certify_phi_ell_global as CPE

    rl = _q_exact(bx["R"][0], "sw1.R[0]")
    rh = _q_exact(bx["R"][1], "sw1.R[1]")
    _need(Q(0) <= rl < rh <= Q(1), f"Invalid small_w1 R interval: [{rl}, {rh}]")
    W_q = Q(2, 5)
    nu = _q_exact(bx["nu"], "sw1.nu")
    c_u2 = _q_exact(bx["c_u2"], "sw1.c_u2")
    c_diff = _q_exact(bx["c_diff"], "sw1.c_diff")
    _need(c_u2 >= 0 and c_diff >= 0, "Negative scalar dual in small_w1")
    if falsify:
        nu -= Q(10)

    # Polynomial/hypercontractive powers u^m (valid when (m-1)*rh^2 <= 1)
    pow_terms = [(int(it["m"]), _q_exact(it["w"], "sw1.pow.w")) for it in bx.get("powers", [])]
    for m, w in pow_terms:
        _need(m in (4, 6, 8) and w >= 0, f"Invalid power term {(m, w)}")
        _need((m - 1) * rh * rh <= Q(1), f"Hypercontractive power m={m} invalid at rh={rh}")

    # Optional Lorenz hinge cuts from an already-verified ell_exp anchor (r_anc >= rh)
    lor_terms = [(_q_exact(it["tau"], "sw1.lor.tau"), _q_exact(it["w"], "sw1.lor.w")) for it in bx.get("lorenz", [])]
    anc_rel = bx.get("anchor")
    lor_rhs_total = arb(0)
    if lor_terms:
        _need(isinstance(anc_rel, str) and anc_rel, "Missing anchor for small_w1 Lorenz cuts")
        if anc_rel not in anchors_cache:
            import exact_q9 as EQ9
            if anc_rel in EQ9._PREVERIFIED_ELL_ANCHORS:
                anchors_cache[anc_rel] = EQ9._PREVERIFIED_ELL_ANCHORS[anc_rel]
            else:
                ap = (BASE_DIR / anc_rel).resolve()
                _need(BASE_DIR in ap.parents and ap.exists(), f"Invalid exterior anchor path: {anc_rel}")
                _need(CPE.verify_ell_cert_json(ap), f"Anchor verification failed: {anc_rel}")
                ad = json.loads(ap.read_text())
                sp_anc = CPE.parse_ell_spec(ad["spec"])
                _, rsb_anc, _, _ = CPE.verify_ell_cutoffs(sp_anc)
                anchors_cache[anc_rel] = (sp_anc, rsb_anc)
        sp, rsb_q = anchors_cache[anc_rel]
        _need(sp["r_q"] >= rh, f"Anchor r={sp['r_q']} < rh={rh}")
        for tau_q, w_q in lor_terms:
            _need(Q(1, 2) <= tau_q < Q(1) and w_q >= 0, f"Invalid Lorenz term {(tau_q, w_q)}")
            uk = (anc_rel, tau_q)
            if u_cache is not None and uk in u_cache:
                u_rhs = u_cache[uk]
            else:
                u_rhs = CPE.certify_U_ell_box_arb(sp, rsb_q, tau_q, Q(1, 2), Q(1, 2))
                if u_cache is not None:
                    u_cache[uk] = u_rhs
            lor_rhs_total += _q_to_arb(w_q * u_rhs)

    # Expectation upper bound valid for ALL r in [rl, rh] and ALL W_1 in [0, 2/5]:
    #   E[u^2] <= W*rh^2 + (1-W)*rh^4  (increasing in W and r)
    #   E[u^2 - rh^2*|u|] <= E[u^2 - r^2*|u|] <= W * max_{r in [rl, rh]} r^2*(1-r)
    #     (note r^2*(1-r) has max on [0, 1] at r = 2/3!)
    r2_1mr_max = max(rl * rl * (1 - rl), rh * rh * (1 - rh))
    if rl <= Q(2, 3) <= rh:
        r2_1mr_max = max(r2_1mr_max, Q(4, 27))
    rhs_a = (
        _q_to_arb(nu)
        + _q_to_arb(c_u2 * (W_q * rh * rh + (1 - W_q) * (rh ** 4)))
        + _q_to_arb(c_diff * W_q * r2_1mr_max)
        + lor_rhs_total
    )
    for m, w_q in pow_terms:
        s2_m = _q_to_arb((m - 1) * rh * rh * W_q + ((m - 1) ** 2) * (rh ** 4) * (1 - W_q))
        rhs_a += _q_to_arb(w_q) * (s2_m ** (arb(m) / 2))

    gap_a = rhs_a - _f9_arb(_q_to_arb(rl))
    _req_finite(gap_a, "small_w1_gap")
    _need(bool(arb(gap_a.upper()) < 0), f"small_w1 expectation gap >= 0 on [{rl},{rh}]: {gap_a}")

    # Pointwise check on u in [0, 1]: split [0, 1] at exact hinge knots 2*tau - 1 in [0, 1]
    # so EVERY segment is a pure 1D exact rational polynomial verified by C.positive!
    knots = sorted(set([Q(0), Q(1)] + [2 * tau_q - 1 for tau_q, w_q in lor_terms if w_q > 0]))
    u_v = variable(0)
    base_p = nu + c_u2 * (u_v * u_v) + c_diff * (u_v * u_v - (rh * rh) * u_v) - F(u_v, 9)
    for m, w_q in pow_terms:
        if w_q:
            base_p += w_q * (u_v ** m)
    tot_nodes = 0
    for k_i in range(len(knots) - 1):
        ua, ub = knots[k_i], knots[k_i + 1]
        pp_seg = base_p
        # On [ua, ub] subset [0, 1], (1 - u)/2 - tau <= 0 always (since tau >= 1/2, u >= 0),
        # and (1 + u)/2 - tau >= 0 iff u >= 2*tau - 1 <= ua!
        for tau_q, w_q in lor_terms:
            if w_q > 0 and (2 * tau_q - 1) <= ua:
                pp_seg += (w_q * Q(1, 2)) * ((1 + u_v) * Q(1, 2) - tau_q)
        z = C.positive(pp_seg, [(ua, ub), (0, 0), (0, 0), (0, 0)], axes=(0,), maxdepth=28, maxnodes=10000)
        _need(bool(z["pass"]), f"small_w1 pointwise Bernstein failed on [{rl},{rh}] seg [{ua},{ub}]: {z}")
        tot_nodes += z["nodes"]
    return {"R": [str(rl), str(rh)], "gap": float(gap_a.upper()), "gap_upper_arb": arb(gap_a.upper()), "nodes": tot_nodes}


# ---------------------------------------------------------------------------
# Section-coupling sub-cover verifier for:
#   - [1/4, 42/100] x {B^2 + V <= 2/5}   (zero Hellinger, zero lam[6], zero Row 97)
#   - [15/16, 99/100] x [0, 15/16] x [0, 29/32]  (zero Hellinger, zero Row 97)
# ---------------------------------------------------------------------------

def _verify_subcover_bv_group(args):
    group, forbid_w1_floor = args
    import exact_q9 as EQ9
    out = []
    for idx, cert in group:
        _need(type(cert.get("q")) is int and cert.get("q") == 9, f"Subcover leaf {idx} has q != 9: {cert.get('q')!r}")
        if "excluded" in cert:
            ex = cert["excluded"]
            if forbid_w1_floor:
                if ex == "w1_gt_2_5":
                    rl, rh = _q_exact(cert["R"][0], "cert.R[0]"), _q_exact(cert["R"][1], "cert.R[1]")
                    bl, bh = _q_exact(cert["B"][0], "cert.B[0]"), _q_exact(cert["B"][1], "cert.B[1]")
                    vl, vh = _q_exact(cert["V"][0], "cert.V[0]"), _q_exact(cert["V"][1], "cert.V[1]")
                    r0 = _q_exact(cert["r0"], "cert.r0")
                    _need(
                        Q(1, 4) <= rl <= rh <= r0 <= Q(42, 100)
                        and Q(0) <= bl <= bh <= Q(15, 16)
                        and Q(0) <= vl <= vh <= Q(29, 32),
                        f"Invalid box bounds on w1_gt_2_5 leaf {idx}: R={[rl, rh]}, B={[bl, bh]}, V={[vl, vh]}, r0={r0}",
                    )
                    _need(bl * bl + vl > Q(2, 5), f"False w1_gt_2_5 exclusion on leaf {idx}")
                    out.append((idx, True, None))
                    continue
                _need(ex in ("source_parseval", "fourier_w1d"), f"Disallowed exclusion {ex!r} in W_1<=2/5 subcover")
            else:
                _need(ex in EQ9.LEGAL_EXCLUSIONS, f"Unknown/disallowed exclusion {ex!r} on leaf {idx}")
            res = EQ9.verify(cert)
            _need(bool(res["pass"]), f"Excluded leaf {idx} failed: {res}")
            out.append((idx, True, None))
        else:
            la = [_q_exact(x) for x in cert["lam"]]
            _need(len(la) == EQ9.N_FIXED_LAM, f"Bad lam length on leaf {idx}: {len(la)}")
            for j in EQ9.FORBIDDEN_ROWS:
                _need(la[j] == 0, f"Forbidden row lam[{j}] != 0 on leaf {idx}")
            if forbid_w1_floor:
                _need(la[5] == 0 and la[6] == 0 and all(la[j] == 0 for j in range(76, 97)), f"Forbidden W1 row on leaf {idx}")
            res = EQ9.verify(cert)
            _need(bool(res["pass"]), f"Certified leaf {idx} failed: {res}")
            gq = _q_exact(res["expectation"]["upper_gap"])
            _need(gq < 0, f"Non-negative gap on leaf {idx}: {gq}")
            out.append((idx, False, str(gq)))
    return out


def _verify_section_subcover(cover_path: Path, expected_R: tuple[Q, Q], *, forbid_w1_floor: bool = False, workers: int = 1) -> dict:
    """Verify an exact_q9 section-coupling sub-cover tree with ZERO Hellinger and ZERO Row 97."""
    import collections
    import multiprocessing as mp
    import exact_q9 as EQ9
    import certify_phi_ell_global as CPE

    data = json.loads(cover_path.read_text(), parse_float=_reject_json_float)
    dom = data["domain"]
    R_dom = (_q_exact(dom["R"][0]), _q_exact(dom["R"][1]))
    B_dom = (_q_exact(dom["B"][0]), _q_exact(dom["B"][1]))
    V_dom = (_q_exact(dom["V"][0]), _q_exact(dom["V"][1]))
    _need(R_dom == expected_R, f"Subcover R mismatch in {cover_path.name}: {R_dom} != {expected_R}")
    if forbid_w1_floor:
        _need(B_dom[0] == 0 and B_dom[1] * B_dom[1] >= Q(2, 5), f"Subcover B mismatch in {cover_path.name}: {B_dom}")
        _need(V_dom == (Q(0), Q(2, 5)), f"Subcover V mismatch in {cover_path.name}: {V_dom}")
    else:
        _need(B_dom == (Q(0), Q(15, 16)) and V_dom == (Q(0), Q(29, 32)), f"Subcover B/V mismatch in {cover_path.name}: {B_dom}, {V_dom}")

    # Verify exact root grid tiling of R_dom x B_dom x V_dom
    roots = data["roots"]
    _need(isinstance(roots, list) and len(roots) > 0, f"Empty roots in {cover_path.name}")
    vol_tot = (R_dom[1] - R_dom[0]) * (B_dom[1] - B_dom[0]) * (V_dom[1] - V_dom[0])
    leaves = []

    def _walk(nd, r_exp, b_exp, v_exp):
        r_b = (_q_exact(nd["R"][0]), _q_exact(nd["R"][1]))
        b_b = (_q_exact(nd["B"][0]), _q_exact(nd["B"][1]))
        v_b = (_q_exact(nd["V"][0]), _q_exact(nd["V"][1]))
        _need(r_b == r_exp and b_b == b_exp and v_b == v_exp, f"Tree box mismatch in {cover_path.name}")
        st = nd["status"]
        if st == "split":
            ax = nd["axis"]
            c0, c1 = nd["children"]
            if ax == "R":
                m = _q_exact(c0["R"][1])
                _need(r_b[0] < m < r_b[1], "Bad R split")
                _walk(c0, (r_b[0], m), b_b, v_b)
                _walk(c1, (m, r_b[1]), b_b, v_b)
            elif ax == "B":
                m = _q_exact(c0["B"][1])
                _need(b_b[0] < m < b_b[1], "Bad B split")
                _walk(c0, r_b, (b_b[0], m), v_b)
                _walk(c1, r_b, (m, b_b[1]), v_b)
            elif ax == "V":
                m = _q_exact(c0["V"][1])
                _need(v_b[0] < m < v_b[1], "Bad V split")
                _walk(c0, r_b, b_b, (v_b[0], m))
                _walk(c1, r_b, b_b, (m, v_b[1]))
            else:
                raise ArithmeticError(f"Unknown split axis {ax!r}")
        elif st in ("certified", "excluded"):
            cert = nd.get("cert")
            _need(isinstance(cert, dict), f"Missing leaf cert dict in {cover_path.name}")
            _need(type(cert.get("q")) is int and cert.get("q") == 9, f"Leaf cert q != 9 in {cover_path.name}: {cert.get('q')!r}")
            _need(
                (st == "excluded") == ("excluded" in cert),
                f"Leaf status/cert mismatch in {cover_path.name}: status={st!r}, has_excluded={'excluded' in cert}",
            )
            for ax_name, (n_lo, n_hi) in (("R", r_b), ("B", b_b), ("V", v_b)):
                c_pair = cert.get(ax_name)
                _need(
                    isinstance(c_pair, (list, tuple)) and len(c_pair) == 2,
                    f"Missing/invalid cert[{ax_name}] in {cover_path.name}",
                )
                c_lo = _q_exact(c_pair[0], f"cert.{ax_name}[0]")
                c_hi = _q_exact(c_pair[1], f"cert.{ax_name}[1]")
                _need(
                    c_lo <= n_lo <= n_hi <= c_hi,
                    f"Leaf cert fails to contain tree box on {ax_name} in {cover_path.name}: "
                    f"[{c_lo},{c_hi}] vs [{n_lo},{n_hi}]",
                )
            leaves.append(cert)
        else:
            raise ArithmeticError(f"Unresolved node status {st!r} in {cover_path.name}")

    # Check exact non-overlapping root grid via sorted coordinate cuts
    r_cuts = sorted({_q_exact(rt["R"][0]) for rt in roots} | {_q_exact(rt["R"][1]) for rt in roots})
    b_cuts = sorted({_q_exact(rt["B"][0]) for rt in roots} | {_q_exact(rt["B"][1]) for rt in roots})
    v_cuts = sorted({_q_exact(rt["V"][0]) for rt in roots} | {_q_exact(rt["V"][1]) for rt in roots})
    _need(r_cuts[0] == R_dom[0] and r_cuts[-1] == R_dom[1], "Root R cuts mismatch")
    _need(b_cuts[0] == B_dom[0] and b_cuts[-1] == B_dom[1], "Root B cuts mismatch")
    _need(v_cuts[0] == V_dom[0] and v_cuts[-1] == V_dom[1], "Root V cuts mismatch")
    expected_cells = {
        ((r_cuts[i], r_cuts[i + 1]), (b_cuts[j], b_cuts[j + 1]), (v_cuts[k], v_cuts[k + 1]))
        for i in range(len(r_cuts) - 1)
        for j in range(len(b_cuts) - 1)
        for k in range(len(v_cuts) - 1)
    }
    seen_cells = set()
    vol_sum = Q(0)
    for rt in roots:
        rc = (_q_exact(rt["R"][0]), _q_exact(rt["R"][1]))
        bc = (_q_exact(rt["B"][0]), _q_exact(rt["B"][1]))
        vc = (_q_exact(rt["V"][0]), _q_exact(rt["V"][1]))
        cell = (rc, bc, vc)
        _need(cell in expected_cells and cell not in seen_cells, f"Duplicate/misaligned root cell {cell}")
        seen_cells.add(cell)
        vol_sum += (rc[1] - rc[0]) * (bc[1] - bc[0]) * (vc[1] - vc[0])
        _walk(rt["tree"], rc, bc, vc)
    _need(seen_cells == expected_cells and vol_sum == vol_tot, "Incomplete root tiling")

    # Pre-verify any anchors used by subcover leaves before fork()
    anc_paths = sorted({c["anchor"]["cert"] for c in leaves if "anchor" in c})
    for ap_rel in anc_paths:
        if ap_rel not in EQ9._PREVERIFIED_ELL_ANCHORS:
            ap = (BASE_DIR / ap_rel).resolve()
            _need(BASE_DIR in ap.parents and ap.exists(), f"Invalid subcover anchor: {ap_rel}")
            _need(CPE.verify_ell_cert_json(ap), f"Subcover anchor failed: {ap_rel}")
            ad = json.loads(ap.read_text())
            sp = CPE.parse_ell_spec(ad["spec"])
            _, rsb, _, _ = CPE.verify_ell_cutoffs(sp)
            EQ9._PREVERIFIED_ELL_ANCHORS[ap_rel] = (sp, rsb)

    # Verify every leaf strictly under exact_q9.verify (canonical BV-grouped, parallel when workers > 1)
    bv_map = collections.defaultdict(list)
    for idx, cert in enumerate(leaves):
        bv_key = (
            str(_q_exact(cert["B"][0])), str(_q_exact(cert["B"][1])),
            str(_q_exact(cert["V"][0])), str(_q_exact(cert["V"][1])),
        )
        bv_map[bv_key].append((idx, cert))
    groups = [(bv_map[k], forbid_w1_floor) for k in sorted(bv_map.keys(), key=lambda k: (-len(bv_map[k]), k))]

    if workers > 1 and len(groups) > 1:
        with mp.Pool(processes=min(workers, len(groups))) as pool:
            all_res = [item for grp in pool.map(_verify_subcover_bv_group, groups) for item in grp]
    else:
        all_res = [item for grp in map(_verify_subcover_bv_group, groups) for item in grp]

    n_cert = n_excl = 0
    worst_gap = None
    for _, is_excl, gap_s in all_res:
        if is_excl:
            n_excl += 1
        else:
            gq = _q_exact(gap_s)
            if worst_gap is None or gq > worst_gap:
                worst_gap = gq
            n_cert += 1

    return {
        "pass": True,
        "file": cover_path.name,
        "R": [str(expected_R[0]), str(expected_R[1])],
        "leaves": len(leaves),
        "certified": n_cert,
        "excluded": n_excl,
        "worst_gap": f"{float(worst_gap):+.4e}" if worst_gap is not None else None,
    }


def verify_all_exterior(*, skip_section_subcovers: bool = False, falsify: bool = False, workers: int = 1) -> dict:
    """Run all five Lemma 1.2(3) exterior q = 9 zero-float verifications."""
    t0 = time.time()
    certs_path = BASE_DIR / "exterior_q9_certs.json"
    _need(certs_path.exists(), f"Missing {certs_path}")
    certs_data = json.loads(certs_path.read_text(), parse_float=_reject_json_float)

    if falsify:
        # Run negative-control falsification across every exterior module!
        for name, fn in (
            ("structural_w1_cap", lambda: verify_structural_w1_cap(falsify=True)),
            ("small_rho_q9", lambda: verify_small_rho_q9(verify_structural_w1_cap()["envelope"], falsify=True)),
            ("near_dictator_tail", lambda: _verify_near_dictator_tail_analytic(falsify=True)),
            ("high_rho_ck_tail", lambda: _verify_ck_tail_analytic(falsify=True)),
        ):
            try:
                fn()
                raise SystemExit(f"ERROR: exterior falsification {name} failed to reject!")
            except ArithmeticError as e:
                print(f"   [EXTERIOR FALSIFY OK] {name} rejected: {e}", flush=True)
        # Also test scalar small_w1 negative controls (tampered nu & reversed negative-rho chain)
        try:
            _verify_small_w1_scalar_box(certs_data["small_w1_low_boxes"][0], {}, falsify=True)
            raise SystemExit("ERROR: exterior falsification small_w1 failed to reject!")
        except ArithmeticError as e:
            print(f"   [EXTERIOR FALSIFY OK] small_w1_scalar rejected: {e}", flush=True)
        for rev_lbl, rev_r in (("reversed_neg_rho", ["3/20", "-1/6"]), ("neg_to_pos_rho", ["-1/6", "7/40"])):
            bad_sw1 = json.loads(json.dumps(certs_data["small_w1_low_boxes"][0]))
            bad_sw1["R"] = rev_r
            try:
                _verify_small_w1_scalar_box(bad_sw1, {})
                raise SystemExit(f"ERROR: exterior falsification {rev_lbl} failed to reject!")
            except ArithmeticError as e:
                print(f"   [EXTERIOR FALSIFY OK] {rev_lbl} rejected: {e}", flush=True)
        # Subcover negative controls (unbound box / q!=9 / negative bl in w1_gt_2_5 / bogus exclusion / forbidden Row 69)
        p_w1 = BASE_DIR / "exterior_w1_mid_cover.json"
        if p_w1.exists():
            w1_raw = json.loads(p_w1.read_text(), parse_float=_reject_json_float)
            def _first_leaf_node(nd):
                return nd if nd["status"] != "split" else _first_leaf_node(nd["children"][0])
            def _first_cert_leaf(nd):
                if nd["status"] == "certified":
                    return nd
                if nd["status"] == "split":
                    return _first_cert_leaf(nd["children"][0]) or _first_cert_leaf(nd["children"][1])
                return None
            sub_cases = []
            # (a) unbound cert box + q=999
            c_a = json.loads(json.dumps(w1_raw))
            lf_a = _first_leaf_node(c_a["roots"][0]["tree"])
            lf_a["status"] = "excluded"
            lf_a["cert"] = {
                "q": 999, "R": ["1/4", "42/100"], "B": ["13/20", "13/20"], "V": ["0", "0"],
                "r0": "42/100", "excluded": "w1_gt_2_5",
            }
            sub_cases.append(("subcover_unbound_q999", c_a, (Q(1, 4), Q(42, 100)), True))
            # (b) negative bl in w1_gt_2_5 (replace all root trees so rejection is tested end-to-end immediately)
            c_b = json.loads(json.dumps(w1_raw))
            for rt in c_b["roots"]:
                rt["tree"] = {
                    "status": "excluded", "R": rt["R"], "B": rt["B"], "V": rt["V"],
                    "cert": {
                        "q": 9, "R": rt["R"], "B": ["-1", rt["B"][1]], "V": rt["V"],
                        "r0": rt["R"][1], "excluded": "w1_gt_2_5",
                    },
                }
            sub_cases.append(("subcover_negative_bl_w1_gt_2_5", c_b, (Q(1, 4), Q(42, 100)), True))
            # (c) bogus exclusion string on certified leaf (tested directly via _verify_subcover_bv_group)
            cert_nd = None
            for rt in w1_raw["roots"]:
                cert_nd = _first_cert_leaf(rt["tree"])
                if cert_nd is not None:
                    break
            _need(cert_nd is not None, "Expected at least one certified leaf in exterior_w1_mid_cover.json")
            bad_bogus = json.loads(json.dumps(cert_nd["cert"]))
            bad_bogus["excluded"] = "BOGUS_NOT_AN_EXCLUSION"
            try:
                _verify_subcover_bv_group(([(0, bad_bogus)], False))
                raise SystemExit("ERROR: exterior falsification bogus exclusion failed to reject!")
            except ArithmeticError as e:
                print(f"   [EXTERIOR FALSIFY OK] subcover_bogus_exclusion rejected: {e}", flush=True)
            # (d) forbidden disabled Row 69 on certified subcover leaf
            bad_r69 = json.loads(json.dumps(cert_nd["cert"]))
            bad_r69["lam"][69] = "1/1000000"
            try:
                _verify_subcover_bv_group(([(0, bad_r69)], True))
                raise SystemExit("ERROR: exterior falsification forbidden lam[69] failed to reject!")
            except ArithmeticError as e:
                print(f"   [EXTERIOR FALSIFY OK] subcover_forbidden_lam69 rejected: {e}", flush=True)
            for sc_lbl, sc_obj, sc_r, sc_fw1 in sub_cases:
                with tempfile.NamedTemporaryFile("w", suffix=".json", delete=False) as tf:
                    json.dump(sc_obj, tf)
                    tf_p = Path(tf.name)
                try:
                    try:
                        _verify_section_subcover(tf_p, sc_r, forbid_w1_floor=sc_fw1, workers=1)
                        raise SystemExit(f"ERROR: exterior falsification {sc_lbl} failed to reject!")
                    except ArithmeticError as e:
                        print(f"   [EXTERIOR FALSIFY OK] {sc_lbl} rejected: {e}", flush=True)
                finally:
                    tf_p.unlink(missing_ok=True)
        return {"pass": True, "falsify_all_rejected": True}

    r1 = verify_structural_w1_cap()
    r2 = verify_small_rho_q9(r1["envelope"])
    r3 = verify_near_dictator_q9(certs_data)

    # Part 4: Small W_1 <= 2/5 on [3/20, 1/4], [1/4, 42/100], [42/100, 99/100]
    anc_cache = {}
    u_cache = {}
    sw1_low = []
    cur = Q(3, 20)
    for bx in certs_data["small_w1_low_boxes"]:
        rl_bx, rh_bx = _q_exact(bx["R"][0], "sw1_low.R[0]"), _q_exact(bx["R"][1], "sw1_low.R[1]")
        _need(rl_bx == cur and rh_bx > rl_bx, f"small_w1_low gap/order at {cur}: [{rl_bx}, {rh_bx}]")
        sw1_low.append(_verify_small_w1_scalar_box(bx, anc_cache, u_cache))
        cur = rh_bx
    _need(cur == Q(1, 4), f"small_w1_low endpoint {cur} != 1/4")

    sw1_high = []
    cur = Q(42, 100)
    for bx in certs_data["small_w1_high_boxes"]:
        rl_bx, rh_bx = _q_exact(bx["R"][0], "sw1_high.R[0]"), _q_exact(bx["R"][1], "sw1_high.R[1]")
        _need(rl_bx == cur and rh_bx > rl_bx, f"small_w1_high gap/order at {cur}: [{rl_bx}, {rh_bx}]")
        sw1_high.append(_verify_small_w1_scalar_box(bx, anc_cache, u_cache))
        cur = rh_bx
    _need(cur == Q(99, 100), f"small_w1_high endpoint {cur} != 99/100")

    r5_ck = verify_high_rho_ck_intervals(certs_data)

    r4_mid = None
    r5_mid = None
    if not skip_section_subcovers:
        p_w1 = BASE_DIR / "exterior_w1_mid_cover.json"
        p_hr = BASE_DIR / "exterior_high_rho_cover.json"
        _need(p_w1.exists(), f"Missing {p_w1}")
        _need(p_hr.exists(), f"Missing {p_hr}")
        r4_mid = _verify_section_subcover(p_w1, (Q(1, 4), Q(42, 100)), forbid_w1_floor=True, workers=workers)
        r5_mid = _verify_section_subcover(p_hr, (Q(15, 16), Q(99, 100)), forbid_w1_floor=False, workers=workers)

    def _max_arb(vals: list[arb]) -> arb:
        best = vals[0]
        for v in vals[1:]:
            if bool(v > best):
                best = v
        return best

    return {
        "pass": True,
        "structural_w1_cap": {k: v for k, v in r1.items() if k != "envelope"},
        "small_rho_0_to_3_20": r2,
        "near_dictator_3_20_to_1": r3,
        "small_w1_3_20_to_99_100": {
            "low_scalar_boxes": len(sw1_low),
            "low_worst_gap": _fmt_arb_upper(_max_arb([x["gap_upper_arb"] for x in sw1_low]), 4, signed=True),
            "mid_section_cover": r4_mid,
            "high_scalar_boxes": len(sw1_high),
            "high_worst_gap": _fmt_arb_upper(_max_arb([x["gap_upper_arb"] for x in sw1_high]), 4, signed=True),
        },
        "high_rho_15_16_to_1": {
            "mid_section_cover": r5_mid,
            "courtade_kumar_99_100_to_1": r5_ck,
        },
        "wall_sec": round(time.time() - t0, 2),
    }


def main():
    ap = argparse.ArgumentParser(description="Standalone zero-float exterior q = 9 verifier (Lemma 1.2(3))")
    ap.add_argument("--falsify", action="store_true", help="Run exterior negative-control falsification suite")
    ap.add_argument("--scalar-only", action="store_true", help="Verify analytic & scalar exterior parts only")
    ap.add_argument("--workers", type=int, default=1, help="Parallel workers for section subcover replay")
    args = ap.parse_args()
    res = verify_all_exterior(skip_section_subcovers=args.scalar_only, falsify=args.falsify, workers=args.workers)
    print(json.dumps(res, indent=2), flush=True)


if __name__ == "__main__":
    main()
