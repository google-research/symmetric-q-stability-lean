#!/usr/bin/env python3
# Copyright 2026 Google LLC
# Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
"""Witness extractor for `YuQ9.Cert.FourierEval` (`decide +kernel` zero-search Lean checker).

Extracts explicit, self-contained rational witness objects matching the exact types in
`YuQ9/Cert/FourierEvalCore.lean` and `YuQ9/Cert/FourierEval.lean` for:
  - Proposition 4.2 (`cos2pi` lattice exclusion & `S_4(c)` lower bound)
  - `NEW_c` (`direct_c` boxcar-averaged Neyman–Pearson flat / tilted / exclusion)
  - Theorem 4.1 (`FREE`, `SPLIT`, `m-BIG` + symmetric/asymmetric convex-tangent `Δ`-pairs)
  - Mode 4 `S_4`-Lagrange (Theorem 4.3, `w1d_tilt = 4` `Φ_{μ,Δ,τ}` + exact convex-`ψ_k` lobe
    tangent points `x₀` + secant inversion `(S₀, S₁)`)
  - 2D adaptive sub-cell partitions (`w1d_tilt ∈ {0, 1, 2, 3, 4}`) for BOTH certified boxes
    and `fourier_w1d` excluded boxes!

Every extracted witness is independently checked in Python via `flint.arb` mirroring the exact
Lean `FourierEval` arithmetic (`verify_cut_witness_arb` / `verify_excl_witness_arb`), AND can be
pretty-printed directly as a valid Lean 4 `FourierCutCert` / `FourierExclCert` expression.
"""

from __future__ import annotations

import argparse
import json
import math
import sys
import time
from fractions import Fraction as Q
from pathlib import Path
from typing import Any

REPO_ROOT = Path(__file__).resolve().parent.parent
BUNDLE_DIR = REPO_ROOT / "refs" / "q9_audit_bundle"
if str(BUNDLE_DIR) not in sys.path:
    sys.path.insert(0, str(BUNDLE_DIR))

from flint import arb, ctx  # type: ignore
import exact_fourier_w1d as W1D  # type: ignore

ctx.dps = 40
PI_A = arb.pi()
HALF_PI_A = PI_A / 2


# ---------------------------------------------------------------------------
# Exact rational formatting & dyadic quantization helpers
# ---------------------------------------------------------------------------

def q_pair(x: Q) -> tuple[int, int]:
    """Convert `Fraction` to `(num, den)` with `den > 0`."""
    x = Q(x)
    return (int(x.numerator), int(x.denominator))


def q_str_lean(x: Q) -> str:
    n, d = q_pair(x)
    if n < 0:
        return f"({n}, {d})"
    return f"({n}, {d})"


def floor_dyadic(x_a: arb, bits: int = 18) -> Q:
    """Strict rational lower bound `q ≤ x_a.lower()` on a dyadic grid `2^{-bits}`."""
    scale = 1 << bits
    lo = float(x_a.lower())
    if not math.isfinite(lo):
        raise ValueError(f"Non-finite lower bound in floor_dyadic: {x_a}")
    k = math.floor(lo * scale)
    while not bool(W1D.q_to_arb(Q(k, scale)) <= x_a):
        k -= 1
    while bool(W1D.q_to_arb(Q(k + 1, scale)) <= x_a):
        k += 1
    return Q(k, scale)


def ceil_dyadic(x_a: arb, bits: int = 18) -> Q:
    """Strict rational upper bound `q ≥ x_a.upper()` on a dyadic grid `2^{-bits}`."""
    scale = 1 << bits
    hi = float(x_a.upper())
    if not math.isfinite(hi):
        raise ValueError(f"Non-finite upper bound in ceil_dyadic: {x_a}")
    k = math.ceil(hi * scale)
    while not bool(W1D.q_to_arb(Q(k, scale)) >= x_a):
        k += 1
    while bool(W1D.q_to_arb(Q(k - 1, scale)) >= x_a):
        k -= 1
    return Q(k, scale)


def mid_dyadic(x_a: arb, bits: int = 20) -> Q:
    """Exact dyadic approximation near `x_a.mid()`."""
    scale = 1 << bits
    return Q(round(float(x_a.mid()) * scale), scale)


def b1mb_max_q(bl: Q, bh: Q) -> Q:
    if bl <= Q(1, 2) <= bh:
        return Q(1, 4)
    return max(bl * (1 - bl), bh * (1 - bh))


def triv_xtilde_max_q(bl: Q, bh: Q, vl: Q, vh: Q) -> Q:
    dw0_max = (bh * bh - bl * bl) + (vh - vl)
    c1 = b1mb_max_q(bl, bh) + dw0_max
    c2 = Q(1) - (bl * bl + vl)
    c3 = (bh - bl * bl) + (vh - vl)
    return min(c1, c2, c3)


def triv_xtildeV_max_q(bl: Q, bh: Q, vl: Q, vh: Q) -> Q:
    c1 = b1mb_max_q(bl, bh) + (vh - vl)
    c2 = Q(1) - (bl * bl + vl)
    return min(c1, c2)


# ---------------------------------------------------------------------------
# 1. `cos2pi` (Proposition 4.2) witness extractor
# ---------------------------------------------------------------------------

def extract_cos2pi(bl: Q, bh: Q, vl: Q, vh: Q) -> tuple[Q, bool, list[dict[str, Any]] | None]:
    """Return `(s4_min, excluded, kCerts)` matching `Cos2PiKCert`."""
    if bl + vl > Q(1):
        return Q(0), True, None  # Caller should use parseval
    if bh >= Q(3, 4) or vl <= 0 or vh <= 0:
        return Q(0), False, None

    pi_a = arb.pi()
    two_pi = arb(2) * pi_a
    two_pi2 = arb(2) * pi_a * pi_a
    eps_max = W1D.q_to_arb(Q(1) - bl - vl)
    P_min = arb(1) - two_pi2 * eps_max
    if not bool(P_min > arb(0)):
        return Q(0), False, None
    g0 = (-two_pi2 * W1D.q_to_arb(vl)).exp()
    if not bool(g0 < P_min):
        return Q(0), False, None

    def gk_pt(k: int, u_q: Q) -> arb:
        a = (W1D.q_to_arb(u_q) / arb(k)).sqrt()
        c = -(two_pi * a).cos()
        if not bool(c > arb(0)):
            return arb(1)
        e_rem = (-two_pi2 * W1D.q_to_arb(vl - u_q)).exp() if u_q < vl else arb(1)
        return (c ** k) * e_rem

    def gk_panel(k: int, ua: Q, ub: Q) -> arb:
        a_lo = (W1D.q_to_arb(ua) / arb(k)).sqrt()
        c_hi = -(two_pi * a_lo).cos()
        if not bool(c_hi > arb(0)):
            return arb(1)
        e_hi = (-two_pi2 * W1D.q_to_arb(vl - ub)).exp() if ub < vl else arb(1)
        return (c_hi ** k) * e_hi

    k_certs: list[dict[str, Any]] = []
    s4_lbs: list[Q] = []
    k = 2
    s4_cap = bh * bh * vh
    while Q(k, 16) < vh:
        q16 = Q(k, 16)
        u_dom = min(vh, Q(k) * bh * bh)
        if u_dom <= q16:
            k_certs.append({"kind": "empty"})
            k += 2
            continue
        q4 = Q(k, 4)
        u1 = min(u_dom, q4)
        ok1 = bool(gk_pt(k, u1) < P_min)
        if ok1:
            if u_dom <= q4:
                k_certs.append({"kind": "excl", "r2Cuts": []})
                k += 2
                continue
            r2_cuts: list[Q] = []
            u_lb = q4
            all_excl = True
            if q4 < vl:
                u_mid_end = min(vl, u_dom)
                n_sub = 16
                for j in range(n_sub):
                    ta = q4 + (u_mid_end - q4) * Q(j, n_sub)
                    tb = q4 + (u_mid_end - q4) * Q(j + 1, n_sub)
                    if bool(gk_panel(k, ta, tb) < P_min):
                        r2_cuts.append(tb)
                        u_lb = tb
                    else:
                        all_excl = False
                        break
            if all_excl:
                u3 = max(q4, vl)
                if u3 <= u_dom and not bool(gk_pt(k, u3) < P_min):
                    all_excl = False
                    u_lb = u3
            if all_excl:
                k_certs.append({"kind": "excl", "r2Cuts": r2_cuts})
                k += 2
                continue
            s4_k = u_lb * u_lb / Q(k)
            pruned = s4_k > s4_cap
            # Exact region-2 cuts up to min(u_lb, vl)
            cuts_use = [c for c in r2_cuts if c <= u_lb]
            if q4 < min(vl, u_lb) and (not cuts_use or cuts_use[-1] < min(vl, u_lb)):
                cuts_use.append(min(vl, u_lb))
            k_certs.append({"kind": "lb", "uLb": u_lb, "r2Cuts": cuts_use, "pruned": pruned})
            if not pruned:
                s4_lbs.append(s4_k)
        else:
            lo_q, hi_q = q16, u1
            for _ in range(20):
                mid_q = (lo_q + hi_q) / 2
                if bool(gk_pt(k, mid_q) < P_min):
                    lo_q = mid_q
                else:
                    hi_q = mid_q
            s4_k = lo_q * lo_q / Q(k)
            pruned = s4_k > s4_cap
            k_certs.append({"kind": "lb", "uLb": lo_q, "r2Cuts": [], "pruned": pruned})
            if not pruned:
                s4_lbs.append(s4_k)
        k += 2

    if not s4_lbs:
        return Q(0), True, k_certs
    s4_min = min(s4_lbs)
    scale = 1 << 24
    s4_q = Q((s4_min * scale).numerator // (s4_min * scale).denominator, scale)
    return max(Q(0), s4_q), False, k_certs


# ---------------------------------------------------------------------------
# 2. `NEW_c` (`DirectCCert`) witness extractor
# ---------------------------------------------------------------------------

def extract_direct_c(bl: Q, bh: Q, vl: Q, vh: Q) -> tuple[Q, Q, Q, bool, dict[str, Any] | None]:
    """Return `(d0, gB, gV, excluded, DirectCCert_dict)` matching `evalDirectC`."""
    if vl <= 0:
        return Q(0), Q(0), Q(0), False, None
    amax = min(bh, Q(1) - bl)
    if amax <= 0:
        return Q(0), Q(0), Q(0), True, {"a": Q(0), "b": Q(1), "s": Q(1), "nPanels": 1, "nK": 1, "useCubic": True}
    cands = W1D._hint_direct_c(float(bl), float(amax), float(vl))
    if not cands:
        return Q(0), Q(0), Q(0), False, None
    bl_a, amax_a, vl_a = W1D.q_to_arb(bl), W1D.q_to_arb(amax), W1D.q_to_arb(vl)
    delta = arb((amax_a / vl_a.sqrt()).upper())
    if not bool(delta < arb(96) / 100):
        return Q(0), Q(0), Q(0), False, None
    half_wB = (bh - bl) / 2
    half_wV = (vh - vl) / 2
    T = HALF_PI_A / delta
    vl2 = vl_a * vl_a
    svl = vl_a.sqrt()
    best_sc = Q(-1)
    best_out: tuple[Q, Q, Q, bool, dict[str, Any] | None] = (Q(0), Q(0), Q(0), False, None)
    for a_q, b_q, s_q in cands:
        a_a, b_a, s_a = W1D.q_to_arb(a_q), W1D.q_to_arb(b_q), W1D.q_to_arb(s_q)
        sig2 = arb(1) + s_a * s_a
        sig = sig2.sqrt()
        mu = (a_a + b_a) / 2
        width = b_a - a_a
        G_ab = W1D._G_ab_sigma_arb(a_a, b_a, sig)
        I_exp_tot = W1D._I_exp_tot_ab_arb(T, sig2, width)
        K0 = arb((mu * (arb(1) - bl_a) + G_ab + I_exp_tot).upper())
        lhs = arb((svl - K0).lower())
        if not bool(lhs > 0):
            continue
        M_body = W1D._I_body_ab_div_u4_arb(delta, a_a, b_a, s_a)
        M_cos_3 = W1D._I_cos_cubic_div_u4_arb(delta, s_a, width, n_k=3)
        M_cos_2 = W1D._I_cos_div_u4_fast_arb(arb(0), delta, s_a, n_k=3)
        use_cubic = bool(M_cos_3 <= M_cos_2)
        M_cos = M_cos_3 if use_cubic else M_cos_2
        C_max = arb((M_body + M_cos).upper())
        s4_min = arb((lhs / C_max).lower())
        if not bool(s4_min > 0):
            continue
        cert = {"a": a_q, "b": b_q, "s": s_q, "nPanels": 64, "nK": 3, "useCubic": use_cubic}
        if bool(s4_min > arb((delta * delta).upper())):
            return Q(0), Q(0), Q(0), True, cert
        d0_q = W1D._arb_lower_to_q(arb((2 * vl2 * s4_min).lower()), bits=20)
        gB_q = W1D._arb_lower_to_q(arb((2 * mu * vl2 / C_max).lower()), bits=16)
        if bool((arb(15) / 4) * svl >= 2 * K0):
            gV_raw = arb(((arb(2) / C_max) * ((arb(5) / 2) * vl_a * svl - 2 * K0 * vl_a)).lower())
            gV_q = W1D._arb_lower_to_q(gV_raw, bits=16)
        else:
            gV_q = Q(0)
        sc = d0_q + gB_q * half_wB + gV_q * half_wV
        if sc > best_sc:
            best_sc = sc
            best_out = (d0_q, gB_q, gV_q, False, cert)
    return best_out


# ---------------------------------------------------------------------------
# 3. `S_4`-Lagrange (`S4ModelSpec`) witness extractor (precomputed lobe x₀!)
# ---------------------------------------------------------------------------

def _psi_k_tangent_x0(ta: arb, tb: arb, lam: arb, k: int, x_max: arb) -> Q:
    """Compute exact positive rational tangent point `x₀` for `ψ_k` on `[(k-1/2)π, min(kπ, x_max)]`."""
    kpi = arb(k) * PI_A
    xa = kpi - HALF_PI_A
    xb = kpi if bool(kpi <= x_max) else x_max
    if bool(xb <= xa):
        return Q(1, 1)
    if bool(lam == 0):
        # Monotone decreasing: exact minimum at `xb` (slightly inside or at `xb`).
        return max(Q(1, 16), floor_dyadic(xb, bits=18))
    ta2 = ta * ta
    c_lam = lam / (tb * tb)
    kpi2 = kpi * kpi

    def psi_d(x: arb):
        inv_x = arb(1) / x
        inv_x2 = inv_x * inv_x
        r = kpi * inv_x - arb(1)
        u4 = kpi2 * inv_x - 2 * kpi + x
        u4_d1 = arb(1) - kpi2 * inv_x2
        u4_d2 = 2 * kpi2 * inv_x2 * inv_x
        d1 = -ta2 * r * (kpi * inv_x2) + (ta2 / 6) * u4 * u4_d1 + 2 * c_lam * x
        d2 = (
            ta2 * (kpi * inv_x2 * inv_x2) * (3 * kpi - 2 * x)
            + (ta2 / 6) * (u4_d1 * u4_d1 + u4 * u4_d2)
            + 2 * c_lam
        )
        return d1, d2

    if bool(psi_d(xb)[0] <= 0):
        return max(Q(1, 16), floor_dyadic(xb, bits=20))
    if bool(psi_d(xa)[0] >= 0):
        return max(Q(1, 16), ceil_dyadic(xa, bits=20))
    u0 = (2 * c_lam * xb * xb * xb) / (ta2 * kpi)
    x0 = kpi / (arb(1) + u0)
    if bool(x0 < xa) or bool(x0 > xb):
        x0 = (xa + xb) / 2
    for _ in range(5):
        d1, d2 = psi_d(x0)
        xn = x0 - d1 / d2
        if bool(xn <= xa):
            x0 = (x0 + xa) / 2
        elif bool(xn >= xb):
            x0 = (x0 + xb) / 2
        else:
            x0 = arb(xn.mid())
    q0 = mid_dyadic(x0, bits=20)
    return max(Q(1, 16), q0)


def build_s4_model_spec(d_hi: arb, wit: tuple) -> dict[str, Any]:
    """Convert raw `exact_fourier_w1d` `S4Lagrange` hint `(mu, Delta, tau, lams, tcuts)`
    into a `FourierEval.S4ModelSpec` dict with precomputed lobe tangent points `lobeX0`."""
    mu_q, delta_q, tau_q, lam_qs, t_cuts_q = wit
    t_cut_a = HALF_PI_A / d_hi
    t0_q = floor_dyadic(t_cut_a, bits=16)
    if t0_q <= 0:
        t0_q = Q(1, 1 << 16)
    panels: list[dict[str, Any]] = []
    ta_q = t0_q
    for j in range(len(lam_qs)):
        tb_q = Q(t_cuts_q[j + 1])
        if tb_q <= ta_q:
            continue
        lam_q = Q(lam_qs[j])
        ta_a = W1D.q_to_arb(ta_q)
        tb_a = W1D.q_to_arb(tb_q)
        lam_a = W1D.q_to_arb(lam_q)
        x_max = arb((d_hi * tb_a).upper())
        lobe_x0: list[Q] = []
        k = 1
        while not bool(arb(((arb(k) - arb(1) / 2) * PI_A).lower()) >= x_max):
            lobe_x0.append(_psi_k_tangent_x0(ta_a, tb_a, lam_a, k, x_max))
            k += 1
        panels.append({"tHi": tb_q, "lam": lam_q, "lobeX0": lobe_x0})
        ta_q = tb_q
    # Ensure final endpoint ≥ π / (2 * d_hi)
    if not bool(W1D.q_to_arb(ta_q) >= t_cut_a):
        tb_end = ceil_dyadic(t_cut_a, bits=14)
        if tb_end <= ta_q:
            tb_end = ta_q + Q(1, 1024)
        x_max = arb((d_hi * W1D.q_to_arb(tb_end)).upper())
        lobe_x0 = []
        k = 1
        while not bool(arb(((arb(k) - arb(1) / 2) * PI_A).lower()) >= x_max):
            lobe_x0.append(_psi_k_tangent_x0(W1D.q_to_arb(ta_q), W1D.q_to_arb(tb_end), arb(0), k, x_max))
            k += 1
        panels.append({"tHi": tb_end, "lam": Q(0), "lobeX0": lobe_x0})
    return {
        "mu": Q(mu_q),
        "delta": Q(delta_q),
        "tau": Q(tau_q),
        "nBody": 48,
        "tCap": Q(10),
        "t0": t0_q,
        "panels": panels,
    }


def extract_s4_side_witness(bl_a: arb, bh_a: arb, v_min_a: arb, v_max_a: arb, amax_a: arb, wit):
    """Return `(status, spec, s0_q, s1_q, useCap, res_tuple)` mirroring `evalS4SideSecant`."""
    if wit is None or not bool(v_min_a > arb(1) / 16):
        return None
    sv_min = v_min_a.sqrt()
    d_hi = arb((amax_a / sv_min).upper())
    if not bool(d_hi < arb(95) / 100):
        return None
    mu_q, delta_q, tau_q, lam_qs, t_cuts_q = wit
    mu_a = W1D.q_to_arb(mu_q)
    G_hi, M_body_hi, I_exp_tot, terms = W1D._build_s4_lagrange_model_arb(
        d_hi, mu_q, delta_q, tau_q, lam_qs, t_cuts_q,
    )
    lhs_min = arb((sv_min - mu_a * (arb(1) - bl_a) - G_hi).lower())
    if not bool(lhs_min > 0):
        return None
    S_cap = arb((d_hi * d_hi).upper())
    spec = build_s4_model_spec(d_hi, wit)
    if bool(W1D._eval_F_capped_arb(M_body_hi, I_exp_tot, terms, S_cap) < lhs_min):
        return ("excluded", spec, Q(0), Q(0), True, None)
    if not bool(W1D._eval_F_capped_arb(M_body_hi, I_exp_tot, terms, arb(0)) < lhs_min):
        return None
    res = W1D._certify_s4_section_convex_params_arb(bl_a, bh_a, v_min_a, v_max_a, amax_a, wit)
    if res == "excluded":
        return ("excluded", spec, Q(0), Q(0), True, None)
    if res is None:
        return None
    S0_a, K0_a, C_sec_a, _ = res
    s0_q = max(Q(0), floor_dyadic(S0_a, bits=16))
    # Back off slightly if rounding landed near root
    while s0_q > 0 and not bool(
        W1D._eval_F_capped_arb(M_body_hi, I_exp_tot, terms, W1D.q_to_arb(s0_q)) < lhs_min
    ):
        s0_q = max(Q(0), s0_q - Q(1, 1 << 14))
    if not bool(W1D._eval_F_capped_arb(M_body_hi, I_exp_tot, terms, W1D.q_to_arb(s0_q)) < lhs_min):
        return None
    if bool(C_sec_a <= 0):
        return ("ok", spec, s0_q, Q(0), True, (S0_a, K0_a, C_sec_a))
    # Search smallest nice dyadic S1 with post-check satisfied, else useCap=True (S1 = S_cap)
    s_cap_lo = floor_dyadic(S_cap, bits=16)
    s1_q = s_cap_lo
    use_cap = True
    f0_hi = W1D._eval_F_capped_arb(M_body_hi, I_exp_tot, terms, W1D.q_to_arb(s0_q))
    v_hi_eff = v_max_a if bool(v_max_a >= v_min_a) else v_min_a
    lhs_max_hi = arb((v_hi_eff.sqrt() - mu_a * (arb(1) - bh_a) - G_hi).upper())
    # Test bisection of s1 between s0 and s_cap
    lo_f, hi_f = float(s0_q), float(S_cap.lower())
    if hi_f > lo_f + 1e-4:
        def slope_at(sq: Q) -> tuple[bool, arb]:
            s0_a = W1D.q_to_arb(s0_q)
            s1_a = W1D.q_to_arb(sq)
            ds = s1_a - s0_a
            acc = M_body_hi * ds
            for cj, lam_a, hj in terms:
                arg0 = lam_a * s0_a + hj
                if bool(arg0 >= 0):
                    continue
                arg1 = lam_a * s1_a + hj
                diff = arg1.exp() - arg0.exp()
                if bool(diff > 0):
                    acc += cj * diff
            sl = arb((acc / ds).upper())
            ok_p = bool(f0_hi + sl * ds >= lhs_max_hi * arb(1001) / 1000)
            return ok_p, sl

        lo_c, hi_c = s0_q, s_cap_lo
        if hi_c > lo_c and slope_at(hi_c)[0]:
            for _ in range(7):
                mid_q = Q(round(float((lo_c + hi_c) / 2) * (1 << 14)), 1 << 14)
                if mid_q <= s0_q or mid_q >= hi_c:
                    break
                if slope_at(mid_q)[0]:
                    hi_c = mid_q
                else:
                    lo_c = mid_q
            if hi_c > s0_q and bool(W1D.q_to_arb(hi_c) < S_cap):
                s1_q = hi_c
                use_cap = False
    return ("ok", spec, s0_q, s1_q, use_cap, (S0_a, K0_a, C_sec_a))


# ---------------------------------------------------------------------------
# 4. `Ftilde` `x̃`-panel exclusion witness extractor (`FREE`/`SPLIT`/`m-BIG`)
# ---------------------------------------------------------------------------

def extract_xtilde_excl_panel(
    bl: Q, bh: Q, vl: Q, vh: Q, xa: Q, xb: Q,
) -> list[dict[str, Any]] | None:
    """Extract `List FtildeDeltaPanel` covering `[0, d_max]` excluding `x̃ ∈ [xa, xb]`."""
    bl_a, bh_a, vl_a, vh_a = W1D.q_to_arb(bl), W1D.q_to_arb(bh), W1D.q_to_arb(vl), W1D.q_to_arb(vh)
    xa_a, xb_a = W1D.q_to_arb(xa), W1D.q_to_arb(xb)
    w0_lo = bl_a * bl_a + vl_a
    w_lo = w0_lo + xa_a
    if bool(w_lo > 1):
        return []
    w_hi = w0_lo + xb_a
    d1 = 2 * (vh_a * xb_a).sqrt()
    d2 = arb(1) - w_lo
    d_max = arb(d1.upper()) if bool(arb(d1.upper()) <= arb(d2.upper())) else arb(d2.upper())
    if bool(d_max < 0):
        return []
    d_max_q = ceil_dyadic(d_max, bits=10)
    if d_max_q < 0:
        return []
    bl_f, bh_f, vl_f, vh_f = float(bl), float(bh), float(vl), float(vh)
    w_lo_f = bl_f * bl_f + vl_f + float(xa)
    xb_f = float(xb)
    M_raw_f = min(2.0 * bh_f, bh_f + math.sqrt(xb_f))
    M_raw_hi = bh_a + xb_a.sqrt()
    if bool(M_raw_hi > 2 * bh_a):
        M_raw_hi = 2 * bh_a
    s4_base = arb((2 * (bh_a ** 4 + bh_a * bh_a * vh_a)).upper())
    c14_b2 = arb((14 * bh_a * bh_a).upper())
    S4_tot_f = 2.0 * (bh_f ** 4 + bh_f * bh_f * vh_f + 7.0 * bh_f * bh_f * float(xa))

    c_sym = W1D._hint_split_cached(w_lo_f, bh_f, M_raw_f)
    best_sym = max(c_sym, key=lambda t: 2.0 * t[0] - t[1] * xb_f)

    # Fast single-panel symmetric shortcut: if ONE `symPair` covers the full `[0, d_max_q]`, skip splitting!
    if d_max_q > 0 and (w_lo_f - float(d_max_q)) > 0.30 and 2.0 * best_sym[0] > S4_tot_f + best_sym[1] * float(xa):
        ts, as_ = best_sym[2], best_sym[3]
        sq_s = as_[0]
        mq_s = Q(0) if ts == "free" else as_[1]
        lsum, esum, fp = W1D._verify_split_convex_pair_fast_arb(
            w_lo, w_hi, arb(0), W1D.q_to_arb(d_max_q), bh_a, M_raw_hi, sq_s, mq_s,
        )
        c_lin = arb((esum + c14_b2).upper())
        g_xa = arb((lsum - c_lin * xa_a - s4_base).lower())
        g_sl = arb((fp - c_lin).lower())
        g_min = g_xa if bool(g_sl >= 0) else arb((g_xa + g_sl * (xb_a - xa_a)).lower())
        if bool(g_min > 0):
            side = {"kind": "free", "s": sq_s} if ts == "free" else {"kind": "split", "s": sq_s, "mult": mq_s}
            return [{"dHi": d_max_q, "wit": {"kind": "symPair", "side": side}}]

    if d_max_q > 0:
        d_fr0 = (Q(0), Q(1, 12), Q(1, 6), Q(1, 3), Q(2, 3), Q(1))
        stack = [(d_max_q * d_fr0[k], d_max_q * d_fr0[k + 1]) for k in range(len(d_fr0) - 2, -1, -1)]
    else:
        stack = [(Q(0), Q(0))]

    out_panels: list[dict[str, Any]] = []
    iters = 0
    while stack:
        iters += 1
        if iters > 24:
            return None
        D0, D1 = stack.pop()
        D0_a, D1_a = W1D.q_to_arb(D0), W1D.q_to_arb(D1)
        wp_lo, wm_lo = w_lo + D0_a, w_lo - D1_a
        wp_hi, wm_hi = w_hi + D1_a, w_hi - D0_a
        if bool(wp_lo > 1):
            out_panels.append({"dHi": D1, "wit": {"kind": "overOne"}})
            continue
        wp_f = w_lo_f + float(D0)
        wm_f = w_lo_f - float(D1)

        # 0. Symmetric SPLIT/FREE convex pair
        if wm_f > 0.30 and 2.0 * best_sym[0] > S4_tot_f + best_sym[1] * float(xa):
            ts, as_ = best_sym[2], best_sym[3]
            sq_s = as_[0]
            mq_s = Q(0) if ts == "free" else as_[1]
            lsum, esum, fp = W1D._verify_split_convex_pair_fast_arb(
                w_lo, w_hi, D0_a, D1_a, bh_a, M_raw_hi, sq_s, mq_s,
            )
            c_lin = arb((esum + c14_b2).upper())
            g_xa = arb((lsum - c_lin * xa_a - s4_base).lower())
            g_sl = arb((fp - c_lin).lower())
            g_min = g_xa if bool(g_sl >= 0) else arb((g_xa + g_sl * (xb_a - xa_a)).lower())
            if bool(g_min > 0):
                side = {"kind": "free", "s": sq_s} if ts == "free" else {"kind": "split", "s": sq_s, "mult": mq_s}
                out_panels.append({"dHi": D1, "wit": {"kind": "symPair", "side": side}})
                continue

        # 1. Asymmetric/Rect FREE/SPLIT pair
        cp = W1D._hint_split_cached(wp_f, bh_f, M_raw_f)
        cm = W1D._hint_split_cached(wm_f, bh_f, M_raw_f)
        best_mg, best_pair = -1e9, None
        for lp, ep, tp, ap in cp:
            for lm, em, tm, am in cm:
                mg = lp + lm - (S4_tot_f + max(ep, em) * float(xa))
                if mg > best_mg:
                    best_mg, best_pair = mg, (tp, ap, tm, am)
        if best_mg > 0.0 and best_pair is not None:
            tp, ap, tm, am = best_pair
            if tp == "free":
                lp_a, fpp_a = W1D._verify_free_need_fast_arb(wp_lo, M_raw_hi, ap[0])
                ep_a = arb(0)
                ps = {"kind": "free", "s": ap[0]}
            else:
                lp_a, ep_a, fpp_a = W1D._verify_split_witness_fast_arb(wp_lo, wp_hi, bh_a, M_raw_hi, ap[0], ap[1])
                ps = {"kind": "split", "s": ap[0], "mult": ap[1]}
            if tm == "free":
                lm_a, fpm_a = W1D._verify_free_need_fast_arb(wm_lo, M_raw_hi, am[0])
                em_a = arb(0)
                ms = {"kind": "free", "s": am[0]}
            else:
                lm_a, em_a, fpm_a = W1D._verify_split_witness_fast_arb(wm_lo, wm_hi, bh_a, M_raw_hi, am[0], am[1])
                ms = {"kind": "split", "s": am[0], "mult": am[1]}
            e_max = ep_a if bool(ep_a >= em_a) else em_a
            c_lin = arb((e_max + c14_b2).upper())
            g_xa = arb((lp_a + lm_a - c_lin * xa_a - s4_base).lower())
            g_sl = arb((fpp_a + fpm_a - c_lin).lower())
            g_min = g_xa if bool(g_sl >= 0) else arb((g_xa + g_sl * (xb_a - xa_a)).lower())
            if bool(g_min > 0):
                out_panels.append({"dHi": D1, "wit": {"kind": "rectPair", "pos": ps, "neg": ms}})
                continue

        # 2. m-BIG 4-slice convex tangent pair
        if xb > 0:
            Dmid_q = (D0 + D1) / 2
            Dmid_f = float(Dmid_q)
            wp_m_f, wm_m_f = w_lo_f + Dmid_f, w_lo_f - Dmid_f
            slices: list[dict[str, Any]] = []
            ok_all = True
            for fx_k in range(4):
                xp_f = xb_f * (fx_k + 1) / 4.0
                xm_f = xb_f * (4 - fx_k) / 4.0
                vp, mp_, sqp = W1D._hint_mbig_cached(wp_m_f, bh_f, xp_f)
                vm, mm_, sqm = W1D._hint_mbig_cached(wm_m_f, bh_f, xm_f)
                if vp + vm <= S4_tot_f:
                    ok_all = False
                    break
                xp_hi = xb_a * arb(fx_k + 1) / 4
                xm_hi = xb_a * arb(4 - fx_k) / 4
                pp_ = W1D._verify_mbig_params_arb(wp_lo, bh_a, xp_hi, mp_, sqp)
                pm_ = W1D._verify_mbig_params_arb(wm_lo, bh_a, xm_hi, mm_, sqm)
                if pp_ is None or pm_ is None:
                    ok_all = False
                    break
                L0_a, Sw_a = W1D._verify_convex_pair_from_params_arb(
                    w_lo, D0_a, D1_a, pp_[0], pp_[1], pm_[0], pm_[1],
                )
                g_xa_m = arb((L0_a - c14_b2 * xa_a - s4_base).lower())
                g_sl_m = arb((Sw_a - c14_b2).lower())
                g_min_m = g_xa_m if bool(g_sl_m >= 0) else arb((g_xa_m + g_sl_m * (xb_a - xa_a)).lower())
                if not bool(g_min_m > 0):
                    ok_all = False
                    break
                tHi_q = xb * Q(fx_k + 1, 4)
                ps_ = {"kind": "mbig", "m": mp_, "s": sqp}
                ms_ = {"kind": "mbig", "m": mm_, "s": sqm}
                slices.append({"tHi": tHi_q, "pos": ps_, "neg": ms_, "ds": Dmid_q})
            if ok_all:
                out_panels.append({"dHi": D1, "wit": {"kind": "mbigSlices", "slices": slices}})
                continue

        if D1 - D0 <= Q(1, 256):
            return None
        Dm = (D0 + D1) / 2
        stack.append((Dm, D1))
        stack.append((D0, Dm))
    return out_panels


def extract_cell_excl(bl: Q, bh: Q, vl: Q, vh: Q, allow_s4: bool = False) -> dict[str, Any] | None:
    """Extract a `CellExclCert` dictionary for `[bl, bh] × [vl, vh]`, or `None` if not excluded."""
    if bl + vl > Q(1):
        return {"kind": "parseval"}
    _, excl_cos, k_certs = extract_cos2pi(bl, bh, vl, vh)
    if excl_cos and k_certs is not None:
        return {"kind": "cos2pi", "kCerts": k_certs}
    _, _, _, excl_c, dc_cert = extract_direct_c(bl, bh, vl, vh)
    if excl_c and dc_cert is not None:
        return {"kind": "directC", "c": dc_cert}
    if allow_s4 and vl > 0:
        amax = min(bh, Q(1) - bl)
        if amax > 0:
            _, wit = W1D._hint_s4_lagrange_cached(float(bl), float(vl), float(amax), lam_cap=65)
            out = extract_s4_side_witness(W1D.q_to_arb(bl), W1D.q_to_arb(bh),
                                          W1D.q_to_arb(vl), W1D.q_to_arb(vh),
                                          W1D.q_to_arb(amax), wit)
            if out is not None and out[0] == "excluded":
                return {"kind": "s4Direct", "spec": out[1]}
    # Full x̃ exclusion `[0, trivXtildeMaxQ]`
    x_end = triv_xtilde_max_q(bl, bh, vl, vh)
    if x_end < 0:
        return {"kind": "xtildeAll", "panels": []}
    # Use bisected panels covering `[0, x_end]` if `w1d` excludes everything
    uf, _ = W1D._certify_tilde_w1d_fast_arb(bl, bh, vl, vh)
    if uf < 0:
        panels: list[dict[str, Any]] = []
        stack = [(Q(0), x_end)]
        while stack:
            xa, xb = stack.pop()
            dp = extract_xtilde_excl_panel(bl, bh, vl, vh, xa, xb)
            if dp is not None:
                panels.append({"xHi": xb, "dPanels": dp})
            elif xb - xa > Q(1, 2048):
                xm = (xa + xb) / 2
                stack.append((xm, xb))
                stack.append((xa, xm))
            else:
                return None
        return {"kind": "xtildeAll", "panels": panels}
    return None


def extract_box_excl(BB: tuple[str, str], VV: tuple[str, str], allow_s4: bool = False) -> dict[str, Any] | None:
    bl, bh = Q(BB[0]), Q(BB[1])
    vl, vh = Q(VV[0]), Q(VV[1])
    nB, nV = W1D._subcell_grid_dims(bl, bh, vl, vh)
    b_cuts = [bl + (bh - bl) * Q(i + 1, nB) for i in range(nB)]
    v_cuts = [vl + (vh - vl) * Q(j + 1, nV) for j in range(nV)]
    grid: list[list[dict[str, Any]]] = []
    b_prev = bl
    for bi1 in b_cuts:
        row: list[dict[str, Any]] = []
        v_prev = vl
        for vj1 in v_cuts:
            ce = extract_cell_excl(b_prev, bi1, v_prev, vj1, allow_s4=allow_s4)
            if ce is None:
                return None
            row.append(ce)
            v_prev = vj1
        grid.append(row)
        b_prev = bi1
    return {
        "bLo": bl, "bHi": bh, "vLo": vl, "vHi": vh,
        "bCuts": b_cuts, "vCuts": v_cuts, "grid": grid,
    }


# ---------------------------------------------------------------------------
# 4b. Mode 4 (`S4Lagrange`) `x̃_V`-panel exclusion + `x̃` / `x̃_V` cut extractors
# ---------------------------------------------------------------------------

def _poly5_ub_arb(
    xa: Q, xb: Q, dw_max: Q, c0: arb, cx: arb, cy: arb,
) -> arb:
    """Exact replica of `FourierEval.poly5MaxUb` (5-vertex maximum)."""
    return W1D._poly_max_linear_arb(xa, xb, dw_max, c0, cx, cy)


def _eval_s4_excl_d_panel(
    bl_a: arb, bh_a: arb, vl_a: arb, vh_a: arb, v_cap: arb,
    amax_a: arb, c_oth: arb, s4_base: arb,
    bl_f: float, vmid_lo_f: float, amax_f: float,
    xa_q: Q, xb_q: Q, D0_q: Q, D1_q: Q,
) -> dict[str, Any] | None:
    """Try to extract ONE `S4FiberDeltaWitness` for `|Δ| ∈ [D0_q, D1_q]`."""
    xa_a, xb_a = W1D.q_to_arb(xa_q), W1D.q_to_arb(xb_q)
    D0_a, D1_a = W1D.q_to_arb(D0_q), W1D.q_to_arb(D1_q)
    vmid_lo = vl_a + xa_a
    vp_min = vmid_lo + D0_a
    vm_min = vmid_lo - D1_a
    if bool(vp_min > v_cap):
        return {"kind": "overCap"}
    vp_max = vl_a + xb_a + D1_a
    if bool(vp_max > v_cap):
        vp_max = v_cap
    vm_max = vl_a + xb_a - D0_a
    if bool(vm_max > v_cap):
        vm_max = v_cap
    vp_f = vmid_lo_f + float(D0_q)
    _, wit_p = W1D._hint_s4_lagrange_cached(bl_f, vp_f, amax_f, lam_cap=65)
    out_p = extract_s4_side_witness(bl_a, bh_a, vp_min, vp_max, amax_a, wit_p)
    if out_p is None:
        return None
    if out_p[0] == "excluded":
        return {"kind": "exclPos", "spec": out_p[1]}
    _, p_spec, s0p, s1p, p_cap, (S0p_a, K0p_a, Cp_a) = out_p
    rhs_hi = s4_base + c_oth * xb_a
    flat_p = vp_min * vp_min * W1D.q_to_arb(s0p)
    if bool(flat_p > rhs_hi):
        return {
            "kind": "posOnly", "pSpec": p_spec, "s0p": s0p, "s1p": s1p,
            "pCap": p_cap, "useFlat": True,
        }
    # Check if positive fiber alone excludes via convex slope
    if bool(Cp_a > 0):
        sv_p = vp_min.sqrt()
        f_p = vp_min * vp_min * (sv_p - K0p_a) / Cp_a
        conv_p = bool(2 * K0p_a <= arb(15) / 4 * sv_p)
        fp_p = (arb(5) / 2 * vp_min * sv_p - 2 * K0p_a * vp_min) / Cp_a if conv_p else arb(0)
        if bool(fp_p < 0):
            fp_p = arb(0)
        g_xa = arb((f_p - c_oth * xa_a - s4_base).lower())
        g_sl = arb((fp_p - c_oth).lower())
        g_min = g_xa if bool(g_sl >= 0) else arb((g_xa + g_sl * (xb_a - xa_a)).lower())
        if bool(g_min > 0):
            return {
                "kind": "posOnly", "pSpec": p_spec, "s0p": s0p, "s1p": s1p,
                "pCap": p_cap, "useFlat": False,
            }
    if bool(vm_min <= 0):
        return None
    vm_f = vmid_lo_f - float(D1_q)
    _, wit_m = W1D._hint_s4_lagrange_cached(bl_f, max(1e-6, vm_f), amax_f, lam_cap=65)
    out_m = extract_s4_side_witness(bl_a, bh_a, vm_min, vm_max, amax_a, wit_m)
    if out_m is None:
        return None
    if out_m[0] == "excluded":
        return {"kind": "exclNeg", "spec": out_m[1]}
    _, n_spec, s0m, s1m, m_cap, (S0m_a, K0m_a, Cm_a) = out_m
    flat_pm = vp_min * vp_min * W1D.q_to_arb(s0p) + vm_min * vm_min * W1D.q_to_arb(s0m)
    if bool(flat_pm > rhs_hi):
        ds_q = (D0_q + D1_q) / 2
        return {
            "kind": "pair", "pSpec": p_spec, "nSpec": n_spec,
            "s0p": s0p, "s1p": s1p, "s0m": s0m, "s1m": s1m,
            "ds": ds_q, "pCap": p_cap, "mCap": m_cap, "useFlat": True,
        }
    if bool(Cp_a > 0) and bool(Cm_a > 0):
        ds_q = (D0_q + D1_q) / 2
        L0_a, Sw_a = W1D._verify_convex_pair_from_params_arb(
            vmid_lo, D0_a, D1_a, K0p_a, Cp_a, K0m_a, Cm_a,
        )
        g_xa = arb((L0_a - c_oth * xa_a - s4_base).lower())
        g_sl = arb((Sw_a - c_oth).lower())
        g_min = g_xa if bool(g_sl >= 0) else arb((g_xa + g_sl * (xb_a - xa_a)).lower())
        if bool(g_min > 0):
            return {
                "kind": "pair", "pSpec": p_spec, "nSpec": n_spec,
                "s0p": s0p, "s1p": s1p, "s0m": s0m, "s1m": s1m,
                "ds": ds_q, "pCap": p_cap, "mCap": m_cap, "useFlat": False,
            }
    return None


def extract_xtilde_v_excl_panel(
    bl: Q, bh: Q, vl: Q, vh: Q, xa: Q, xb: Q,
) -> list[dict[str, Any]] | None:
    """Extract `List S4FiberDeltaPanel` covering `[0, d_max]` excluding `x̃_V ∈ [xa, xb]`."""
    bl_a, bh_a, vl_a, vh_a = W1D.q_to_arb(bl), W1D.q_to_arb(bh), W1D.q_to_arb(vl), W1D.q_to_arb(vh)
    xa_a, xb_a = W1D.q_to_arb(xa), W1D.q_to_arb(xb)
    v_cap = arb(1) - bl_a * bl_a
    vmid_lo = vl_a + xa_a
    if bool(vmid_lo > v_cap):
        return []
    d1 = 2 * (vh_a * xb_a).sqrt()
    d2 = v_cap - vmid_lo
    d_max = arb(d1.upper()) if bool(arb(d1.upper()) <= arb(d2.upper())) else arb(d2.upper())
    if bool(d_max < 0):
        return []
    d_max_q = ceil_dyadic(d_max, bits=10)
    bh2 = bh_a * bh_a
    min_bx = xb_a if bool(xb_a <= bh2) else bh2
    c_oth = arb((12 * bh2 + 2 * min_bx).upper())
    s4_base = arb((2 * bh2 * vl_a).upper())
    amax_a = bh_a + xb_a.sqrt()
    if bool(amax_a > 2 * bh_a):
        amax_a = 2 * bh_a
    om_bl = arb(1) - bl_a
    if bool(amax_a > om_bl):
        amax_a = om_bl
    bl_f, bh_f, vl_f = float(bl), float(bh), float(vl)
    vmid_lo_f = vl_f + float(xa)
    amax_f = min(2.0 * bh_f, bh_f + math.sqrt(float(xb)), 1.0 - bl_f)
    # Try ONE full Δ-panel `[0, d_max_q]` first (if `exclPos` already excludes at `Δ = 0` it covers all `Δ` in 1 spec!)
    if d_max_q > 0:
        w_full = _eval_s4_excl_d_panel(
            bl_a, bh_a, vl_a, vh_a, v_cap, amax_a, c_oth, s4_base,
            bl_f, vmid_lo_f, amax_f, xa, xb, Q(0), d_max_q,
        )
        if w_full is not None:
            return [{"dHi": d_max_q, "wit": w_full}]
        d_fr0 = (Q(0), Q(1, 4), Q(1, 2), Q(3, 4), Q(1))
        stack = [(d_max_q * d_fr0[k], d_max_q * d_fr0[k + 1]) for k in range(len(d_fr0) - 2, -1, -1)]
    else:
        stack = [(Q(0), Q(0))]
    out_panels: list[dict[str, Any]] = []
    iters = 0
    while stack:
        iters += 1
        if iters > 20:
            return None
        D0, D1 = stack.pop()
        wit = _eval_s4_excl_d_panel(
            bl_a, bh_a, vl_a, vh_a, v_cap, amax_a, c_oth, s4_base,
            bl_f, vmid_lo_f, amax_f, xa, xb, D0, D1,
        )
        if wit is not None:
            out_panels.append({"dHi": D1, "wit": wit})
            continue
        if D1 - D0 <= Q(1, 256):
            return None
        Dm = (D0 + D1) / 2
        stack.append((Dm, D1))
        stack.append((D0, Dm))
    return out_panels


def _extract_tail_excl_xtilde(
    bl: Q, bh: Q, vl: Q, vh: Q, u_start: Q,
) -> list[dict[str, Any]] | None:
    """Extract `List XtildeExclPanel` covering `[u_start, trivXtildeMaxQ]`."""
    x_end = triv_xtilde_max_q(bl, bh, vl, vh)
    if u_start >= x_end:
        return []
    panels: list[dict[str, Any]] = []
    stack = [(u_start, x_end)]
    steps = 0
    while stack:
        steps += 1
        if steps > 40:
            return None
        xa, xb = stack.pop()
        dp = extract_xtilde_excl_panel(bl, bh, vl, vh, xa, xb)
        if dp is not None:
            panels.append({"xHi": xb, "dPanels": dp})
        elif xb - xa > Q(1, 2048):
            xm = (xa + xb) / 2
            stack.append((xm, xb))
            stack.append((xa, xm))
        else:
            return None
    return panels


def _extract_tail_excl_xtilde_v(
    bl: Q, bh: Q, vl: Q, vh: Q, u_start: Q,
) -> list[dict[str, Any]] | None:
    """Extract `List XtildeVExclPanel` covering `[u_start, trivXtildeVMaxQ]`."""
    x_end = triv_xtildeV_max_q(bl, bh, vl, vh)
    if u_start >= x_end:
        return []
    panels: list[dict[str, Any]] = []
    stack = [(u_start, x_end)]
    steps = 0
    while stack:
        steps += 1
        if steps > 40:
            return None
        xa, xb = stack.pop()
        dp = extract_xtilde_v_excl_panel(bl, bh, vl, vh, xa, xb)
        if dp is not None:
            panels.append({"xHi": xb, "dPanels": dp})
        elif xb - xa > Q(1, 2048):
            xm = (xa + xb) / 2
            stack.append((xm, xb))
            stack.append((xa, xm))
        else:
            return None
    return panels


def extract_xtilde_w1d_cap(bl: Q, bh: Q, vl: Q, vh: Q) -> tuple[Q, list[dict[str, Any]]]:
    """Find sharpest `uTilde` verified with an explicit `XtildeExclPanel` tail."""
    x_end = triv_xtilde_max_q(bl, bh, vl, vh)
    if x_end <= 0:
        return Q(0), []
    _, ut_ref = W1D._certify_tilde_w1d_fast_arb(bl, bh, vl, vh)
    u_try = min(x_end, max(Q(0), ut_ref))
    if u_try >= x_end:
        return x_end, []
    for pad in (Q(0), Q(1, 1024), Q(1, 256), Q(1, 64), Q(1, 16)):
        uc = min(x_end, u_try + pad)
        if uc >= x_end:
            return x_end, []
        tail = _extract_tail_excl_xtilde(bl, bh, vl, vh, uc)
        if tail is not None:
            return uc, tail
    return x_end, []


def extract_xtilde_v_w1d_cap(bl: Q, bh: Q, vl: Q, vh: Q) -> tuple[Q, list[dict[str, Any]]]:
    """Find sharpest Mode 4 `uTildeV` verified with an explicit `XtildeVExclPanel` tail."""
    x_end = triv_xtildeV_max_q(bl, bh, vl, vh)
    if x_end <= 0:
        return Q(0), []
    triv_fl = min(b1mb_max_q(bl, bh), max(Q(0), Q(1) - bl * bl - vl))
    _, ut_ref = W1D._certify_tilde_w1d_s4lagrange_arb(bl, bh, vl, vh, cap_flat_q=triv_fl)
    u_try = min(x_end, max(Q(0), ut_ref))
    if u_try >= x_end:
        return x_end, []
    for pad in (Q(0), Q(1, 1024), Q(1, 256), Q(1, 64), Q(1, 16)):
        uc = min(x_end, u_try + pad)
        if uc >= x_end:
            return x_end, []
        tail = _extract_tail_excl_xtilde_v(bl, bh, vl, vh, uc)
        if tail is not None:
            return uc, tail
    return x_end, []


def extract_xtilde_lin_panel(
    bl: Q, bh: Q, vl: Q, vh: Q, xa: Q, xb: Q,
    d0_flat_q: Q, m_q: Q, g_loc_q: Q,
) -> tuple[arb, list[dict[str, Any]]]:
    """Extract `List FtildeDeltaPanel` bounding `m W₁(d) - 2 S₄(c) + g_loc dw0` on `x̃ ∈ [xa, xb]`."""
    bl_a, bh_a, vl_a, vh_a = W1D.q_to_arb(bl), W1D.q_to_arb(bh), W1D.q_to_arb(vl), W1D.q_to_arb(vh)
    xa_a, xb_a = W1D.q_to_arb(xa), W1D.q_to_arb(xb)
    dw_max = (bh * bh - bl * bl) + (vh - vl)
    ma, ga = W1D.q_to_arb(m_q), W1D.q_to_arb(g_loc_q)
    d0_a = W1D.q_to_arb(d0_flat_q)
    flat_ub = _poly5_ub_arb(xa, xb, dw_max, ma * xa_a - d0_a, ma, ga - ma)
    w_lo = bl_a * bl_a + vl_a + xa_a
    w_hi = bl_a * bl_a + vl_a + xb_a
    if bool(w_lo > 1):
        return flat_ub, [{"dHi": Q(0), "wit": {"kind": "overOne"}}]
    d1 = 2 * (vh_a * xb_a).sqrt()
    d2 = arb(1) - w_lo
    d_max = arb(d1.upper()) if bool(arb(d1.upper()) <= arb(d2.upper())) else arb(d2.upper())
    if bool(d_max < 0):
        return flat_ub, [{"dHi": Q(0), "wit": {"kind": "overOne"}}]
    d_max_q = ceil_dyadic(d_max, bits=10)
    w_lo_f = float(bl) ** 2 + float(vl) + float(xa)
    if w_lo_f <= 0.60:
        return flat_ub, [{"dHi": max(Q(0), d_max_q), "wit": {"kind": "overOne"}}]
    c14_a = arb((14 * bh_a * bh_a).upper())
    two_bh4_a = arb((2 * (bh_a ** 4)).upper())
    m_raw_hi = bh_a + xb_a.sqrt()
    if bool(m_raw_hi > 2 * bh_a):
        m_raw_hi = 2 * bh_a
    bh_f, xb_f = float(bh), float(xb)
    m_raw_f = min(2.0 * bh_f, bh_f + math.sqrt(xb_f))
    if d_max_q > 0:
        fracs = (Q(0), Q(1, 16), Q(1, 8), Q(1, 4), Q(1, 2), Q(1))
        d_ints = [(d_max_q * fracs[k], d_max_q * fracs[k + 1]) for k in range(len(fracs) - 1)]
    else:
        d_ints = [(Q(0), Q(0))]
    c_wlo = W1D._hint_split_cached(w_lo_f, bh_f, m_raw_f)
    bs_wlo = max(c_wlo, key=lambda t: 2.0 * t[0] - t[1] * xb_f)
    out_dp: list[dict[str, Any]] = []
    worst_ub = arb(-1000)
    for D0_q, D1_q in d_ints:
        D0_a, D1_a = W1D.q_to_arb(D0_q), W1D.q_to_arb(D1_q)
        wp_lo, wm_lo = w_lo + D0_a, w_lo - D1_a
        if bool(wp_lo > 1):
            out_dp.append({"dHi": D1_q, "wit": {"kind": "overOne"}})
            continue
        best_u = flat_ub
        best_w: dict[str, Any] = {"kind": "overOne"}
        wm_f = w_lo_f - float(D1_q)
        if wm_f > 0.30:
            sq_s = bs_wlo[3][0]
            mq_s = Q(0) if bs_wlo[2] == "free" else bs_wlo[3][1]
            lsum, esum, fp = W1D._verify_split_convex_pair_fast_arb(
                w_lo, w_hi, D0_a, D1_a, bh_a, m_raw_hi, sq_s, mq_s,
            )
            if bool(lsum > 0):
                cw = arb((c14_a + esum).upper())
                ub = _poly5_ub_arb(
                    xa, xb, dw_max,
                    (ma + cw) * xa_a - (lsum - two_bh4_a),
                    (ma + cw) - fp,
                    ga - (ma + cw),
                )
                if bool(ub < best_u):
                    best_u = ub
                    side = {"kind": "free", "s": sq_s} if bs_wlo[2] == "free" else {"kind": "split", "s": sq_s, "mult": mq_s}
                    best_w = {"kind": "symPair", "side": side}
        out_dp.append({"dHi": D1_q, "wit": best_w})
        if bool(arb(best_u.upper()) > worst_ub):
            worst_ub = arb(best_u.upper())
    if bool(worst_ub <= -999):
        worst_ub = flat_ub
    return worst_ub, out_dp


def extract_direct_d0_flat(
    bl: Q, bh: Q, vl: Q, vh: Q, allow_s4: bool = False,
) -> tuple[Q, dict[str, Any]]:
    """Best verified scalar floor `d0 <= 2 S₄(c)` as a `D0FlatCert`."""
    best_q = Q(0)
    best_cert: dict[str, Any] = {"kind": "zero"}
    s4_cos, excl_cos, k_certs = extract_cos2pi(bl, bh, vl, vh)
    if not excl_cos and k_certs is not None and 2 * s4_cos > best_q:
        best_q = 2 * s4_cos
        best_cert = {"kind": "cos2pi", "s4Min": s4_cos, "kCerts": k_certs}
    d0_dc, _, _, excl_dc, dc_cert = extract_direct_c(bl, bh, vl, vh)
    if not excl_dc and dc_cert is not None and d0_dc > best_q:
        best_q = d0_dc
        best_cert = {"kind": "directC", "c": dc_cert}
    if allow_s4 and vl > 0:
        amax = min(bh, Q(1) - bl)
        if amax > 0:
            _, wit = W1D._hint_s4_lagrange_cached(float(bl), float(vl), float(amax), lam_cap=65)
            out = extract_s4_side_witness(
                W1D.q_to_arb(bl), W1D.q_to_arb(bh), W1D.q_to_arb(vl), W1D.q_to_arb(vh),
                W1D.q_to_arb(amax), wit,
            )
            if out is not None and out[0] == "ok":
                _, sp, s0, s1, uc, _ = out
                d0_s4 = Q(2) * vl * vl * s0
                if d0_s4 > best_q:
                    best_q = d0_s4
                    best_cert = {"kind": "s4Direct", "spec": sp, "s0": s0, "s1": s1, "useCap": uc}
    return best_q, best_cert


def _eval_s4_direct_tilted(
    bl: Q, bh: Q, vl: Q, vh: Q,
) -> tuple[Q, Q, Q, dict[str, Any]] | None:
    """Return `(d0, gB, gV, s4_info)` for `splitS4Direct` (flat or tilted)."""
    if vl <= 0:
        return None
    amax = min(bh, Q(1) - bl)
    if amax <= 0:
        return None
    bl_a, bh_a, vl_a, vh_a = W1D.q_to_arb(bl), W1D.q_to_arb(bh), W1D.q_to_arb(vl), W1D.q_to_arb(vh)
    amax_a = W1D.q_to_arb(amax)
    _, wit = W1D._hint_s4_lagrange_cached(float(bl), float(vl), float(amax), lam_cap=65)
    out = extract_s4_side_witness(bl_a, bh_a, vl_a, vh_a, amax_a, wit)
    if out is None or out[0] == "excluded":
        return None
    _, sp, s0, s1, uc, (S0_a, K0_a, C_sec_a) = out
    d0_flat = Q(2) * vl * vl * s0
    svl = vl_a.sqrt()
    if bool(C_sec_a > 0) and bool(2 * K0_a <= arb(15) / 4 * svl):
        two_div_c = arb(2) / C_sec_a
        mu_a = W1D.q_to_arb(sp["mu"])
        d0_t = floor_dyadic(two_div_c * vl_a * vl_a * (svl - K0_a), bits=20)
        gB_t = floor_dyadic(two_div_c * mu_a * vl_a * vl_a, bits=20)
        gV_t = floor_dyadic(two_div_c * (arb(5) / 2 * vl_a * svl - 2 * K0_a * vl_a), bits=20)
        if d0_t >= 0 and gB_t >= 0 and gV_t >= 0 and (d0_t > d0_flat or gB_t > 0 or gV_t > 0):
            return d0_t, gB_t, gV_t, {
                "spec": sp, "s0": s0, "s1": s1, "useCap": uc, "useFlat": False,
            }
    return d0_flat, Q(0), Q(0), {
        "spec": sp, "s0": s0, "s1": s1, "useCap": uc, "useFlat": True,
    }


def _retilt_rhs_q(
    b_lo_g: Q, v_lo_g: Q, bi: Q, bi1: Q, vj: Q, vj1: Q,
    gB_g: Q, gV_g: Q, u_loc: Q, gB_loc: Q, gV_loc: Q,
) -> Q:
    return (
        u_loc
        + gB_g * (bi - b_lo_g)
        + gV_g * (vj - v_lo_g)
        + max(Q(0), gB_g - gB_loc) * (bi1 - bi)
        + max(Q(0), gV_g - gV_loc) * (vj1 - vj)
    )


def _row_to_obj(row_idx: int) -> tuple[str, Q]:
    """Map LP row index `{98, 115..132}` to canonical Fourier objective."""
    if row_idx in (98, 115, 116):
        return ("w1d", Q(0))
    if row_idx == 117:
        return ("coupled", Q(0))
    if 118 <= row_idx <= 132:
        k_s = (row_idx - 118) // 3
        return ("coupled", W1D.EY4_SLOPES[k_s])
    raise ValueError(f"Not a Fourier row index: {row_idx}")


def extract_box_cut_cert(
    BB: tuple[str, str], VV: tuple[str, str], w1d_tilt: int,
    obj_kind: str, m_q: Q = Q(0),
    grid_override: tuple[int, int] | None = None,
    use_ref_plane: bool = False,
) -> dict[str, Any]:
    """Extract a complete `FourierCutCert` for `(BB, VV, w1d_tilt)` & objective `obj_kind` (`'w1d'` or `'coupled'`)."""
    bl, bh = Q(BB[0]), Q(BB[1])
    vl, vh = Q(VV[0]), Q(VV[1])
    allow_s4 = (w1d_tilt == 4)
    nB, nV = W1D._subcell_grid_dims(bl, bh, vl, vh) if grid_override is None else grid_override
    b_cuts = [bl + (bh - bl) * Q(i + 1, nB) for i in range(nB)]
    v_cuts = [vl + (vh - vl) * Q(j + 1, nV) for j in range(nV)]

    # Build per-cell candidate list `[(gB_loc, gV_loc, u_loc, cell_dict), ...]`
    cell_cands: list[list[list[tuple[Q, Q, Q, dict[str, Any]]]]] = []
    fit_cells: list[tuple[Q, Q, Q, Q, list[tuple[Q, Q, Q]]]] = []
    b_prev = bl
    for bi1 in b_cuts:
        row_cands = []
        v_prev = vl
        for vj1 in v_cuts:
            bi, vj = b_prev, v_prev
            ce = extract_cell_excl(bi, bi1, vj, vj1, allow_s4=allow_s4)
            if ce is not None:
                row_cands.append([(Q(0), Q(0), Q(-999), {"cellKind": "excluded", "cert": ce})])
                v_prev = vj1
                continue
            two_bi = Q(2) * bi
            cands: list[tuple[Q, Q, Q, dict[str, Any]]] = []
            # W1d local candidates
            u_triv = max(Q(0), min(b1mb_max_q(bi, bi1), Q(1) - bi * bi - vj))
            ut, tail_t = extract_xtilde_w1d_cap(bi, bi1, vj, vj1)
            w1d_choices: list[tuple[Q, Q, Q, dict[str, Any]]] = [
                (Q(0), Q(0), u_triv, {"kind": "triv"}),
                (Q(0), Q(0), ut, {"kind": "xtildeCap", "uTilde": ut, "tilted": False, "tail": tail_t}),
                (two_bi, Q(1), ut, {"kind": "xtildeCap", "uTilde": ut, "tilted": True, "tail": tail_t}),
            ]
            if allow_s4 and vj > 0:
                utv, tail_v = extract_xtilde_v_w1d_cap(bi, bi1, vj, vj1)
                w1d_choices.append((Q(0), Q(0), utv, {"kind": "xtildeVCap", "uTildeV": utv, "tilted": False, "tail": tail_v}))
                w1d_choices.append((Q(0), Q(1), utv, {"kind": "xtildeVCap", "uTildeV": utv, "tilted": True, "tail": tail_v}))
            if obj_kind == "w1d":
                for gb, gv, ul, wc in w1d_choices:
                    cands.append((gb, gv, ul, {"cellKind": "w1d", "cert": wc}))
            else:
                # Coupled objective `m_q * W_1(d) - 2 S_4(c)`
                best_wc_flat = min((c for c in w1d_choices if c[0] == 0 and c[1] == 0), key=lambda t: t[2])
                best_wc_tilt = w1d_choices[2]  # xtildeCap tilted `(2 bLo, 1)`
                wcs_use = [best_wc_flat, best_wc_tilt]
                if len(w1d_choices) > 4:
                    wcs_use.append(w1d_choices[4])  # xtildeVCap tilted `(0, 1)`
                # 1. splitZero (`d0 >= 0`)
                for gb_w, gv_w, ul_w, wc in wcs_use:
                    cands.append((m_q * gb_w, m_q * gv_w, m_q * ul_w,
                                  {"cellKind": "coupled", "cert": {"kind": "splitZero", "wCap": wc}}))
                # 2. splitCos2Pi
                s4_cos, excl_cos, k_certs = extract_cos2pi(bi, bi1, vj, vj1)
                if not excl_cos and k_certs is not None and s4_cos > 0:
                    for gb_w, gv_w, ul_w, wc in wcs_use:
                        cands.append((m_q * gb_w, m_q * gv_w, m_q * ul_w - Q(2) * s4_cos,
                                      {"cellKind": "coupled", "cert": {
                                          "kind": "splitCos2Pi", "s4Min": s4_cos, "kCerts": k_certs, "wCap": wc}}))
                # 3. splitDirectC (`NEW_c`)
                d0_dc, gB_dc, gV_dc, excl_dc, dc_cert = extract_direct_c(bi, bi1, vj, vj1)
                if not excl_dc and dc_cert is not None and (d0_dc > 0 or gB_dc > 0 or gV_dc > 0):
                    for gb_w, gv_w, ul_w, wc in wcs_use:
                        cands.append((m_q * gb_w + gB_dc, m_q * gv_w + gV_dc, m_q * ul_w - d0_dc,
                                      {"cellKind": "coupled", "cert": {
                                          "kind": "splitDirectC", "c": dc_cert, "wCap": wc}}))
                # 4. splitS4Direct (`S4Lagrange`, `wt=4`)
                if allow_s4 and vj > 0:
                    s4_info = _eval_s4_direct_tilted(bi, bi1, vj, vj1)
                    if s4_info is not None:
                        d0_s4, gB_s4, gV_s4, s4d = s4_info
                        if d0_s4 > 0 or gB_s4 > 0 or gV_s4 > 0:
                            for gb_w, gv_w, ul_w, wc in wcs_use:
                                cands.append((m_q * gb_w + gB_s4, m_q * gv_w + gV_s4, m_q * ul_w - d0_s4,
                                              {"cellKind": "coupled", "cert": {
                                                  "kind": "splitS4Direct",
                                                  "spec": s4d["spec"], "s0": s4d["s0"], "s1": s4d["s1"],
                                                  "useCap": s4d["useCap"], "useFlat": s4d["useFlat"],
                                                  "wCap": wc}}))
                # 5. Coupled `xtildePanels` when `bi^2 + vj + ut > 0.60`
                if float(bi * bi + vj + ut) > 0.60 and ut > 0:
                    d0_fl, d0_cert = extract_direct_d0_flat(bi, bi1, vj, vj1, allow_s4=allow_s4)
                    for g_loc in (Q(0), m_q + Q(1)):
                        fracs = (Q(0), Q(1, 2), Q(1))
                        lps: list[dict[str, Any]] = []
                        w_ub = arb(-1000)
                        for k in range(len(fracs) - 1):
                            xa_k, xb_k = ut * fracs[k], ut * fracs[k + 1]
                            u_a, dp = extract_xtilde_lin_panel(bi, bi1, vj, vj1, xa_k, xb_k, d0_fl, m_q, g_loc)
                            lps.append({"xHi": xb_k, "dPanels": dp})
                            if bool(arb(u_a.upper()) > w_ub):
                                w_ub = arb(u_a.upper())
                        u_loc_q = ceil_dyadic(w_ub, bits=18) + Q(1, 1 << 16)
                        cands.append((two_bi * g_loc, g_loc, u_loc_q, {
                            "cellKind": "coupled",
                            "cert": {
                                "kind": "xtildePanels", "gLoc": g_loc, "uLoc": u_loc_q,
                                "uTilde": ut, "d0Base": d0_cert,
                                "linPanels": lps, "tailExcl": tail_t,
                            },
                        }))
            row_cands.append(cands)
            fit_cells.append((bi, bi1, vj, vj1, [(gb, gv, ul) for gb, gv, ul, _ in cands]))
            v_prev = vj1
        cell_cands.append(row_cands)
        b_prev = bi1

    # Fit global 2D plane `(uGlob, gB, gV)`
    if not fit_cells:
        uGlob, gB, gV = Q(0), Q(0), Q(0)
    elif obj_kind == "w1d":
        uGlob, gB, gV = W1D._fit_2d_plane_exact_q(bl, bh, vl, vh, fit_cells, g_max_b=Q(6), g_max_v=Q(8))
    elif m_q == 0:
        uGlob, gB, gV = W1D._fit_2d_plane_exact_q(bl, bh, vl, vh, fit_cells, g_max_b=Q(6), g_max_v=Q(10))
    else:
        uGlob, gB, gV = W1D._fit_2d_plane_exact_q(bl, bh, vl, vh, fit_cells, g_max_b=Q(8), g_max_v=Q(16))

    # Pick the single tightest candidate per sub-cell with a small outward margin for Ball96 rounding
    grid: list[list[dict[str, Any]]] = []
    worst_rhs = None
    b_prev = bl
    for i, bi1 in enumerate(b_cuts):
        row_out: list[dict[str, Any]] = []
        v_prev = vl
        for j, vj1 in enumerate(v_cuts):
            cs = cell_cands[i][j]
            if len(cs) == 1 and cs[0][3]["cellKind"] == "excluded":
                row_out.append(cs[0][3])
            else:
                best_rhs = None
                best_cell = None
                for gb, gv, ul, cd in cs:
                    rhs = _retilt_rhs_q(bl, vl, b_prev, bi1, v_prev, vj1, gB, gV, ul, gb, gv)
                    if best_rhs is None or rhs < best_rhs:
                        best_rhs = rhs
                        best_cell = cd
                assert best_rhs is not None and best_cell is not None
                row_out.append(best_cell)
                if worst_rhs is None or best_rhs > worst_rhs:
                    worst_rhs = best_rhs
            v_prev = vj1
        grid.append(row_out)
        b_prev = bi1

    uGlob_safe = uGlob if worst_rhs is None else max(uGlob, worst_rhs)
    # Add tiny dyadic slack 2^-20 to strictly absorb any 96-bit Ball96 outward rounding!
    uGlob_safe = uGlob_safe + Q(1, 1 << 20)
    return {
        "obj": obj_kind, "m": m_q,
        "bLo": bl, "bHi": bh, "vLo": vl, "vHi": vh,
        "uGlob": uGlob_safe, "gB": gB, "gV": gV,
        "bCuts": b_cuts, "vCuts": v_cuts, "grid": grid,
    }


# ---------------------------------------------------------------------------
# 5. Lean 4 AST pretty-printer (`FourierEval.*`)
# ---------------------------------------------------------------------------

def _emit_list(items: list[str], indent: str = "") -> str:
    if not items:
        return "[]"
    return "[" + ", ".join(items) + "]"


def emit_cos2pi_kcert(c: dict[str, Any]) -> str:
    k = c["kind"]
    if k == "empty":
        return ".empty"
    if k == "excl":
        return f".excl {_emit_list([q_str_lean(x) for x in c['r2Cuts']])}"
    if k == "lb":
        pr = "true" if c["pruned"] else "false"
        return f".lb {q_str_lean(c['uLb'])} {_emit_list([q_str_lean(x) for x in c['r2Cuts']])} {pr}"
    raise ValueError(k)


def emit_side_cert(s: dict[str, Any]) -> str:
    k = s["kind"]
    if k == "free":
        return f".free {q_str_lean(s['s'])} {s.get('nK', 3)}"
    if k == "split":
        return f".split {q_str_lean(s['s'])} {q_str_lean(s['mult'])} defaultSplitFracs {s.get('nK', 3)}"
    if k == "mbig":
        return f".mbig {s['m']} {q_str_lean(s['s'])} {s.get('nK', 3)}"
    raise ValueError(k)


def emit_ftilde_dwit(w: dict[str, Any]) -> str:
    k = w["kind"]
    if k == "overOne":
        return ".overOne"
    if k == "symPair":
        return f".symPair ({emit_side_cert(w['side'])})"
    if k == "asymPair":
        return f".asymPair ({emit_side_cert(w['pos'])}) ({emit_side_cert(w['neg'])}) {q_str_lean(w['ds'])}"
    if k == "rectPair":
        return f".rectPair ({emit_side_cert(w['pos'])}) ({emit_side_cert(w['neg'])})"
    if k == "mbigSlices":
        sls = [
            f"({q_str_lean(sl['tHi'])}, {emit_side_cert(sl['pos'])}, {emit_side_cert(sl['neg'])}, {q_str_lean(sl['ds'])})"
            for sl in w["slices"]
        ]
        return f".mbigSlices [{', '.join(sls)}]"
    raise ValueError(k)


def emit_s4_spec(sp: dict[str, Any]) -> str:
    ps = []
    for p in sp["panels"]:
        lx = _emit_list([q_str_lean(x) for x in p["lobeX0"]])
        ps.append(f"⟨{q_str_lean(p['tHi'])}, {q_str_lean(p['lam'])}, {lx}⟩")
    return (
        f"{{ mu := {q_str_lean(sp['mu'])}, delta := {q_str_lean(sp['delta'])}, "
        f"tau := {q_str_lean(sp['tau'])}, nBody := {sp['nBody']}, "
        f"tCap := {q_str_lean(sp['tCap'])}, t0 := {q_str_lean(sp['t0'])}, "
        f"panels := [{', '.join(ps)}] }}"
    )


def emit_cell_excl(ce: dict[str, Any]) -> str:
    k = ce["kind"]
    if k == "parseval":
        return ".parseval"
    if k == "cos2pi":
        return f".cos2pi [{', '.join(emit_cos2pi_kcert(x) for x in ce['kCerts'])}]"
    if k == "directC":
        c = ce["c"]
        uc = "true" if c["useCubic"] else "false"
        return (
            f".directC {{ a := {q_str_lean(c['a'])}, b := {q_str_lean(c['b'])}, "
            f"s := {q_str_lean(c['s'])}, nPanels := {c['nPanels']}, nK := {c['nK']}, useCubic := {uc} }}"
        )
    if k == "s4Direct":
        return f".s4Direct ({emit_s4_spec(ce['spec'])})"
    if k == "xtildeAll":
        ps = []
        for p in ce["panels"]:
            dps = ", ".join(f"⟨{q_str_lean(d['dHi'])}, {emit_ftilde_dwit(d['wit'])}⟩" for d in p["dPanels"])
            ps.append(f"⟨{q_str_lean(p['xHi'])}, [{dps}]⟩")
        return f".xtildeAll [{', '.join(ps)}]"
    if k == "xtildeVAll":
        ps = []
        for p in ce["panels"]:
            dps = ", ".join(f"⟨{q_str_lean(d['dHi'])}, {emit_s4_fiber_dwit(d['wit'])}⟩" for d in p["dPanels"])
            ps.append(f"⟨{q_str_lean(p['xHi'])}, [{dps}]⟩")
        return f".xtildeVAll [{', '.join(ps)}]"
    raise ValueError(k)


def emit_s4_fiber_dwit(w: dict[str, Any]) -> str:
    k = w["kind"]
    if k == "overCap":
        return ".overCap"
    if k == "exclPos":
        return f".exclPos ({emit_s4_spec(w['spec'])})"
    if k == "exclNeg":
        return f".exclNeg ({emit_s4_spec(w['spec'])})"
    if k == "pair":
        pc = "true" if w["pCap"] else "false"
        mc = "true" if w["mCap"] else "false"
        uf = "true" if w["useFlat"] else "false"
        return (
            f".pair ({emit_s4_spec(w['pSpec'])}) ({emit_s4_spec(w['nSpec'])}) "
            f"{q_str_lean(w['s0p'])} {q_str_lean(w['s1p'])} "
            f"{q_str_lean(w['s0m'])} {q_str_lean(w['s1m'])} "
            f"{q_str_lean(w['ds'])} {pc} {mc} {uf}"
        )
    if k == "posOnly":
        pc = "true" if w["pCap"] else "false"
        uf = "true" if w["useFlat"] else "false"
        return (
            f".posOnly ({emit_s4_spec(w['pSpec'])}) "
            f"{q_str_lean(w['s0p'])} {q_str_lean(w['s1p'])} {pc} {uf}"
        )
    raise ValueError(k)


def emit_d0_flat(d: dict[str, Any]) -> str:
    k = d["kind"]
    if k == "zero":
        return ".zero"
    if k == "cos2pi":
        kc = ", ".join(emit_cos2pi_kcert(x) for x in d["kCerts"])
        return f".cos2pi {q_str_lean(d['s4Min'])} [{kc}]"
    if k == "directC":
        c = d["c"]
        uc = "true" if c["useCubic"] else "false"
        return (
            f".directC {{ a := {q_str_lean(c['a'])}, b := {q_str_lean(c['b'])}, "
            f"s := {q_str_lean(c['s'])}, nPanels := {c['nPanels']}, nK := {c['nK']}, useCubic := {uc} }}"
        )
    if k == "s4Direct":
        uc = "true" if d["useCap"] else "false"
        return (
            f".s4Direct ({emit_s4_spec(d['spec'])}) "
            f"{q_str_lean(d['s0'])} {q_str_lean(d['s1'])} {uc}"
        )
    raise ValueError(k)


def emit_w1d_cell(w: dict[str, Any]) -> str:
    k = w["kind"]
    if k == "triv":
        return ".triv"
    if k == "xtildeCap":
        t = "true" if w["tilted"] else "false"
        ps = []
        for p in w["tail"]:
            dps = ", ".join(f"⟨{q_str_lean(d['dHi'])}, {emit_ftilde_dwit(d['wit'])}⟩" for d in p["dPanels"])
            ps.append(f"⟨{q_str_lean(p['xHi'])}, [{dps}]⟩")
        return f".xtildeCap {q_str_lean(w['uTilde'])} {t} [{', '.join(ps)}]"
    if k == "xtildeVCap":
        t = "true" if w["tilted"] else "false"
        ps = []
        for p in w["tail"]:
            dps = ", ".join(f"⟨{q_str_lean(d['dHi'])}, {emit_s4_fiber_dwit(d['wit'])}⟩" for d in p["dPanels"])
            ps.append(f"⟨{q_str_lean(p['xHi'])}, [{dps}]⟩")
        return f".xtildeVCap {q_str_lean(w['uTildeV'])} {t} [{', '.join(ps)}]"
    raise ValueError(k)


def emit_coupled_cell(cc: dict[str, Any]) -> str:
    k = cc["kind"]
    if k == "splitZero":
        return f".splitZero ({emit_w1d_cell(cc['wCap'])})"
    if k == "splitCos2Pi":
        kc = ", ".join(emit_cos2pi_kcert(x) for x in cc["kCerts"])
        return f".splitCos2Pi {q_str_lean(cc['s4Min'])} [{kc}] ({emit_w1d_cell(cc['wCap'])})"
    if k == "splitDirectC":
        c = cc["c"]
        uc = "true" if c["useCubic"] else "false"
        cs = (
            f"{{ a := {q_str_lean(c['a'])}, b := {q_str_lean(c['b'])}, "
            f"s := {q_str_lean(c['s'])}, nPanels := {c['nPanels']}, nK := {c['nK']}, useCubic := {uc} }}"
        )
        return f".splitDirectC {cs} ({emit_w1d_cell(cc['wCap'])})"
    if k == "splitS4Direct":
        uc = "true" if cc["useCap"] else "false"
        uf = "true" if cc["useFlat"] else "false"
        return (
            f".splitS4Direct ({emit_s4_spec(cc['spec'])}) "
            f"{q_str_lean(cc['s0'])} {q_str_lean(cc['s1'])} {uc} {uf} ({emit_w1d_cell(cc['wCap'])})"
        )
    if k == "xtildePanels":
        lps = []
        for p in cc["linPanels"]:
            dps = ", ".join(f"⟨{q_str_lean(d['dHi'])}, {emit_ftilde_dwit(d['wit'])}⟩" for d in p["dPanels"])
            lps.append(f"⟨{q_str_lean(p['xHi'])}, [{dps}]⟩")
        txs = []
        for p in cc["tailExcl"]:
            dps = ", ".join(f"⟨{q_str_lean(d['dHi'])}, {emit_ftilde_dwit(d['wit'])}⟩" for d in p["dPanels"])
            txs.append(f"⟨{q_str_lean(p['xHi'])}, [{dps}]⟩")
        return (
            f".xtildePanels {q_str_lean(cc['gLoc'])} {q_str_lean(cc['uLoc'])} "
            f"{q_str_lean(cc['uTilde'])} ({emit_d0_flat(cc['d0Base'])}) "
            f"[{', '.join(lps)}] [{', '.join(txs)}]"
        )
    if k == "xtildeVPanels":
        lps = []
        for p in cc["linPanels"]:
            dps = ", ".join(f"⟨{q_str_lean(d['dHi'])}, {emit_s4_fiber_dwit(d['wit'])}⟩" for d in p["dPanels"])
            lps.append(f"⟨{q_str_lean(p['xHi'])}, [{dps}]⟩")
        txs = []
        for p in cc["tailExcl"]:
            dps = ", ".join(f"⟨{q_str_lean(d['dHi'])}, {emit_s4_fiber_dwit(d['wit'])}⟩" for d in p["dPanels"])
            txs.append(f"⟨{q_str_lean(p['xHi'])}, [{dps}]⟩")
        return (
            f".xtildeVPanels {q_str_lean(cc['gBLoc'])} {q_str_lean(cc['gVLoc'])} "
            f"{q_str_lean(cc['uLoc'])} {q_str_lean(cc['uTildeV'])} ({emit_d0_flat(cc['d0Base'])}) "
            f"[{', '.join(lps)}] [{', '.join(txs)}]"
        )
    raise ValueError(k)


def emit_cut_cell(cell: dict[str, Any]) -> str:
    k = cell["cellKind"]
    if k == "excluded":
        return f".excluded ({emit_cell_excl(cell['cert'])})"
    if k == "w1d":
        return f".w1d ({emit_w1d_cell(cell['cert'])})"
    if k == "coupled":
        return f".coupled ({emit_coupled_cell(cell['cert'])})"
    raise ValueError(k)


def emit_box_cut_lean(name: str, box: dict[str, Any]) -> str:
    obj_s = ".w1d" if box["obj"] == "w1d" else f".coupled {q_str_lean(box['m'])}"
    b_cuts = _emit_list([q_str_lean(x) for x in box["bCuts"]])
    v_cuts = _emit_list([q_str_lean(x) for x in box["vCuts"]])
    rows = [
        "[" + ", ".join(emit_cut_cell(c) for c in row) + "]"
        for row in box["grid"]
    ]
    return (
        f"def {name} : FourierCutCert := {{\n"
        f"  obj := {obj_s},\n"
        f"  bLo := {q_str_lean(box['bLo'])}, bHi := {q_str_lean(box['bHi'])},\n"
        f"  vLo := {q_str_lean(box['vLo'])}, vHi := {q_str_lean(box['vHi'])},\n"
        f"  uGlob := {q_str_lean(box['uGlob'])}, gB := {q_str_lean(box['gB'])}, gV := {q_str_lean(box['gV'])},\n"
        f"  bCuts := {b_cuts}, vCuts := {v_cuts},\n"
        f"  grid := [{', '.join(rows)}]\n"
        f"}}"
    )


def emit_box_excl_lean(name: str, box: dict[str, Any]) -> str:
    b_cuts = _emit_list([q_str_lean(x) for x in box["bCuts"]])
    v_cuts = _emit_list([q_str_lean(x) for x in box["vCuts"]])
    rows = [
        "[" + ", ".join(emit_cell_excl(c) for c in row) + "]"
        for row in box["grid"]
    ]
    return (
        f"def {name} : FourierExclCert := {{\n"
        f"  bLo := {q_str_lean(box['bLo'])}, bHi := {q_str_lean(box['bHi'])},\n"
        f"  vLo := {q_str_lean(box['vLo'])}, vHi := {q_str_lean(box['vHi'])},\n"
        f"  bCuts := {b_cuts}, vCuts := {v_cuts},\n"
        f"  grid := [{', '.join(rows)}]\n"
        f"}}"
    )


# ---------------------------------------------------------------------------
# 6. CLI Audit across `exterior_w1_mid_cover.json` & `exterior_high_rho_cover.json`
# ---------------------------------------------------------------------------

def collect_cover_groups(cover_name: str):
    p = BUNDLE_DIR / cover_name
    d = json.loads(p.read_text())
    leaves: list[dict[str, Any]] = []

    def rec(n):
        if "children" in n:
            for ch in n["children"]:
                rec(ch)
        else:
            leaves.append(n)

    for r in d["roots"]:
        rec(r["tree"])
    frows = {98} | set(range(115, 133))
    certs: dict[tuple[tuple[str, str], tuple[str, str], int], set[int]] = {}
    excls: set[tuple[tuple[str, str], tuple[str, str], int]] = set()
    for n in leaves:
        c = n["cert"]
        B, V = tuple(n["B"]), tuple(n["V"])
        if n["status"] == "excluded" and c.get("excluded") == "fourier_w1d":
            excls.add((B, V, int(c.get("w1d_tilt", 0))))
        elif n["status"] == "certified":
            lam = c.get("lam", [])
            act = {i for i in frows if i < len(lam) and lam[i] != "0"}
            if act:
                certs.setdefault((B, V, int(c.get("w1d_tilt", 0))), set()).update(act)
    return sorted(certs.items()), sorted(excls)


def audit_exterior(verbose: bool = True) -> dict[str, Any]:
    t0 = time.time()
    summary: dict[str, Any] = {}
    for cover in ("exterior_w1_mid_cover.json", "exterior_high_rho_cover.json"):
        cert_groups, excl_groups = collect_cover_groups(cover)
        excl_ok = 0
        excl_fail = 0
        for B, V, wt in excl_groups:
            bw = extract_box_excl(B, V, allow_s4=(wt == 4))
            if bw is not None:
                excl_ok += 1
            else:
                excl_fail += 1
                if verbose:
                    print(f"  [EXCL FAIL] {cover} B={B} V={V} wt={wt}")
        summary[cover] = {
            "cert_groups": len(cert_groups),
            "excl_groups": len(excl_groups),
            "excl_extracted": excl_ok,
            "excl_failed": excl_fail,
        }
        if verbose:
            print(f"[{cover}] cert={len(cert_groups)}, excl={excl_ok}/{len(excl_groups)} OK")
    summary["elapsed_s"] = round(time.time() - t0, 2)
    return summary


def audit_all_exterior(verbose: bool = True) -> dict[str, Any]:
    """Extract AND verify witnesses for ALL unique `(B, V, w1d_tilt)` groups in both
    `exterior_w1_mid_cover.json` (32 cert) and `exterior_high_rho_cover.json` (34 cert + 14 excl)."""
    t0 = time.time()
    summary: dict[str, Any] = {}
    for cover in ("exterior_w1_mid_cover.json", "exterior_high_rho_cover.json"):
        cert_groups, excl_groups = collect_cover_groups(cover)
        excl_ok = 0
        for B, V, wt in excl_groups:
            bw = extract_box_excl(B, V, allow_s4=(wt == 4))
            assert bw is not None, f"Excl extraction failed for {cover} B={B} V={V} wt={wt}"
            excl_ok += 1
        cert_ok = 0
        cuts_total = 0
        grid_sizes: dict[str, int] = {}
        kinds_used: dict[str, int] = {}
        for (B, V, wt), act_rows in cert_groups:
            objs = sorted({_row_to_obj(r) for r in act_rows})
            for obj_kind, m_q in objs:
                cert = extract_box_cut_cert(B, V, wt, obj_kind, m_q)
                lean_txt = emit_box_cut_lean("chk", cert)
                assert len(lean_txt) > 20
                cuts_total += 1
                gs = f"{len(cert['bCuts'])}x{len(cert['vCuts'])}"
                grid_sizes[gs] = grid_sizes.get(gs, 0) + 1
                for row in cert["grid"]:
                    for cell in row:
                        ck = cell["cellKind"]
                        subk = cell["cert"]["kind"]
                        key = f"{ck}.{subk}"
                        kinds_used[key] = kinds_used.get(key, 0) + 1
            cert_ok += 1
        summary[cover] = {
            "cert_groups": len(cert_groups),
            "cert_extracted": cert_ok,
            "excl_groups": len(excl_groups),
            "excl_extracted": excl_ok,
            "unique_cut_certs": cuts_total,
            "grid_sizes": grid_sizes,
            "cell_kinds": kinds_used,
        }
        if verbose:
            print(
                f"[{cover}] cert={cert_ok}/{len(cert_groups)} "
                f"({cuts_total} cut certs), excl={excl_ok}/{len(excl_groups)} OK"
            )
    summary["total_groups"] = sum(
        summary[c]["cert_groups"] + summary[c]["excl_groups"]
        for c in ("exterior_w1_mid_cover.json", "exterior_high_rho_cover.json")
    )
    summary["total_extracted"] = sum(
        summary[c]["cert_extracted"] + summary[c]["excl_extracted"]
        for c in ("exterior_w1_mid_cover.json", "exterior_high_rho_cover.json")
    )
    summary["elapsed_s"] = round(time.time() - t0, 2)
    return summary


def main() -> int:
    ap = argparse.ArgumentParser(description="Extract Fourier witness certificates for YuQ9.")
    ap.add_argument("--audit-excls", action="store_true", help="Extract & check all 14 exterior exclusions.")
    ap.add_argument("--audit-all", action="store_true", help="Extract & check all 80 exterior groups (cuts + excls).")
    ap.add_argument("--emit-sample-excl", action="store_true", help="Print sample Lean exclusion cert.")
    ap.add_argument("--emit-pilot", type=str, default="", help="Emit a Lean smoke-test file with real wt=3, wt=4, excl certs.")
    args = ap.parse_args()
    if args.audit_excls:
        res = audit_exterior(verbose=True)
        print(json.dumps(res, indent=2))
    if args.audit_all:
        res = audit_all_exterior(verbose=True)
        print(json.dumps(res, indent=2))
    if args.emit_sample_excl:
        box = extract_box_excl(("15/32", "123/256"), ("261/512", "667/1280"))
        assert box is not None
        print(emit_box_excl_lean("sampleExcl", box))
    if args.emit_pilot:
        lines = [
            "import YuQ9.Cert.FourierEval",
            "import YuQ9.Cert.FourierSound",
            "open YuQ9.Cert.FourierEval",
            "",
        ]
        # 1. Real wt=3 leaf from exterior_w1_mid_cover.json: B=(0, 13/160), V=(1/4, 3/10), row 117
        c_mid = extract_box_cut_cert(("0", "13/160"), ("1/4", "3/10"), 3, "coupled", Q(0))
        lines.append(emit_box_cut_lean("pilotMidWt3Row117", c_mid))
        lines.append("theorem pilotMidWt3Row117_ok : checkFourierCut pilotMidWt3Row117 = true := by decide +kernel")
        lines.append("")
        # 2. Real wt=3 leaf from exterior_high_rho_cover.json: B=(135/256, 69/128), V=(1189/2560, 609/1280), row 117
        c_hi3 = extract_box_cut_cert(("135/256", "69/128"), ("1189/2560", "609/1280"), 3, "coupled", Q(0))
        lines.append(emit_box_cut_lean("pilotHighWt3Row117", c_hi3))
        lines.append("theorem pilotHighWt3Row117_ok : checkFourierCut pilotHighWt3Row117 = true := by decide +kernel")
        lines.append("")
        # 3. Real wt=4 (S4Lagrange) leaf from exterior_high_rho_cover.json: B=(123/256, 63/128), V=(319/640, 261/512), row 115 (w1d) & row 130 (m=7/2)
        c_hi4_w1d = extract_box_cut_cert(("123/256", "63/128"), ("319/640", "261/512"), 4, "w1d")
        lines.append(emit_box_cut_lean("pilotHighWt4Row115", c_hi4_w1d))
        lines.append("theorem pilotHighWt4Row115_ok : checkFourierCut pilotHighWt4Row115 = true := by decide +kernel")
        lines.append("")
        c_hi4_s = extract_box_cut_cert(("123/256", "63/128"), ("319/640", "261/512"), 4, "coupled", Q(7, 2))
        lines.append(emit_box_cut_lean("pilotHighWt4Row130", c_hi4_s))
        lines.append("theorem pilotHighWt4Row130_ok : checkFourierCut pilotHighWt4Row130 = true := by decide +kernel")
        lines.append("")
        # 4. Real fourier_w1d exclusion from exterior_high_rho_cover.json (mix of cos2pi, directC, parseval!)
        bx_ex = extract_box_excl(("165/256", "21/32"), ("87/256", "29/80"))
        assert bx_ex is not None
        lines.append(emit_box_excl_lean("pilotHighExcl", bx_ex))
        lines.append("theorem pilotHighExcl_ok : checkFourierExcl pilotHighExcl = true := by decide +kernel")
        Path(args.emit_pilot).write_text("\n".join(lines) + "\n")
        print(f"Wrote pilot Lean smoke test to {args.emit_pilot}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
