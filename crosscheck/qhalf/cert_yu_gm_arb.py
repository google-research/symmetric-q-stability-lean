#!/usr/bin/env python3
# Copyright 2026 Google LLC
# Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
"""
Standalone 96-Bit Zero-Float flint.arb Proof Certificate for Yu's Conjecture on rho in [0.90, 1]
==============================================================================================

Proves Yu's symmetric q = 1/2 Boolean noise-stability conjecture across rho in [0.90, 1]
(reducing rho in [0.90, 1) to d = (1 - rho)/2 in (0, 0.05]; rho = 1 is trivial):
  For every balanced Boolean function g : {-1, 1}^n -> {0, 1} (E[g] = 1/2),
      E[sqrt(T_rho g) + sqrt(1 - T_rho g)] >= sqrt((1 - rho)/2) + sqrt((1 + rho)/2),
  with equality for rho in [0.90, 1) iff g is a dictator or anti-dictator.

Architecture (Geometric-Mean Asymmetric Induction + Two-Line Cauchy-Schwarz Minimax Duality):
  - Fully self-contained: no LPs, no splines, no external witness or .pkl files.
  - Pure stdlib + flint.arb (ctx.prec = 96), zero float() calls, zero numpy/scipy/math imports.
  - Six self-contained verification stages:
      [Check 0] Kernel G strict concavity G'' < 0 on (0, 1), monotonicity of K_ode(d) and
                d/s(d)^2 on d in [0, 0.0625] supset [0, 0.05], gtilde'(t) < 0 on [0, 1/8],
                and 2*c_{g,hi}*(1/16) < 1.
      [Check 1] Universal closed-form C^1 concave profile S_iso (a1 = 1/256, a2 = 1/4, e_z = 0),
                sup_{c in [a1, a2]} (-S''(c)*S(c)/8) < 0.79186, exact linear half-collar
                c in (0, 1/512], and 5-line analytical small-x closure 0 < x <= 0.002*S(c)
                with per-band exact rational alpha across all 19 bands.
      [Check 2] Pointwise two-point inequality (Theorem 5.1) across 0 <= p0 <= p1 <= 1 and all
                19 bands covering d in (0, 0.05], using exact analytical factorizations on all
                singular loci (corner (0,0), polar quadrant [63/64, 1]^2, top strip
                p1 >= 255/256 via coupled sqrt(d)/sqrt(v) quadratics for d_lo < 0.005 and smooth
                3D (s0, sv, d) centered form for d_lo >= 0.005, (m, z) 4th-order diagonal strip,
                and centered-form off-diagonal body).
      [Check 3] All 20 monotone n <= 3 Boolean base cases continuously over d in [0, 0.05]
                (including exact sqrt(d)-cancelled d -> 0+ limit; strict for all 15 non-constant
                non-dictator functions) plus all 168 monotone n = 4 functions for b_4.
      [Check 4] 2D Cauchy-Schwarz inequality on c in [1/512, 1/2], 0.002*S(c) <= x <= b_4(2c-1)
                at s in {s_lo, s_hi} (exact by strict concavity in s) across all 19 bands, using
                concavity in x + exact 2nd-order Taylor bounds in c + pure-arb (t1, t2) selection.
      [AST]     Built-in Zero-Float & portability AST audit of this file.

Usage:
    python3 cert_yu_gm_arb.py --workers 28
"""

from __future__ import annotations

import argparse
import ast
import multiprocessing as mp
from pathlib import Path
import sys
import time
from flint import arb, ctx

if not __debug__:
    raise RuntimeError("cert_yu_gm_arb.py must run without Python -O / PYTHONOPTIMIZE (assertions required).")


def fmt_ns(ns):
    """Format integer nanosecond duration as centisecond string without IEEE-754 floats."""
    cs = (ns + 5_000_000) // 10_000_000
    return f"{cs // 100}.{cs % 100:02d}"

# ---------------------------------------------------------------------------
# 96-bit precision & exact rational specification
# ---------------------------------------------------------------------------
PREC = 96
ctx.prec = PREC

ZERO = arb(0)
ONE = arb(1)
TWO = arb(2)
THREE = arb(3)
FOUR = arb(4)
FIVE = arb(5)
SIX = arb(6)
EIGHT = arb(8)
HALF = ONE / TWO

# Kernel G_Yu exact rational parameters (alpha is per-band in BAND_SPECS)
L = arb(672) / arb(1000)
U = arb(-174) / arb(1000)
V = arb(197) / arb(1000)

# Profile S_iso exact rational knots (e_z = 0)
A1 = ONE / arb(256)
A2 = ONE / FOUR
C_HALF_COLLAR = ONE / arb(512)
X_SMALL_RATIO = ONE / arb(500)  # 0.002

# Exact 19-band partition covering d in (0, 0.05] (rho in [0.90, 1))
# Format: (name, d_lo_rat, d_hi_rat, alpha_rat, mu_rat, Lam_rat)
# Exact integer numerator / denominator tuples -> exact arb rationals, zero decimal drift!
# Every band preserves >= 1e-3 true pointwise Check 2 slack AND >= 1e-3 normalized Check 4 slack.
BAND_SPECS = [
    # --- High-correlation regime d in (0, 0.005] (rho in [0.99, 1), alpha = 808/1000) ---
    ("B0a", (0, 1),        (1, 100000),   (808, 1000), (8061, 10000), (815, 1000)),
    ("B0b", (1, 100000),   (5, 100000),   (808, 1000), (8086, 10000), (820, 1000)),
    ("B0c", (5, 100000),   (15, 100000),  (808, 1000), (8118, 10000), (825, 1000)),
    ("B0d", (15, 100000),  (3, 10000),    (808, 1000), (8159, 10000), (830, 1000)),
    ("B1a", (3, 10000),    (6, 10000),    (808, 1000), (8199, 10000), (835, 1000)),
    ("B1b", (6, 10000),    (12, 10000),   (808, 1000), (8255, 10000), (845, 1000)),
    ("B2a", (12, 10000),   (22, 10000),   (808, 1000), (8334, 10000), (860, 1000)),
    ("B2b", (22, 10000),   (35, 10000),   (808, 1000), (8427, 10000), (875, 1000)),
    ("B3",  (35, 10000),   (50, 10000),   (808, 1000), (8518, 10000), (890, 1000)),
    # --- Extended regime d in [0.005, 0.050] (rho in [0.90, 0.99], per-band alpha in [0.68, 0.74]) ---
    ("B4",  (50, 10000),   (90, 10000),   (74, 100),   (8624, 10000), (960, 1000)),
    ("B5",  (90, 10000),   (140, 10000),  (72, 100),   (8810, 10000), (970, 1000)),
    ("B6",  (140, 10000),  (200, 10000),  (70, 100),   (8988, 10000), (1000, 1000)),
    ("B7",  (200, 10000),  (260, 10000),  (70, 100),   (9160, 10000), (970, 1000)),
    ("B8",  (260, 10000),  (320, 10000),  (68, 100),   (9305, 10000), (1000, 1000)),
    ("B9",  (320, 10000),  (370, 10000),  (68, 100),   (9432, 10000), (990, 1000)),
    ("B10", (370, 10000),  (420, 10000),  (68, 100),   (9528, 10000), (975, 1000)),
    ("B11", (420, 10000),  (460, 10000),  (68, 100),   (9616, 10000), (980, 1000)),
    ("B12", (460, 10000),  (485, 10000),  (68, 100),   (9682, 10000), (985, 1000)),
    ("B13", (485, 10000),  (500, 10000),  (68, 100),   (9722, 10000), (985, 1000)),
]


def rat(pair):
    return arb(pair[0]) / arb(pair[1])


# ---------------------------------------------------------------------------
# Sound arb primitive utilities (Zero-Float, exact radius-0 endpoint comparisons)
# ---------------------------------------------------------------------------
def arb_min_lo(a, b):
    """Exact radius-0 lower bound <= min(a, b), sound even for overlapping balls (forbids NaN/Inf)."""
    assert a.is_finite() and b.is_finite(), f"Non-finite input to arb_min_lo: {a}, {b}"
    al, bl = a.lower(), b.lower()
    return al if bool(al < bl) else bl


def arb_max_hi(a, b):
    """Exact radius-0 upper bound >= max(a, b), sound even for overlapping balls (forbids NaN/Inf)."""
    assert a.is_finite() and b.is_finite(), f"Non-finite input to arb_max_hi: {a}, {b}"
    ah, bh = a.upper(), b.upper()
    return ah if bool(ah > bh) else bh


def arb_min_hi(a, b):
    """Tighter of two valid upper bounds (exact radius-0, forbids NaN/Inf)."""
    assert a.is_finite() and b.is_finite(), f"Non-finite input to arb_min_hi: {a}, {b}"
    ah, bh = a.upper(), b.upper()
    return ah if bool(ah < bh) else bh


def arb_max_lo(a, b):
    """Tighter of two valid lower bounds (exact radius-0, forbids NaN/Inf)."""
    assert a.is_finite() and b.is_finite(), f"Non-finite input to arb_max_lo: {a}, {b}"
    al, bl = a.lower(), b.lower()
    return al if bool(al > bl) else bl


def arb_min(a, b):
    return arb_min_lo(a, b)


def arb_max(a, b):
    return arb_max_hi(a, b)


def sqrt_nonneg(x):
    """Sound, tight enclosure of sqrt(max(0, x)) on any finite arb ball without nan at 0."""
    assert x.is_finite(), f"Non-finite input to sqrt_nonneg: {x}"
    lo = arb(x.lower())
    hi = arb(x.upper())
    if bool(hi <= ZERO):
        return ZERO
    if bool(lo <= ZERO):
        return ZERO.union(hi.sqrt())
    return lo.sqrt().union(hi.sqrt())


def eta0_arb(d):
    if bool(d == ZERO):
        return ZERO
    return d.sqrt() - d / (ONE + (ONE - d).sqrt())


def s_arb(d):
    return TWO * eta0_arb(d)


def K_ode_arb(d):
    """4*d*(1-d)/s(d)^2 = (1-d)/(1 - sqrt(d)/(1+sqrt(1-d)))^2."""
    if bool(d == ZERO):
        return ONE
    den = ONE - d.sqrt() / (ONE + (ONE - d).sqrt())
    return (ONE - d) / (den * den)


def d_over_s2_arb(d):
    """d / s(d)^2 = 1 / (4*(1 - sqrt(d)/(1+sqrt(1-d)))^2)."""
    if bool(d == ZERO):
        return ONE / FOUR
    den = ONE - d.sqrt() / (ONE + (ONE - d).sqrt())
    return ONE / (FOUR * den * den)


def b_arb(p):
    return TWO * (sqrt_nonneg(p) + sqrt_nonneg(ONE - p) - ONE)


def G_arb(p):
    h = b_arb(p)
    return h * (ONE + (TWO * p - ONE) / (ONE + h * (L + U * h + V * h * h)))


# ---------------------------------------------------------------------------
# Exact Taylor polynomial (jet) arithmetic: [f, f', f''/2!, ..., f^(K)/K!]
# ---------------------------------------------------------------------------
def tj_mul(a, b):
    n = len(a)
    out = []
    for k in range(n):
        acc = ZERO
        for i in range(k + 1):
            acc = acc + a[i] * b[k - i]
        out.append(acc)
    return tuple(out)


def tj_div(a, b):
    n = len(a)
    q = []
    b0 = b[0]
    for k in range(n):
        acc = a[k]
        for i in range(k):
            acc = acc - q[i] * b[k - i]
        q.append(acc / b0)
    return tuple(q)


def tj_sqrt(a):
    n = len(a)
    s = [a[0].sqrt()]
    two_s0 = TWO * s[0]
    for k in range(1, n):
        acc = a[k]
        for i in range(1, k):
            acc = acc - s[i] * s[k - i]
        s.append(acc / two_s0)
    return tuple(s)


def G_taylor(p, order=4):
    """Exact Taylor coefficients [G, G', G''/2!, ..., G^(order)/order!] on p in (0, 1)."""
    z = (ZERO,) * (order - 1)
    pj = (p, ONE) + z
    om = (ONE - p, -ONE) + z
    sp = tj_sqrt(pj)
    som = tj_sqrt(om)
    h = tuple(TWO * (sp[k] + som[k] - (ONE if k == 0 else ZERO)) for k in range(order + 1))
    h2 = tj_mul(h, h)
    lam = tuple((L if k == 0 else ZERO) + U * h[k] + V * h2[k] for k in range(order + 1))
    hlam = tj_mul(h, lam)
    den = (ONE + hlam[0],) + hlam[1:]
    num = (TWO * p - ONE, TWO) + z
    frac = tj_div(num, den)
    fac = (ONE + frac[0],) + frac[1:]
    return tj_mul(h, fac)


def G_jet(p):
    """(G(p), G'(p), G''(p)) on p strictly inside (0, 1)."""
    t = G_taylor(p, order=2)
    return (t[0], t[1], TWO * t[2])


def psi_jet(t):
    """Exact (psi(t), psi'(t), psi''(t)) for psi(t) = (4*L*t^2 - G(t^2))/t^3 on t in [0, 0.75]."""
    tj = (t, ONE, ZERO)
    om = (ONE - t * t, -TWO * t, -ONE)
    sq = tj_sqrt(om)
    den1 = (ONE + sq[0], sq[1], sq[2])
    frac1 = tj_div((TWO * t, TWO, ZERO), den1)
    beta = (TWO - frac1[0], -frac1[1], -frac1[2])
    h = tj_mul(tj, beta)
    h2 = tj_mul(h, h)
    lam = (L + U * h[0] + V * h2[0], U * h[1] + V * h2[1], U * h[2] + V * h2[2])
    t1 = tj_div((TWO * L * (TWO + beta[0]), TWO * L * beta[1], TWO * L * beta[2]), den1)
    b2 = tj_mul(beta, beta)
    b3 = tj_mul(b2, beta)
    t2 = tj_mul(b3, (U + V * h[0], V * h[1], V * h[2]))
    t3 = tj_mul((TWO * beta[0], TWO * beta[1], TWO * beta[2]), (TWO * L * lam[0] - ONE, TWO * L * lam[1], TWO * L * lam[2]))
    num = (t1[0] - t2[0] + t3[0], t1[1] - t2[1] + t3[1], t1[2] - t2[2] + t3[2])
    hl = tj_mul(h, lam)
    res = tj_div(num, (ONE + hl[0], hl[1], hl[2]))
    return (res[0], res[1], TWO * res[2])


def psi_val(t):
    """Cancellation-free psi(t) = (4*L*t^2 - G(t^2))/t^3 on t in [0, 0.75]."""
    sq = (ONE - t * t).sqrt()
    den1 = ONE + sq
    beta = TWO - TWO * t / den1
    h = t * beta
    lam = L + h * (U + V * h)
    t1 = TWO * L * (TWO + beta) / den1
    t2 = (beta ** 3) * (U + V * h)
    t3 = TWO * beta * (TWO * L * lam - ONE)
    return (t1 - t2 + t3) / (ONE + h * lam)


def gtilde_val(t):
    """Cancellation-free G(1 - t^2) / t = 4 - 4*t*(L + 1/(1+sqrt(1-t^2)) - t*psi(t)/4)."""
    sq = (ONE - t * t).sqrt()
    return FOUR - FOUR * t * (L + ONE / (ONE + sq) - t * psi_val(t) / FOUR)


def Kd_r_arb(r, d):
    """Exact Kd(r^2, 1, d) for r >= 0 without sqrt of zero-containing balls."""
    r2 = r * r
    m = r2 + d * (ONE - d) * (ONE - r2) ** 2
    sm = m.sqrt()
    d1 = sm + r
    d2 = (r2 + ONE + TWO * sm).sqrt() + r + ONE
    return ONE / (d1 * d2)


def Kd_ab_arb(a, b, d):
    """Exact Kd(a, b, d) for 0 <= a <= b <= 1 with b > 0, safe at a = 0 for d in (0, 1/2]."""
    ab = a * b
    m = ab + d * (ONE - d) * (b - a) ** 2
    sm = sqrt_nonneg(m)
    sa = sqrt_nonneg(a)
    sb = sqrt_nonneg(b)
    d1 = sm + sa * sb
    d2 = sqrt_nonneg(a + b + TWO * sm) + sa + sb
    return ONE / (d1 * d2)


def G_deriv_pt(p):
    """Exact G'(p) at a point p in [0, 1)."""
    if bool(p == ZERO):
        return FOUR * L
    if bool(p <= ONE / arb(16)):
        t = p.sqrt()
        pj = psi_jet(t)
        return FOUR * L - t * (THREE * pj[0] + t * pj[1]) / TWO
    return G_jet(p)[1]


def G_deriv_safe(p_lo, p_hi):
    """Exact certified enclosure of strictly decreasing G'(p) on [p_lo, p_hi] (using G'' < 0)."""
    gp_hi = G_deriv_pt(p_lo)
    gp_lo = G_deriv_pt(p_hi)
    return arb(gp_lo.lower()).union(arb(gp_hi.upper()))


def G_val_encl(p_lo, p_hi):
    """Exact certified enclosure of concave G(p) on [p_lo, p_hi] subset [0, 1]."""
    if bool(p_lo == ONE) and bool(p_hi == ONE):
        return ZERO
    ga = G_arb(p_lo)
    gb = G_arb(p_hi)
    glo = arb_min(arb(ga.lower()), arb(gb.lower()))
    assert bool(p_lo < ONE), f"G_val_encl invalid p_lo >= 1: {p_lo}"
    gp_lo = G_deriv_pt(p_lo)
    if bool(gp_lo <= ZERO):
        ghi = arb(ga.upper())
    elif bool(p_hi < ONE):
        gp_hi = G_deriv_pt(p_hi)
        if bool(gp_hi >= ZERO):
            ghi = arb(gb.upper())
        elif bool(gp_lo > ZERO) and bool(gp_hi < ZERO):
            num = gp_lo * gb - gp_hi * ga + gp_lo * (-gp_hi) * (p_hi - p_lo)
            ghi = arb((num / (gp_lo - gp_hi)).upper())
        else:
            ghi = arb((ga + arb_max(ZERO, arb(gp_lo.upper())) * (p_hi - p_lo)).upper())
    else:
        ghi = arb((ga + arb_max(ZERO, arb(gp_lo.upper())) * (p_hi - p_lo)).upper())
    g_iv = G_arb(p_lo.union(p_hi))
    if g_iv.is_finite():
        ghi = arb_min_hi(ghi, g_iv)
    assert glo.is_finite() and ghi.is_finite(), f"Non-finite G_val_encl on [{p_lo}, {p_hi}]"
    return glo.union(ghi)


def sh_encl_nonneg(p0_lo, p0_hi, p1_lo, p1_hi):
    """Exact enclosure of sh = (p1 - G(p1)/(4L)) - (p0 - G(p0)/(4L)) using strict monotonicity."""
    def f_sh(p):
        return p - G_arb(p) / (FOUR * L)
    lo = f_sh(p1_lo) - f_sh(p0_hi)
    hi = f_sh(p1_hi) - f_sh(p0_lo)
    return arb(lo.lower()).union(arb(hi.upper()))


def quad_min_on_interval(q0, q1, q2, x_lo, x_hi):
    """Exact certified lower bound for q0 + q1*x + q2*x^2 on x in [x_lo, x_hi]."""
    v_lo = q0 + x_lo * (q1 + q2 * x_lo)
    v_hi = q0 + x_hi * (q1 + q2 * x_hi)
    best = arb_min(arb(v_lo.lower()), arb(v_hi.lower()))
    if bool(q2 > ZERO):
        xv = -q1 / (TWO * q2)
        if bool(xv.upper() >= x_lo.lower()) and bool(xv.lower() <= x_hi.upper()):
            vv = q0 - (q1 * q1) / (FOUR * q2)
            best = arb_min_lo(best, vv)
    elif not bool(q2 <= ZERO):
        x_iv = x_lo.union(x_hi)
        v_iv = q0 + x_iv * (q1 + q2 * x_iv)
        best = arb_min(best, arb(v_iv.lower()))
    return best


def precompute_corner_consts(T_max, n_sub=8):
    """Certified bounds on t in [0, T_max] for w0, phi1, psi, cg, cq."""
    w0_lo, w0_hi = arb(100), arb(-100)
    phi1_hi = arb(0)
    psi_hi = arb(-100)
    cg_hi = arb(0)
    cq_lo = arb(100)
    for k in range(n_sub):
        tk = (T_max * arb(k) / arb(n_sub)).union(T_max * arb(k + 1) / arb(n_sub))
        pj = psi_jet(tk)
        w0 = (THREE * pj[0] + FIVE * tk * pj[1] + tk * tk * pj[2]) / FOUR
        phi1 = (THREE * pj[0] + tk * pj[1]) / TWO
        cg = L + ONE / (ONE + (ONE - tk * tk).sqrt()) - tk * pj[0] / FOUR
        cq = ONE / (ONE - tk * tk).sqrt() - tk * phi1 / TWO
        w0_lo = arb_min(w0_lo, arb(w0.lower()))
        w0_hi = arb_max(w0_hi, arb(w0.upper()))
        phi1_hi = arb_max(phi1_hi, arb(phi1.upper()))
        psi_hi = arb_max(psi_hi, arb(pj[0].upper()))
        cg_hi = arb_max(cg_hi, arb(cg.upper()))
        cq_lo = arb_min(cq_lo, arb(cq.lower()))
    return dict(w0_lo=w0_lo, w0_hi=w0_hi, phi1_hi=phi1_hi, psi_hi=psi_hi, cg_hi=cg_hi, cq_lo=cq_lo)


# ---------------------------------------------------------------------------
# Universal Closed-Form C^1 Concave Symmetric Profile S_iso
# ---------------------------------------------------------------------------
PI = arb.pi()
SQRT2 = TWO.sqrt()
SQRT_PI = PI.sqrt()


def Y_val_deriv_left(c):
    """Exact (Y(c), Y'(c)) for Y(c) = sqrt(2*pi)*I(c) = exp(-Phi^{-1}(c)^2 / 2) on c in (0, 1/2]."""
    e = (TWO * c).erfcinv()
    Y = (-(e * e)).exp()
    Yp = TWO * SQRT_PI * e
    return Y, Yp


_Y1, _Y1p = Y_val_deriv_left(A1)
_Y2, _Y2p = Y_val_deriv_left(A2)
_WY1 = _Y1 - A1 * _Y1p
_WY2 = _Y2 - A2 * _Y2p
RHO_ISO = _WY2 / (_WY2 - _WY1)
KAP0_ISO = _Y2p + RHO_ISO * (_Y1p - _Y2p)


def _S_val_exact_pt(p):
    """Evaluate S_iso at an EXACT finite radius-0 arb point p in [0, 1]."""
    assert p.is_finite() and p.is_exact() and bool(p >= ZERO) and bool(p <= ONE), (
        f"Invalid point passed to _S_val_exact_pt: {p}"
    )
    if bool(p > HALF):
        p = ONE - p
        assert p.is_finite() and p.is_exact(), f"Non-exact reflection in _S_val_exact_pt: {p}"
    if bool(p <= ZERO):
        return ZERO
    if bool(p <= A1):
        return KAP0_ISO * p
    Yp, _ = Y_val_deriv_left(p)
    if bool(p >= A2):
        return Yp
    return KAP0_ISO * p - RHO_ISO * (_Y1 + _Y1p * (p - A1) - Yp)


def _S_deriv_exact_pt(p):
    """Evaluate S_iso' at an EXACT finite radius-0 arb point p in [0, 1]."""
    assert p.is_finite() and p.is_exact() and bool(p >= ZERO) and bool(p <= ONE), (
        f"Invalid point passed to _S_deriv_exact_pt: {p}"
    )
    if bool(p > HALF):
        return -_S_deriv_exact_pt(ONE - p)
    if bool(p == HALF):
        return ZERO
    if bool(p <= A1):
        return KAP0_ISO
    _, Ypp = Y_val_deriv_left(p)
    if bool(p >= A2):
        return Ypp
    return KAP0_ISO - RHO_ISO * (_Y1p - Ypp)


def S_val_pt(c):
    """Sound enclosure of concave symmetric S_iso(c) on ANY finite arb ball c subset [0, 1],
    100% sound even if c straddles knots 0, a1, a2, 1/2, 1-a2, 1-a1, 1."""
    assert c.is_finite(), f"Non-finite input to S_val_pt: {c}"
    cl = c.lower()
    ch = c.upper()
    assert bool(cl >= ZERO) and bool(ch <= ONE), f"Out-of-domain input to S_val_pt: {c}"
    if bool(cl == ch):
        return _S_val_exact_pt(cl)
    vl = _S_val_exact_pt(cl)
    vh = _S_val_exact_pt(ch)
    lo = arb_min_lo(vl, vh)
    hi = arb_max_hi(vl, vh)
    if bool(cl < HALF) and bool(ch > HALF):
        hi = ONE
    return lo.union(hi)


def S_deriv_pt(c):
    """Sound enclosure of non-increasing S_iso'(c) on ANY finite arb ball c subset [0, 1],
    100% sound even if c straddles knots a1, a2, 1/2, 1-a2, 1-a1."""
    assert c.is_finite(), f"Non-finite input to S_deriv_pt: {c}"
    cl = c.lower()
    ch = c.upper()
    assert bool(cl >= ZERO) and bool(ch <= ONE), f"Out-of-domain input to S_deriv_pt: {c}"
    if bool(cl == ch):
        return _S_deriv_exact_pt(cl)
    return _S_deriv_exact_pt(ch).lower().union(_S_deriv_exact_pt(cl).upper())


def S_d2_encl(u_lo, u_hi):
    """Exact certified enclosure of piecewise S''(u) <= 0 on [u_lo, u_hi] subset [0, 1],
    100% sound even for nonzero-radius balls straddling knots a1, a2, 1-a2, 1-a1 and 1/2."""
    assert u_lo.is_finite() and u_hi.is_finite(), f"Non-finite input to S_d2_encl: {u_lo}, {u_hi}"
    ul = u_lo.lower()
    uh = u_hi.upper()
    assert bool(ul <= uh), f"Inverted interval in S_d2_encl: [{ul}, {uh}]"
    assert bool(ul >= ZERO) and bool(uh <= ONE), f"Out-of-domain input to S_d2_encl: [{ul}, {uh}]"
    if bool(uh <= HALF):
        w_lo, w_hi = ul, uh
    elif bool(ul >= HALF):
        w_lo, w_hi = (ONE - uh).lower(), (ONE - ul).upper()
    else:
        w_lo = arb_min_lo(ul, ONE - uh)
        w_hi = HALF
    lo_all = None
    hi_all = None

    def add_rng(a, b):
        nonlocal lo_all, hi_all
        al, bh = a.lower(), b.upper()
        lo_all = al if lo_all is None else arb_min_lo(lo_all, al)
        hi_all = bh if hi_all is None else arb_max_hi(hi_all, bh)

    is_pt = bool(w_lo == w_hi)
    if bool(w_lo < A1) or (is_pt and bool(w_lo == A1)):
        add_rng(ZERO, ZERO)
    if (bool(w_lo < A2) and bool(w_hi > A1)) or (is_pt and (bool(w_lo == A1) or bool(w_lo == A2))):
        p_lo = arb_max_lo(w_lo, A1)
        p_hi = arb_min_hi(w_hi, A2)
        Y_lo, _ = Y_val_deriv_left(p_lo)
        Y_hi, _ = Y_val_deriv_left(p_hi)
        add_rng(-TWO * PI * RHO_ISO / Y_lo, -TWO * PI * RHO_ISO / Y_hi)
    if bool(w_hi > A2) or (is_pt and bool(w_hi == A2)):
        p_lo = arb_max_lo(w_lo, A2)
        p_hi = w_hi
        Y_lo, _ = Y_val_deriv_left(p_lo)
        Y_hi = ONE if bool(p_hi == HALF) else Y_val_deriv_left(p_hi)[0]
        add_rng(-TWO * PI / Y_lo, -TWO * PI / Y_hi)
    return lo_all.union(hi_all)


# ===========================================================================
# CHECK 0: Analytical Kernel & Monotonicity Lemmas
# ===========================================================================
def run_check0():
    t0 = time.perf_counter_ns()
    # 0a. Exact integer rational band partition coverage check: d in (0, 0.05]
    assert BAND_SPECS[0][1][0] == 0 and BAND_SPECS[0][1][1] > 0, "First band must start at 0"
    assert BAND_SPECS[-1][2][0] * 100 == 5 * BAND_SPECS[-1][2][1], "Last band must end at 0.05"
    for i in range(len(BAND_SPECS) - 1):
        p_hi, q_hi = BAND_SPECS[i][2]
        p_lo, q_lo = BAND_SPECS[i + 1][1]
        assert p_hi * q_lo == p_lo * q_hi, f"Band gap after {BAND_SPECS[i][0]}"
    for nm, dl, dh, al_p, mu_p, lam_p in BAND_SPECS:
        assert dl[1] > 0 and dh[1] > 0 and al_p[1] > 0 and mu_p[0] > 0 and mu_p[1] > 0 and lam_p[1] > 0, (
            f"Non-positive rational denominator or mu on {nm}"
        )
        assert dh[0] * dl[1] > dl[0] * dh[1], f"Empty band {nm}"
        assert al_p[0] * 2 > al_p[1] and al_p[0] < al_p[1], f"alpha not in (1/2, 1) on {nm}"
        assert lam_p[0] * mu_p[1] > mu_p[0] * lam_p[1], f"Lam <= mu on {nm}"

    # 0b. Strict global concavity G''(p) < 0 on ALL p in (0, 1):
    #   (i)  p in (0, 1/16], t = sqrt(p) in (0, 1/4]: -G''(t^2) = w0(t)/t > 0
    #   (ii) p in [15/16, 1), t = sqrt(1-p) in (0, 1/4]: -G''(1-t^2) = (1 - t^2*w0(t))/t^3 + (1-t^2)^{-3/2} > 0
    min_w0 = arb(100)
    min_1mt2w0 = arb(100)
    for k in range(16):
        tk = (arb(k) / arb(64)).union(arb(k + 1) / arb(64))
        pj = psi_jet(tk)
        w0 = (THREE * pj[0] + FIVE * tk * pj[1] + tk * tk * pj[2]) / FOUR
        assert bool(w0 > ZERO), f"w0 not > 0 on {tk}: {w0}"
        min_w0 = arb_min(min_w0, arb(w0.lower()))
        rem = ONE - tk * tk * w0
        assert bool(rem > ZERO), f"1 - t^2*w0 not > 0 on {tk}: {rem}"
        min_1mt2w0 = arb_min(min_1mt2w0, arb(rem.lower()))

    #   (iii) Interior p in [1/16, 15/16]: -G''(p) > 0 via adaptive bisection
    min_gpp_int = arb(100)
    stk_gpp = [(ONE / arb(16) + arb(k) * arb(14) / (arb(16) * arb(32)),
                ONE / arb(16) + arb(k + 1) * arb(14) / (arb(16) * arb(32))) for k in range(32)]
    n_gpp_int = 0
    while stk_gpp:
        pa, pb = stk_gpp.pop()
        n_gpp_int += 1
        neg_gpp = -G_jet(pa.union(pb))[2]
        if bool(neg_gpp > ZERO):
            min_gpp_int = arb_min_lo(min_gpp_int, neg_gpp)
        else:
            assert n_gpp_int < 2000, f"-G'' not > 0 on [{pa},{pb}]: {neg_gpp}"
            pm = (pa + pb) / TWO
            stk_gpp.append((pa, pm))
            stk_gpp.append((pm, pb))

    # 0c. Certify gtilde'(t) < 0 on t in [0, 1/8] (used in Check 2 Region 2 Method B)
    max_gtp = arb(-100)
    for k in range(8):
        tk = (arb(k) / arb(64)).union(arb(k + 1) / arb(64))
        pj = psi_jet(tk)
        sq = (ONE - tk * tk).sqrt()
        # gtilde(t) = 4 - 4*t*L - 4*t/(1+sq) + t^2*psi(t)
        # gtilde'(t) = -4*L - 4/(sq*(1+sq)) + 2*t*psi(t) + t^2*psi'(t)
        # Check d/dt [t/(1+sq)] = ((1+sq) + t^2/sq)/(1+sq)^2 = (sq + 1 - t^2 + t^2)/(sq*(1+sq)^2) = 1/(sq*(1+sq))!
        gtp = -FOUR * L - FOUR / (sq * (ONE + sq)) + TWO * tk * pj[0] + tk * tk * pj[1]
        assert bool(gtp < ZERO), f"gtilde' not < 0 on {tk}: {gtp}"
        max_gtp = arb_max(max_gtp, arb(gtp.upper()))
    assert bool(gtilde_val(ONE / EIGHT) > ZERO), "gtilde(1/8) not > 0"

    # 0d. Certify K_ode(t^2) = (1 - t^2)/(1 - t/(1+sqrt(1-t^2)))^2 is strictly increasing in t on [0, 1/4]
    #     (covers d = t^2 in [0, 0.0625] supset [0, 0.05]!), and f'(t) < 0 so d/s(d)^2 = 1/(4*f(t)^2) is strictly increasing!
    min_dkode = arb(100)
    for k in range(16):
        tk = (arb(k) / arb(64)).union(arb(k + 1) / arb(64))
        om = (ONE - tk * tk, -TWO * tk)
        sq = tj_sqrt(om)
        den1 = (ONE + sq[0], sq[1])
        frac = tj_div((tk, ONE), den1)
        f = (ONE - frac[0], -frac[1])
        assert bool(f[0] > ZERO) and bool(f[1] < ZERO), f"f(t) <= 0 or f'(t) >= 0 on {tk}"
        f2 = tj_mul(f, f)
        kode_j = tj_div(om, f2)
        assert bool(kode_j[1] > ZERO), f"d/dt K_ode(t^2) not > 0 on {tk}: {kode_j[1]}"
        min_dkode = arb_min(min_dkode, arb(kode_j[1].lower()))

    # 0e. Check G(p) + G(1-p) == 2*b(p) sanity & 2*cg_hi*sqrt(delta_1) < 1 for Region 3a
    sym_err = G_arb(ONE / THREE) + G_arb(TWO / THREE) - TWO * b_arb(ONE / THREE)
    assert sym_err.is_finite() and bool(sym_err.contains(ZERO))
    c_d1 = precompute_corner_consts(ONE / arb(16), n_sub=8)
    assert bool(TWO * c_d1["cg_hi"] * (ONE / arb(16)) < ONE), "Monotonicity condition 2*cg*T1 < 1 failed"

    return dict(
        wall_ns=time.perf_counter_ns() - t0,
        min_w0=min_w0,
        min_1mt2w0=min_1mt2w0,
        min_gpp_int=min_gpp_int,
        max_gtp=max_gtp,
        min_dkode=min_dkode,
        n_intervals=16 + n_gpp_int + 8 + 16 + 8,
    )


# ===========================================================================
# CHECK 1: Profile S_iso, Curvature Ceiling, Small-x & Linear Half-Collar
# ===========================================================================
def run_check1():
    t0 = time.perf_counter_ns()
    # 1a. Verify RHO_ISO > 1, KAP0_ISO > 0, exact C^1 gluing at A1 and A2
    assert bool(RHO_ISO > ONE), f"RHO_ISO not > 1: {RHO_ISO}"
    assert bool(KAP0_ISO > ZERO), f"KAP0_ISO not > 0: {KAP0_ISO}"
    # C^0 & C^1 agreement at A1 and A2:
    s_a1_l = KAP0_ISO * A1
    s_a1_r = KAP0_ISO * A1 - RHO_ISO * (_Y1 + _Y1p * (A1 - A1) - _Y1)
    d_s1 = s_a1_l - s_a1_r
    assert d_s1.is_finite() and bool(d_s1.contains(ZERO))
    s_a2_l = KAP0_ISO * A2 - RHO_ISO * (_Y1 + _Y1p * (A2 - A1) - _Y2)
    d_s2 = s_a2_l - _Y2
    assert d_s2.is_finite() and bool(d_s2.contains(ZERO))
    sp_a1_r = KAP0_ISO - RHO_ISO * (_Y1p - _Y1p)
    d_sp1 = sp_a1_r - KAP0_ISO
    assert d_sp1.is_finite() and bool(d_sp1.contains(ZERO))
    sp_a2_l = KAP0_ISO - RHO_ISO * (_Y1p - _Y2p)
    d_sp2 = sp_a2_l - _Y2p
    assert d_sp2.is_finite() and bool(d_sp2.contains(ZERO))
    # Verify 0.002 * S(c) < 2*c everywhere (since S(c) <= KAP0_ISO * c and 0.002*KAP0_ISO < 2)
    assert bool(X_SMALL_RATIO * KAP0_ISO < TWO)

    # 1b. Exact analytical proof of sup_{c in [A1, A2]} (-S''(c)*S(c)/8) == (pi/4)*RHO_ISO < 0.79186!
    # Proof (0 subintervals needed):
    #   On [A1, A2], Y''(c) = -2*pi/Y(c) < 0 and S''(c) = RHO_ISO * Y''(c) with RHO_ISO > 1, so
    #   (Y - S)''(c) = (RHO_ISO - 1) * (2*pi / Y(c)) > 0 (strictly convex).
    #   Since (Y - S)(A2) = 0 and (Y - S)'(A2) = 0 (C^1 matching verified above),
    #   S(c) <= Y(c) for ALL c in [A1, A2], with equality iff c = A2.
    #   Hence -S''(c)*S(c)/8 = (pi*RHO_ISO/4)*(S(c)/Y(c)) <= pi*RHO_ISO/4 everywhere on [A1, A2]
    #   (and == pi/4 < pi*RHO_ISO/4 on core [A2, 1/2], and == 0 on [0, A1]).
    assert bool(S_val_pt(A1) < _Y1), "Sanity check S(A1) < Y(A1) failed"
    K_sup = (PI * RHO_ISO / FOUR).upper()
    assert bool(K_sup < arb(79186) / arb(100000)), f"K_sup >= 0.79186: {K_sup}"
    n_col = 0

    # 1c. Exact 5-line analytical small-x closure (0 < x <= 0.002*S(c), c in [1/512, 1/2])
    #     AND linear half-collar closure (c in (0, 1/512], 0 < x <= 2*c) for ALL 19 bands!
    # Proof summary (exact for all u in (0, u_max], s in [0, s_hi], per-band alpha in (1/2, 1)):
    #   Let t = sqrt(1 - u^2), delta = (1-t)/(2*Lam) = u^2/(2*Lam*(1+t)), gamma = (s/(2L))*sqrt(mu/Lam)*u.
    #   Then 1 - 4*c1*c2 = 2*delta - delta^2 + ((2*al-1)*delta + gamma)^2
    #                    <= 2*delta + gamma^2 + 2*(2*al-1)*delta*gamma   [since 1 - (2*al-1)^2 > 0]
    #                    <= u^2 * [1/(Lam*(1+t_min)) + (mu/Lam)*(s_hi/(2L))^2 + (2*al-1)/(Lam*(1+t_min))*(s_hi/(2L))*sqrt(mu/Lam)*u_max].
    #   Also 1 - 4*c1*c2 is strictly increasing in (delta, gamma) on delta <= 1/2, so
    #   1 + 2*sqrt(c1*c2) >= 1 + 2*sqrt(c1(t_min, s_hi)*c2(t_min, s_hi)) =: D_min.
    #   Hence 1 - 2*sqrt(c1*c2) = (1 - 4*c1*c2)/(1 + 2*sqrt(c1*c2)) <= ((1 + kap_hi)/(4*Lam)) * u^2.
    #   Picking u = 2*sqrt(Lam*mu)*x / ((1 + kap_hi)*S(c)) <= u_max gives:
    #     Phi(s; t, t) - S(c) >= (mu/(1 + kap_hi) - K_sup / (1 - KAP0_ISO/1000)) * (x^2 / S(c)) > 0!
    #   On linear half-collar c in (0, 1/512], x in (0, 2c]: A == 0 identically, so picking
    #   u = min(u_max, 2*sqrt(Lam*mu)*x / ((1 + kap_hi)*S(c))) > 0 gives strict excess > 0!
    u_max = ONE / arb(200)  # 0.005
    t_min = (ONE - u_max * u_max).sqrt()
    s_ratio_lo = ONE - KAP0_ISO / arb(1000)  # S(c - x/2) / S(c) >= 1 - 0.001*KAP0_ISO
    assert bool(s_ratio_lo > ZERO)
    K_eff = K_sup / s_ratio_lo
    assert bool(K_eff <= arb(79715422) / arb(100000000)), f"K_eff > 0.79715422: {K_eff}"

    band_margins = []
    min_smallx_margin = arb(100)
    for nm, dl_p, dh_p, al_p, mu_p, lam_p in BAND_SPECS:
        d_hi = rat(dh_p)
        al = rat(al_p)
        mu = rat(mu_p)
        Lam = rat(lam_p)
        assert bool(TWO * al - ONE > ZERO), f"2*alpha - 1 <= 0 on {nm}"
        s_hi = s_arb(d_hi)
        rml = (mu / Lam).sqrt()
        c0_m = rml * u_max
        delta_m = (ONE - t_min) / (TWO * Lam)
        assert bool(delta_m < HALF), f"delta_m >= 1/2 on {nm}"
        c1_m = HALF - al * delta_m - (s_hi / (FOUR * L)) * c0_m
        c2_m_0 = HALF - (ONE - al) * delta_m
        c2_m_hi = HALF - (ONE - al) * delta_m + (s_hi / (FOUR * L)) * c0_m
        assert bool(c1_m > ZERO) and bool(c2_m_0 > ZERO), f"c1/c2 <= 0 at u_max on {nm}"
        D_min = ONE + TWO * (c1_m * c2_m_hi).sqrt()
        s2L = s_hi / (TWO * L)
        bracket = (
            ONE / (Lam * (ONE + t_min))
            + (mu / Lam) * s2L * s2L
            + (TWO * al - ONE) / (Lam * (ONE + t_min)) * s2L * rml * u_max
        )
        kap_hi = arb(((FOUR * Lam / D_min) * bracket - ONE).upper())
        assert kap_hi.is_finite() and bool(kap_hi >= ZERO), f"kap_hi < 0 on {nm}: {kap_hi}"
        # Verify u_choice <= u_max for all x <= 0.002 * S(c)
        u_choice_max = TWO * (Lam * mu).sqrt() * X_SMALL_RATIO / (ONE + kap_hi)
        assert bool(u_choice_max <= u_max), f"u_choice_max > u_max on {nm}: {u_choice_max}"
        margin = mu / (ONE + kap_hi) - K_eff
        assert bool(margin > ZERO), f"Check 1 small-x failed on {nm}: {margin}"
        m_lo = arb(margin.lower())
        min_smallx_margin = arb_min(min_smallx_margin, m_lo)
        band_margins.append((nm, kap_hi, m_lo))

    return dict(
        wall_ns=time.perf_counter_ns() - t0,
        rho=RHO_ISO,
        kap0=KAP0_ISO,
        K_sup=K_sup,
        K_eff=K_eff,
        min_smallx_margin=min_smallx_margin,
        band_margins=band_margins,
        n_intervals=n_col,
    )


# ===========================================================================
# CHECK 2: Pointwise Two-Point Inequality (Theorem 5.1) on all 19 bands
# ===========================================================================
def cert_check2_band_worker(spec):
    ctx.prec = PREC
    name, dl_p, dh_p, al_p, mu_p, lam_p = spec
    t_start = time.perf_counter_ns()
    d_lo, d_hi = rat(dl_p), rat(dh_p)
    al, mu, Lam = rat(al_p), rat(mu_p), rat(lam_p)
    is_zero = bool(d_lo == ZERO)

    delta_0 = ONE / arb(256)
    T1 = ONE / arb(16)
    delta_1 = T1 * T1          # 1/256
    P_QUAD = arb(63) / arb(64) # 63/64 -> T_QUAD = 1/8
    T_QUAD = ONE / EIGHT
    P_MID = HALF

    c_d0 = precompute_corner_consts(T1, n_sub=8)
    c_d1 = c_d0
    c_t0_small = precompute_corner_consts(ONE / arb(64), n_sub=4)
    c_half = precompute_corner_consts(ONE / SQRT2 + ONE / arb(1000), n_sub=16)

    # Local sign assertions on precomputed corner dictionaries
    assert bool(c_d0["w0_lo"] > ZERO) and bool(c_d0["psi_hi"] >= ZERO) and bool(c_d0["phi1_hi"] > ZERO)
    assert bool(ONE - c_t0_small["cg_hi"] / arb(64) > ZERO)

    # --- Region 1: Corner (0, 0): 0 <= p0 <= p1 <= 1/256 ---
    t0_max = T1
    lb_00 = arb(((TWO * c_d0["w0_lo"] * al * L * L * (FOUR * L - t0_max * c_d0["psi_hi"]) / (c_d0["phi1_hi"] ** 2)) / t0_max).lower())
    assert bool(lb_00 > mu), f"{name} (0,0) failed: {lb_00}"
    n_00 = 1

    # --- Region 2: Polar Quadrant 63/64 <= p0 <= p1 <= 1 (t0 in [0, 1/8], r in [0, 1]) ---
    c11_amgm = ONE + TWO * (al * (ONE - al)).sqrt()
    n_reg2 = 0
    min_reg2 = arb(100)
    d_slices_2 = [(d_lo, d_hi)] if is_zero else [
        (d_lo + (d_hi - d_lo) * arb(k) / FOUR, d_lo + (d_hi - d_lo) * arb(k + 1) / FOUR) for k in range(4)
    ]
    t0_shells = [(ZERO, ONE / arb(64)), (ONE / arb(64), ONE / arb(32)), (ONE / arb(32), ONE / arb(16)), (ONE / arb(16), T_QUAD)]
    for dl_s, dh_s in d_slices_2:
        Klo_s = K_ode_arb(dl_s)
        stk = [(ZERO, ONE, ta, tb) for ta, tb in t0_shells]
        while stk:
            r0, r1, t0a, t0b = stk.pop()
            n_reg2 += 1
            r = r0.union(r1)
            t0 = t0a.union(t0b)
            kd = Kd_r_arb(r, dh_s)
            ok = False
            lb = arb(-1)

            if bool(t0b <= ONE / arb(64)):
                lam_b = ZERO if bool(dl_s == ZERO) else (
                    Lam * dl_s * (ONE - dl_s) * (ONE - r * r) ** 2 * kd
                    - Lam * c_t0_small["w0_hi"] * dh_s * t0 * t0 * (ONE + r) * (ONE - r) ** 2 / FOUR
                )
                if bool(arb(lam_b.lower()) < ZERO):
                    lam_b = ZERO
                sh_fac = ONE - (c_t0_small["cq_lo"] / TWO) * t0 * (ONE + r)
                D_fac_1 = FOUR * (ONE + r) ** 2 * kd - c_t0_small["w0_hi"] * t0 * t0 * (ONE + r) / (ONE - dh_s)
                S_fac_1 = (al * r + (ONE - al)) * (ONE - c_t0_small["cg_hi"] * t0) + lam_b
                lb = Klo_s * L * L * D_fac_1 * S_fac_1 / (sh_fac * sh_fac)
                if bool(r0 > ZERO):
                    q_hi = dh_s * (ONE - dh_s) * (ONE - r0 * r0) ** 2 / (r0 * r0)
                    sq1q = (ONE + q_hi).sqrt()
                    f1 = (ONE + sq1q) / TWO
                    f2 = (ONE + (ONE + (sq1q - ONE) / TWO).sqrt()) / TWO
                    prod_lo = ONE / (f1 * f2)
                    rem_D = c_t0_small["w0_hi"] * t0 * t0 * (ONE + r) * (al * r + ONE - al) / (ONE - dh_s)
                    num_2 = (prod_lo * c11_amgm * (ONE - c_t0_small["cg_hi"] * t0) - rem_D) + D_fac_1 * lam_b
                    lb2 = Klo_s * L * L * num_2 / (sh_fac * sh_fac)
                    if bool(arb(lb2.lower()) > arb(lb.lower())):
                        lb = lb2
                if bool(lb > mu):
                    ok = True

            if (not ok) and bool(t0a > ZERO):
                p0_iv = (ONE - t0b * t0b).union(ONE - t0a * t0a)
                p1_iv = (ONE - (r1 * t0b) ** 2).union(ONE - (r0 * t0a) ** 2)
                kd_pq = Kd_ab_arb(p0_iv, p1_iv, dh_s)
                t_w_lo = r0 * t0a
                t_w_iv = t_w_lo.union(t0b)
                pj_w = psi_jet(t_w_iv)
                w0_w = (THREE * pj_w[0] + FIVE * t_w_iv * pj_w[1] + t_w_iv * t_w_iv * pj_w[2]) / FOUR
                w0_w_hi = arb(w0_w.upper())
                rem_use = w0_w_hi * t0b * t0b / ((ONE - dh_s) * (ONE + r0))
                if bool(r0 > ZERO):
                    rem_2 = (t0b ** 3) * w0_w_hi / (TWO * r0 * t0a)
                    rem_use = arb_min_hi(rem_use, rem_2)
                D_pol = FOUR * arb(kd.lower()) + FOUR * (t0a ** 3) * arb(kd_pq.lower()) - rem_use
                if bool(D_pol > ZERO):
                    # gtilde is certified strictly decreasing on [0, 1/8] in Check 0
                    g_rt_lo = arb(gtilde_val(r1 * t0b).lower())
                    g_t_lo = arb(gtilde_val(t0b).lower())
                    S_pol = al * r0 * g_rt_lo + (ONE - al) * g_t_lo
                    lam_pol = ZERO if bool(dl_s == ZERO) else (Lam * dl_s * (ONE - dl_s) * (ONE - r1 * r1) ** 2 * D_pol)
                    sh_pol_hi = (
                        ONE / (L * (ONE + r0))
                        - t0a / (L * ((ONE - t0a * t0a).sqrt() + (ONE - (r0 * t0a) ** 2).sqrt()))
                        + t0b * (ONE - arb(G_deriv_pt(t0b * t0b).lower()) / (FOUR * L))
                    )
                    lb_b = (Klo_s / FOUR) * D_pol * (S_pol + lam_pol) / (sh_pol_hi * sh_pol_hi)
                    if bool(arb(lb_b.lower()) > arb(lb.lower())):
                        lb = lb_b
                    if bool(lb > mu):
                        ok = True

            if ok:
                min_reg2 = arb_min(min_reg2, arb(lb.lower()))
            else:
                assert n_reg2 < 40000, f"{name} Reg2 budget exceeded at r=[{r0},{r1}], t0=[{t0a},{t0b}]"
                if bool((r1 - r0) >= (t0b - t0a) * TWO):
                    rm = (r0 + r1) / TWO
                    stk.append((r0, rm, t0a, t0b))
                    stk.append((rm, r1, t0a, t0b))
                else:
                    tm = (t0a + t0b) / TWO
                    stk.append((r0, r1, t0a, tm))
                    stk.append((r0, r1, tm, t0b))

    # --- Region 3a/3b: Top-Left Strip p0 in [0, 1/2], p1 in [1 - delta_1, 1] ---
    n_3a = 0
    min_3a = arb(100)
    n_3b = 0
    min_3b = arb(100)

    if dl_p[0] * 1000 >= 5 * dl_p[1]:
        # Smooth 3D (s0, sv, d) centered-form certification for bounded-away-from-0 bands
        # (d_lo >= 0.005): p0 = s0^2 in [0, 9/16] superset [0, 1/2], p1 = 1 - sv^2 in [255/256, 1].
        S0_MAX = THREE / FOUR
        SV_MAX = ONE / arb(16)
        assert bool(S0_MAX * S0_MAX >= P_MID) and bool(SV_MAX * SV_MAX == delta_1)
        assert dh_p[0] * 100 <= 5 * dh_p[1]
        stk = [(ZERO, S0_MAX, ZERO, SV_MAX, d_lo, d_hi)]
        while stk:
            s0a, s0b, sva, svb, da, db = stk.pop()
            n_3a += 1
            s0_lo = arb(s0a.lower())
            s0_hi = arb(s0b.upper())
            sv_lo = arb(sva.lower())
            sv_hi = arb(svb.upper())
            d_a_lo = arb(da.lower())
            d_b_hi = arb(db.upper())
            s0m = arb(((s0_lo + s0_hi) / TWO).mid())
            svm = arb(((sv_lo + sv_hi) / TWO).mid())
            dm = arb(((d_a_lo + d_b_hi) / TWO).mid())
            hs0 = arb_max(arb((s0_hi - s0m).upper()), arb((s0m - s0_lo).upper()))
            hsv = arb_max(arb((sv_hi - svm).upper()), arb((svm - sv_lo).upper()))
            hd = arb_max(arb((d_b_hi - dm).upper()), arb((dm - d_a_lo).upper()))

            p0m = s0m * s0m
            p1m = ONE - svm * svm
            zm = p1m - p0m
            g0m = G_arb(p0m)
            g1m = G_arb(p1m)
            Dm = (G_arb(p0m + dm * zm) + G_arb(p1m - dm * zm) - g0m - g1m) / TWO
            Spm = al * g1m + (ONE - al) * g0m
            shm = (p1m - g1m / (FOUR * L)) - (p0m - g0m / (FOUR * L))
            sm = s_arb(dm)
            Pm = Dm * (Spm + Lam * Dm) - mu * sm * sm * shm * shm

            p0a = arb((s0_lo * s0_lo).lower())
            p0b = arb((s0_hi * s0_hi).upper())
            va = arb((sv_lo * sv_lo).lower())
            vb = arb((sv_hi * sv_hi).upper())
            p1a = arb((ONE - vb).lower())
            p1b = arb((ONE - va).upper())
            z_lo_pt = p1a - p0b
            z_hi_pt = p1b - p0a
            D_lo = arb(((G_arb(p0b + d_a_lo * z_lo_pt) + G_arb(p1a - d_a_lo * z_lo_pt) - G_arb(p0b) - G_arb(p1a)) / TWO).lower())
            D_hi = arb(((G_arb(p0a + d_b_hi * z_hi_pt) + G_arb(p1b - d_b_hi * z_hi_pt) - G_arb(p0a) - G_arb(p1b)) / TWO).upper())

            ok_3a = False
            lb_gap = arb(-1)
            c_s0 = ZERO
            c_sv = ZERO
            c_d = ZERO
            have_grad = False
            if bool(Pm > ZERO) and bool(D_lo > ZERO):
                s0_iv = s0_lo.union(s0_hi)
                sv_iv = sv_lo.union(sv_hi)
                d_iv = d_a_lo.union(d_b_hi)
                D_iv = D_lo.union(D_hi)
                pd_lo = arb(((ONE - d_a_lo) * p0a + d_a_lo * p1a).lower())
                pd_hi = arb(((ONE - d_b_hi) * p0b + d_b_hi * p1b).upper())
                p1d_lo = arb((d_b_hi * p0a + (ONE - d_b_hi) * p1a).lower())
                p1d_hi = arb((d_a_lo * p0b + (ONE - d_a_lo) * p1b).upper())
                assert bool(pd_lo > ZERO) and bool(p1d_hi < ONE), f"{name} 3a smooth interior violated"
                gp_pd = G_deriv_safe(pd_lo, pd_hi)
                gp_p1d = G_deriv_safe(p1d_lo, p1d_hi)
                gp0 = G_deriv_safe(p0a, p0b)
                gpv = G_deriv_safe(va, vb)
                dg0_ds0 = TWO * s0_iv * gp0
                dg1_dsv = FOUR * (ONE - sv_iv / (ONE - sv_iv * sv_iv).sqrt()) - TWO * sv_iv * gpv
                dD_ds0 = s0_iv * ((ONE - d_iv) * gp_pd + d_iv * gp_p1d - gp0)
                dD_dsv = -sv_iv * (d_iv * gp_pd + (ONE - d_iv) * gp_p1d) - dg1_dsv / TWO
                z_iv = z_lo_pt.union(z_hi_pt)
                dD_dd = z_iv * (gp_pd - gp_p1d) / TWO
                dSp_ds0 = (ONE - al) * dg0_ds0
                dSp_dsv = al * dg1_dsv
                dsh_ds0 = -TWO * s0_iv * (ONE - gp0 / (FOUR * L))
                dsh_dsv = -TWO * sv_iv - dg1_dsv / (FOUR * L)
                g0_iv = G_val_encl(p0a, p0b)
                g1_iv = G_val_encl(p1a, p1b)
                Sp_iv = al * g1_iv + (ONE - al) * g0_iv
                sh_iv = sh_encl_nonneg(p0a, p0b, p1a, p1b)
                s_iv = arb(s_arb(d_a_lo).lower()).union(arb(s_arb(d_b_hi).upper()))
                sp_iv = ONE / d_iv.sqrt() - ONE / (ONE - d_iv).sqrt()
                DT_fac = Sp_iv + TWO * Lam * D_iv
                dP_ds0 = DT_fac * dD_ds0 + D_iv * dSp_ds0 - TWO * mu * s_iv * s_iv * sh_iv * dsh_ds0
                dP_dsv = DT_fac * dD_dsv + D_iv * dSp_dsv - TWO * mu * s_iv * s_iv * sh_iv * dsh_dsv
                dP_dd = DT_fac * dD_dd - TWO * mu * s_iv * sp_iv * sh_iv * sh_iv
                c_s0 = arb(abs(dP_ds0).upper()) * hs0
                c_sv = arb(abs(dP_dsv).upper()) * hsv
                c_d = arb(abs(dP_dd).upper()) * hd
                assert c_s0.is_finite() and c_sv.is_finite() and c_d.is_finite(), (
                    f"{name} 3a smooth non-finite grad radius at s0=[{s0a},{s0b}], sv=[{sva},{svb}], d=[{da},{db}]"
                )
                have_grad = True
                P_lo = arb(Pm.lower()) - (c_s0 + c_sv + c_d)
                if bool(P_lo > ZERO):
                    ok_3a = True
                    sh_hi = arb(sh_iv.upper())
                    s_hi = arb(s_iv.upper())
                    lb_gap = arb((mu + P_lo / (s_hi * s_hi * sh_hi * sh_hi)).lower())

            if ok_3a:
                min_3a = arb_min(min_3a, lb_gap)
            else:
                assert n_3a < 40000, f"{name} 3a smooth budget exceeded at s0=[{s0a},{s0b}], sv=[{sva},{svb}], d=[{da},{db}]"
                if have_grad:
                    split_s0 = bool(c_s0 >= c_sv) and bool(c_s0 >= c_d)
                    split_sv = (not split_s0) and bool(c_sv >= c_d)
                else:
                    w0 = s0_hi - s0_lo
                    wv = (sv_hi - sv_lo) * arb(12)
                    wd = (d_b_hi - d_a_lo) * arb(100)
                    split_s0 = bool(w0 >= wv) and bool(w0 >= wd)
                    split_sv = (not split_s0) and bool(wv >= wd)
                if split_s0:
                    stk.append((s0a, s0m, sva, svb, da, db))
                    stk.append((s0m, s0b, sva, svb, da, db))
                elif split_sv:
                    stk.append((s0a, s0b, sva, svm, da, db))
                    stk.append((s0a, s0b, svm, svb, da, db))
                else:
                    stk.append((s0a, s0b, sva, svb, da, dm))
                    stk.append((s0a, s0b, sva, svb, dm, db))
    else:
        T_LIMIT = arb(1024)
        if is_zero or bool(delta_1 > T_LIMIT * d_lo):
            T_cut_3a = T_LIMIT
            need_3b = True
        else:
            T_cut_3a = delta_1 / d_lo
            need_3b = False

        t_edges = [ZERO]
        cur = ONE / FOUR
        while bool(cur < T_cut_3a):
            t_edges.append(cur)
            cur = cur * TWO
        t_edges.append(T_cut_3a)

        p0_edges = [ZERO]
        cur_p = ONE / arb(8192)
        while bool(cur_p < P_MID):
            p0_edges.append(cur_p)
            cur_p = cur_p * TWO
        p0_edges.append(P_MID)

        d_slices_3a = [(d_lo, d_hi)] if is_zero else [
            (d_lo, (d_lo + d_hi) / TWO), ((d_lo + d_hi) / TWO, d_hi)
        ]
        for dl_s, dh_s in d_slices_3a:
            ds2_lo = d_over_s2_arb(dl_s)
            stk = []
            for idx in range(len(t_edges) - 1):
                t_a, t_b = t_edges[idx], t_edges[idx + 1]
                if bool(t_a * dl_s > delta_1):
                    continue
                for jp in range(len(p0_edges) - 1):
                    stk.append((p0_edges[jp], p0_edges[jp + 1], t_a, t_b))
            while stk:
                p0a, p0b, ta, tb = stk.pop()
                n_3a += 1
                dh_eff = dh_s
                if bool(ta > ZERO):
                    d_cap = (delta_1 / ta).upper()
                    if bool(d_cap < dh_eff):
                        dh_eff = d_cap
                if bool(dh_eff < dl_s):
                    continue
                v_lo = ta * dl_s
                v_hi = tb * dh_eff
                if bool(v_hi > delta_1):
                    v_hi = delta_1
                if bool(v_lo > delta_1):
                    continue
                p1_lo = ONE - v_hi
                p1_hi = ONE - v_lo
                z_lo = p1_lo - p0b
                z_hi = p1_hi - p0a
                sd_lo = dl_s.sqrt()
                sd_hi = dh_eff.sqrt()
                z0_lo = ONE - p0b
                A_D = TWO * z0_lo / ((tb + z0_lo).sqrt() + tb.sqrt())
                gp_lo = G_deriv_pt(p0b + dh_eff * z_hi)
                c_sqrt_hi = (FOUR / (p1_lo.sqrt() + (p1_lo - dh_eff * z_hi).sqrt())).upper()
                B_D = (z_hi / TWO) * (FOUR * L + c_sqrt_hi - arb(gp_lo.lower())) + tb * sd_hi / (ta + z_lo).sqrt()
                assert B_D.is_finite() and bool(B_D >= ZERO), f"{name} 3a non-positive B_D: {B_D}"
                g0_lo = arb(G_val_encl(p0a, p0b).lower())
                g0_over_sd = g0_lo / sd_hi if bool(g0_lo > ZERO) else ZERO
                A_S = FOUR * al * ta.sqrt() + (ONE - al) * g0_over_sd
                B_S = FOUR * al * c_d1["cg_hi"] * ta
                A_sh = ONE - (p0a - G_arb(p0a) / (FOUR * L))
                B_sh = (ta.sqrt() / L) * (ONE - c_d1["cg_hi"] * v_hi.sqrt())
                if bool(arb(B_sh.lower()) < ZERO):
                    B_sh = ZERO
                ok_3a = False
                lb_gap = arb(-1)
                if bool(A_D - B_D * sd_hi > ZERO) and bool(A_S - B_S * sd_hi >= ZERO) and bool(A_sh - B_sh * sd_hi > ZERO):
                    A_T = A_S + Lam * A_D
                    B_T = B_S + Lam * B_D
                    q0 = ds2_lo * A_D * A_T - mu * A_sh * A_sh
                    q1 = -ds2_lo * (A_D * B_T + B_D * A_T) + TWO * mu * A_sh * B_sh
                    q2 = ds2_lo * B_D * B_T - mu * B_sh * B_sh
                    p_min = quad_min_on_interval(q0, q1, q2, sd_lo, sd_hi)
                    if bool(p_min > ZERO):
                        ok_3a = True
                        lb_gap = mu + p_min / (A_sh * A_sh)
                if ok_3a:
                    min_3a = arb_min(min_3a, lb_gap)
                else:
                    assert n_3a < 20000, f"{name} 3a budget exceeded at p0=[{p0a},{p0b}], t=[{ta},{tb}]"
                    if bool((p0b - p0a) >= (tb - ta) / (ONE + ta)):
                        pm = (p0a + p0b) / TWO
                        stk.append((p0a, pm, ta, tb))
                        stk.append((pm, p0b, ta, tb))
                    else:
                        tm = (ta + tb) / TWO
                        stk.append((p0a, p0b, ta, tm))
                        stk.append((p0a, p0b, tm, tb))

        if need_3b:
            srat_hi = ONE / T_cut_3a
            ds2_lo = d_over_s2_arb(d_lo)
            stk = [(p0_edges[jp], p0_edges[jp + 1], ZERO, delta_1) for jp in range(len(p0_edges) - 1)]
            while stk:
                p0a, p0b, va, vb = stk.pop()
                n_3b += 1
                p1_lo = ONE - vb
                p1_hi = ONE - va
                z_hi = p1_hi - p0a
                sv_lo = va.sqrt()
                sv_hi = vb.sqrt()
                z0_lo = ONE - p0b
                A_D = TWO * z0_lo / ((ONE + srat_hi * z0_lo).sqrt() + ONE)
                gp_lo = G_deriv_pt(p0b + d_hi * z_hi)
                c_sqrt_hi = (FOUR / (p1_lo.sqrt() + (p1_lo - d_hi * z_hi).sqrt())).upper()
                B_D = (z_hi / TWO) * (FOUR * L + c_sqrt_hi - arb(gp_lo.lower())) + sv_hi
                assert B_D.is_finite() and bool(B_D >= ZERO), f"{name} 3b non-positive B_D: {B_D}"
                g0_lo = arb(G_val_encl(p0a, p0b).lower())
                g0_over_sv = g0_lo / sv_hi if (bool(g0_lo > ZERO) and bool(sv_hi > ZERO)) else ZERO
                A_S = FOUR * al + (ONE - al) * g0_over_sv
                B_S = FOUR * al * c_d1["cg_hi"]
                A_sh = ONE - (p0a - G_arb(p0a) / (FOUR * L))
                B_sh = (ONE / L) * (ONE - c_d1["cg_hi"] * sv_hi)
                if bool(arb(B_sh.lower()) < ZERO):
                    B_sh = ZERO
                ok_3b = False
                lb_gap = arb(-1)
                if bool(A_D - B_D * sv_hi > ZERO) and bool(A_S - B_S * sv_hi >= ZERO) and bool(A_sh - B_sh * sv_hi > ZERO):
                    q0 = ds2_lo * A_D * A_S - mu * A_sh * A_sh
                    q1 = -ds2_lo * (A_D * B_S + B_D * A_S) + TWO * mu * A_sh * B_sh
                    q2 = ds2_lo * B_D * B_S - mu * B_sh * B_sh
                    p_min = quad_min_on_interval(q0, q1, q2, sv_lo, sv_hi)
                    if bool(p_min > ZERO):
                        ok_3b = True
                        lb_gap = mu + p_min / (A_sh * A_sh)
                if ok_3b:
                    min_3b = arb_min(min_3b, lb_gap)
                else:
                    assert n_3b < 20000, f"{name} 3b budget exceeded at p0=[{p0a},{p0b}], v=[{va},{vb}]"
                    if bool((p0b - p0a) >= (vb - va) * arb(16)):
                        pm = (p0a + p0b) / TWO
                        stk.append((p0a, pm, va, vb))
                        stk.append((pm, p0b, va, vb))
                    else:
                        vm = (va + vb) / TWO
                        stk.append((p0a, p0b, va, vm))
                        stk.append((p0a, p0b, vm, vb))

    # --- Region 3c: Top-Right Strip p0 in [1/2, 63/64], p1 in [1 - delta_1, 1] ---
    n_3c = 0
    min_3c = arb(100)
    stk = [(P_MID, P_QUAD, ONE - delta_1, ONE, d_lo, d_hi)]
    while stk:
        p0a, p0b, p1a, p1b, dl_b, dh_b = stk.pop()
        n_3c += 1
        ok_3c = False
        lb_c = arb(-1)

        # Fast exact zero-Taylor-loss corner evaluation for dl_b > 0 (sound by G'' < 0 monotonicity).
        if not bool(dl_b == ZERO):
            z_pt = p1a - p0b
            D_hi_pt = (G_arb(p0b + dh_b * z_pt) + G_arb(p1a - dh_b * z_pt) - G_arb(p0b) - G_arb(p1a)) / TWO
            D_over_d = arb(D_hi_pt.lower()) / dh_b
            if bool(D_over_d > ZERO):
                g0_lo = arb(G_val_encl(p0a, p0b).lower())
                g1_lo = arb(G_val_encl(p1a, p1b).lower())
                Sp_lo = al * g1_lo + (ONE - al) * g0_lo
                D_lo_c = dl_b * D_over_d
                sh_hi = arb(sh_encl_nonneg(p0a, p0b, p1a, p1b).upper())
                lb_dir = d_over_s2_arb(dl_b) * D_over_d * (Sp_lo + Lam * D_lo_c) / (sh_hi * sh_hi)
                if bool(lb_dir > mu):
                    ok_3c = True
                    lb_c = arb(lb_dir.lower())

        if not ok_3c:
            u_lo, u_hi = ONE - p0b, ONE - p0a
            v_lo, v_hi = ONE - p1b, ONE - p1a
            kd_uv = Kd_ab_arb(v_lo.union(v_hi), u_lo.union(u_hi), dh_b)
            kd_pq = Kd_ab_arb(p0a.union(p0b), p1a.union(p1b), dh_b)
            D_over_dz2 = FOUR * arb(kd_uv.lower()) + FOUR * arb(kd_pq.lower()) - c_half["w0_hi"] / ((ONE - dh_b) * (sqrt_nonneg(u_lo) + sqrt_nonneg(v_lo)))
            if bool(D_over_dz2 > ZERO):
                g0_lo = arb(G_val_encl(p0a, p0b).lower())
                g1_lo = arb(G_val_encl(p1a, p1b).lower())
                Sp_lo = al * g1_lo + (ONE - al) * g0_lo
                D_lo_c = ZERO if bool(dl_b == ZERO) else (dl_b * (ONE - dl_b) * (p1a - p0b) ** 2 * D_over_dz2)
                sh_z_1 = arb(sh_encl_nonneg(p0a, p0b, p1a, p1b).upper()) / (p1a - p0b)
                sh_z_2 = ONE / (L * (sqrt_nonneg(u_lo) + sqrt_nonneg(v_lo))) - ONE / (L * (sqrt_nonneg(p0b) + sqrt_nonneg(p1b))) + (ONE - arb(G_deriv_pt(u_hi).lower()) / (FOUR * L))
                sh_z = arb_min_hi(sh_z_1, sh_z_2)
                lb_k = (K_ode_arb(dl_b) / FOUR) * D_over_dz2 * (Sp_lo + Lam * D_lo_c) / (sh_z * sh_z)
                if bool(lb_k > mu):
                    ok_3c = True
                    lb_c = arb(lb_k.lower())

        if ok_3c:
            min_3c = arb_min(min_3c, lb_c)
        else:
            assert n_3c < 20000, f"{name} 3c budget exceeded at [{p0a},{p0b}]x[{p1a},{p1b}] d=[{dl_b},{dh_b}]"
            w_p0_c = p0b - p0a
            w_p1_c = (p1b - p1a) * EIGHT
            w_d_c = ZERO if dl_p[0] * 1000 < 5 * dl_p[1] else (dh_b.sqrt() - dl_b.sqrt()) / FOUR
            if (dl_p[0] * 1000 >= 5 * dl_p[1]) and bool(w_d_c >= w_p0_c) and bool(w_d_c >= w_p1_c):
                dm = arb(((dl_b + dh_b) / TWO).mid())
                stk.append((p0a, p0b, p1a, p1b, dl_b, dm))
                stk.append((p0a, p0b, p1a, p1b, dm, dh_b))
            elif bool(w_p0_c >= w_p1_c):
                pm = (p0a + p0b) / TWO
                stk.append((p0a, pm, p1a, p1b, dl_b, dh_b))
                stk.append((pm, p0b, p1a, p1b, dl_b, dh_b))
            else:
                pm = (p1a + p1b) / TWO
                stk.append((p0a, p0b, p1a, pm, dl_b, dh_b))
                stk.append((p0a, p0b, pm, p1b, dl_b, dh_b))

    # --- Region 4a: (m, z) Zero-Division-by-z Diagonal Strip (with targeted adaptive d-splitting) ---
    Z_SM = ONE / arb(512)
    Z_HI = ONE / arb(128)
    Z_MD = ONE / arb(16)
    M_A = ONE / EIGHT
    M_B = arb(7) / EIGHT
    M_C = arb(31) / arb(32)
    n_diag = 0
    min_diag = arb(100)
    stk = [
        (delta_0 - Z_SM / TWO, ONE / arb(32), ZERO, Z_SM, d_lo, d_hi),
        (ONE / arb(32), M_A, ZERO, Z_HI, d_lo, d_hi),
        (M_A, M_B, ZERO, Z_MD, d_lo, d_hi),
        (M_B, M_C, ZERO, Z_HI, d_lo, d_hi),
        (M_C, P_QUAD + Z_SM / TWO, ZERO, Z_SM, d_lo, d_hi),
    ]
    while stk:
        ma, mb, za, zb, dl_b, dh_b = stk.pop()
        n_diag += 1
        mm = (ma + mb) / TWO
        zm = (za + zb) / TWO
        hm = (mb - ma) / TWO
        hz = (zb - za) / TWO
        p0_lo, p0_hi = ma - zb / TWO, mb - za / TWO
        p1_lo, p1_hi = ma + za / TWO, mb + zb / TWO
        w_iv = p0_lo.union(p1_hi)
        ds2_lo_b = d_over_s2_arb(dl_b)
        Klo_b = K_ode_arb(dl_b)
        ok_d = False
        lb_d = arb(-1)
        cm_d = ZERO
        cz_d = ZERO
        have_grad_d = False

        p0m, p1m = mm - zm / TWO, mm + zm / TWO
        g0m, g1m = G_arb(p0m), G_arb(p1m)
        Fzm = (G_arb(p0m + dh_b * zm) + G_arb(p1m - dh_b * zm) - g0m - g1m) / (TWO * dh_b * zm * zm)
        Spm = al * g1m + (ONE - al) * g0m
        Shzm = ((p1m - g1m / (FOUR * L)) - (p0m - g0m / (FOUR * L))) / zm
        Qm = ds2_lo_b * Fzm * Spm - mu * Shzm * Shzm
        if bool(Qm > ZERO):
            tw = G_taylor(w_iv, order=4)
            gpp_iv = TWO * tw[2]
            g3_iv = SIX * tw[3]
            g4_abs = arb(abs(arb(24) * tw[4]).upper())
            g3_abs = arb(abs(g3_iv).upper())
            Fz_iv = ((ONE - dh_b) * (-gpp_iv) / TWO).union((-gpp_iv) / TWO)
            gp_w = G_deriv_safe(p0_lo, p1_hi)
            Shz_iv = ONE - gp_w / (FOUR * L)
            Sp_iv = al * G_val_encl(p1_lo, p1_hi) + (ONE - al) * G_val_encl(p0_lo, p0_hi)
            dFz_dm = (-(ONE - dh_b) * g3_iv / TWO).union(-g3_iv / TWO)
            dFz_dz_rad = (zb / arb(24)) * g4_abs
            dFz_dz = (-dFz_dz_rad).union(dFz_dz_rad)
            dShz_dm = -gpp_iv / (FOUR * L)
            dShz_dz_rad = (zb / (arb(48) * L)) * g3_abs
            dShz_dz = (-dShz_dz_rad).union(dShz_dz_rad)
            gp_0 = G_deriv_safe(p0_lo, p0_hi)
            gp_1 = G_deriv_safe(p1_lo, p1_hi)
            dSp_dm = al * gp_1 + (ONE - al) * gp_0
            dSp_dz = (al * gp_1 - (ONE - al) * gp_0) / TWO
            dQ_dm = ds2_lo_b * (dFz_dm * Sp_iv + Fz_iv * dSp_dm) - TWO * mu * Shz_iv * dShz_dm
            dQ_dz = ds2_lo_b * (dFz_dz * Sp_iv + Fz_iv * dSp_dz) - TWO * mu * Shz_iv * dShz_dz
            cm_d = arb(abs(dQ_dm).upper()) * hm
            cz_d = arb(abs(dQ_dz).upper()) * hz
            have_grad_d = cm_d.is_finite() and cz_d.is_finite()
            rad = cm_d + cz_d
            Q_lo = arb(Qm.lower()) - rad
            if bool(Q_lo > ZERO):
                ok_d = True
                sh_hi_d = arb(Shz_iv.upper())
                lb_d = mu + Q_lo / (sh_hi_d * sh_hi_d)

        if not ok_d:
            if bool(p1_hi <= ONE / arb(16)):
                tw_s = p0_lo.sqrt().union(p1_hi.sqrt())
                pjw = psi_jet(tw_s)
                w0_d = (THREE * pjw[0] + FIVE * tw_s * pjw[1] + tw_s * tw_s * pjw[2]) / FOUR
                m2_0 = arb(w0_d.lower()) / (TWO * p1_hi.sqrt())
            else:
                m2_0 = arb((-G_jet(w_iv)[2]).lower()) / TWO
            gp_w_lo = arb(G_deriv_pt(p1_hi).lower())
            sh_0 = ONE - gp_w_lo / (FOUR * L)
            g_w_lo = arb(G_val_encl(p0_lo, p1_hi).lower())
            if bool(m2_0 > ZERO) and bool(sh_0 > ZERO) and bool(g_w_lo > ZERO):
                lb_0 = (Klo_b / FOUR) * (m2_0 * g_w_lo) / (sh_0 * sh_0)
                if bool(lb_0 > mu):
                    ok_d = True
                    lb_d = arb(lb_0.lower())

        if ok_d:
            min_diag = arb_min(min_diag, lb_d)
        else:
            assert n_diag < 60000, f"{name} diag budget exceeded at m=[{ma},{mb}], z=[{za},{zb}], d=[{dl_b},{dh_b}]"
            need_d_diag = (not bool(dl_b == ZERO)) and (
                (not bool(Qm > ZERO)) or bool((dh_b - dl_b) * Shzm * Shzm * TWO > Qm)
            )
            if need_d_diag:
                dm = arb(((dl_b + dh_b) / TWO).mid())
                stk.append((ma, mb, za, zb, dl_b, dm))
                stk.append((ma, mb, za, zb, dm, dh_b))
            elif (have_grad_d and bool(cm_d >= cz_d)) or ((not have_grad_d) and bool((mb - ma) >= (zb - za))):
                stk.append((ma, mm, za, zb, dl_b, dh_b))
                stk.append((mm, mb, za, zb, dl_b, dh_b))
            else:
                stk.append((ma, mb, za, zm, dl_b, dh_b))
                stk.append((ma, mb, zm, zb, dl_b, dh_b))

    # --- Region 4b: Strictly Off-Diagonal Compact Body ---
    n_4 = 0
    min_4 = arb(100)
    stk = [
        (ZERO, delta_0, delta_0, ONE - delta_1, d_lo, d_hi),
        (delta_0, P_QUAD, P_QUAD, ONE - delta_1, d_lo, d_hi),
        (delta_0, P_QUAD, delta_0, P_QUAD, d_lo, d_hi),
    ]
    while stk:
        p0a, p0b, p1a, p1b, dl_b, dh_b = stk.pop()
        if bool(p0a >= p1b):
            continue
        z_max_box = p1b - p0a
        m_min_box = (p0a + p1a) / TWO
        m_max_box = (p0b + p1b) / TWO
        if bool(m_min_box >= M_A) and bool(m_max_box <= M_B) and bool(z_max_box <= Z_MD):
            continue
        if bool(m_min_box >= ONE / arb(32)) and bool(m_max_box <= M_C) and bool(z_max_box <= Z_HI):
            continue
        if bool(m_min_box >= delta_0 - Z_SM / TWO) and bool(m_max_box <= P_QUAD + Z_SM / TWO) and bool(z_max_box <= Z_SM):
            continue
        n_4 += 1
        ok = False
        lb_best = arb(-1)
        ds2_lo_b = d_over_s2_arb(dl_b)
        is_z_b = bool(dl_b == ZERO)
        have_Pm = False
        Pm_val = arb(-1)
        shm_val = ONE
        have_grad_4 = False
        c0_4 = ZERO
        c1_4 = ZERO

        if bool(p1a > p0b):
            z_pt = p1a - p0b
            D_hi_pt = (G_arb(p0b + dh_b * z_pt) + G_arb(p1a - dh_b * z_pt) - G_arb(p0b) - G_arb(p1a)) / TWO
            D_over_d = arb(D_hi_pt.lower()) / dh_b
            if bool(D_over_d > ZERO):
                g0_lo = arb(G_val_encl(p0a, p0b).lower())
                g1_lo = arb(G_val_encl(p1a, p1b).lower())
                Sp_lo = al * g1_lo + (ONE - al) * g0_lo
                D_lo = ZERO if is_z_b else (dl_b * D_over_d)
                sh_hi = arb(sh_encl_nonneg(p0a, p0b, p1a, p1b).upper())
                lb_off = ds2_lo_b * D_over_d * (Sp_lo + Lam * D_lo) / (sh_hi * sh_hi)
                if bool(lb_off > mu):
                    ok = True
                    lb_best = arb(lb_off.lower())

            if (not ok) and bool(p0a > ZERO):
                p0m = (p0a + p0b) / TWO
                p1m = (p1a + p1b) / TWO
                h0 = (p0b - p0a) / TWO
                h1 = (p1b - p1a) / TWO
                zm = p1m - p0m
                g0m, g1m = G_arb(p0m), G_arb(p1m)
                Fm = (G_arb(p0m + dh_b * zm) + G_arb(p1m - dh_b * zm) - g0m - g1m) / (TWO * dh_b)
                c_lam = ZERO if is_z_b else (Lam * dl_b)
                Spm = al * g1m + (ONE - al) * g0m
                Tm = Spm + c_lam * Fm
                shm = (p1m - g1m / (FOUR * L)) - (p0m - g0m / (FOUR * L))
                Pm = ds2_lo_b * Fm * Tm - mu * shm * shm
                have_Pm = True
                Pm_val = Pm
                shm_val = shm
                if bool(Pm > ZERO):
                    z_hi_b = p1b - p0a
                    z_iv = (p1a - p0b).union(z_hi_b)
                    F_hi = (G_arb(p0a + dh_b * z_hi_b) + G_arb(p1b - dh_b * z_hi_b) - G_arb(p0a) - G_arb(p1b)) / (TWO * dh_b)
                    F_iv = D_over_d.union(arb(F_hi.upper()))
                    g0_iv = G_val_encl(p0a, p0b)
                    g1_iv = G_val_encl(p1a, p1b)
                    Sp_iv = al * g1_iv + (ONE - al) * g0_iv
                    sh_iv = sh_encl_nonneg(p0a, p0b, p1a, p1b)
                    pd_lo = arb(((ONE - dh_b) * p0a + dh_b * p1a).lower())
                    pd_hi = arb(((ONE - dh_b) * p0b + dh_b * p1b).upper())
                    p1d_lo = arb((dh_b * p0a + (ONE - dh_b) * p1a).lower())
                    p1d_hi = arb((dh_b * p0b + (ONE - dh_b) * p1b).upper())
                    gp_pd = G_deriv_safe(pd_lo, pd_hi)
                    gp_p1d = G_deriv_safe(p1d_lo, p1d_hi)
                    gp_0 = G_deriv_safe(p0a, p0b)
                    gp_1 = G_deriv_safe(p1a, p1b)
                    dF0 = ((ONE - dh_b) * gp_pd + dh_b * gp_p1d - gp_0) / (TWO * dh_b)
                    dF1 = (dh_b * gp_pd + (ONE - dh_b) * gp_p1d - gp_1) / (TWO * dh_b)
                    gpp_0 = G_jet(p0a.union(pd_hi))[2]
                    gpp_1 = G_jet(p1d_lo.union(p1b))[2]
                    dF0_mvt = (z_iv * gpp_0 + gp_p1d - gp_pd) / TWO
                    dF1_mvt = (-z_iv * gpp_1 + gp_pd - gp_p1d) / TWO
                    if dF0_mvt.is_finite() and bool(arb(abs(dF0_mvt).upper()) < arb(abs(dF0).upper())):
                        dF0 = dF0_mvt
                    if dF1_mvt.is_finite() and bool(arb(abs(dF1_mvt).upper()) < arb(abs(dF1).upper())):
                        dF1 = dF1_mvt
                    FT_fac = Sp_iv + TWO * c_lam * F_iv
                    dP0 = ds2_lo_b * (dF0 * FT_fac + F_iv * (ONE - al) * gp_0) + TWO * mu * sh_iv * (ONE - gp_0 / (FOUR * L))
                    dP1 = ds2_lo_b * (dF1 * FT_fac + F_iv * al * gp_1) - TWO * mu * sh_iv * (ONE - gp_1 / (FOUR * L))
                    c0_4 = arb(abs(dP0).upper()) * h0
                    c1_4 = arb(abs(dP1).upper()) * h1
                    have_grad_4 = c0_4.is_finite() and c1_4.is_finite()
                    rad = c0_4 + c1_4
                    P_lo = arb(Pm.lower()) - rad
                    if bool(P_lo > ZERO):
                        ok = True
                        sh_hi_b = arb(sh_iv.upper())
                        lb_best = mu + P_lo / (sh_hi_b * sh_hi_b)

        if ok:
            min_4 = arb_min(min_4, lb_best)
        else:
            assert n_4 < 80000, f"{name} Reg4 budget exceeded at [{p0a},{p0b}]x[{p1a},{p1b}] d=[{dl_b},{dh_b}]"
            w_p0 = p0b - p0a
            w_p1 = p1b - p1a
            need_d_split = (not is_z_b) and (
                (have_Pm and ((not bool(Pm_val > ZERO)) or bool((dh_b - dl_b) * shm_val * shm_val * TWO > Pm_val)))
                or ((not have_Pm) and bool(p0a == ZERO) and bool(p1a > p0b) and bool(w_p0 <= ONE / arb(128)) and bool(w_p1 <= ONE / arb(128)) and bool((dh_b - dl_b) >= w_p0))
            )
            if need_d_split:
                dm = arb(((dl_b + dh_b) / TWO).mid())
                stk.append((p0a, p0b, p1a, p1b, dl_b, dm))
                stk.append((p0a, p0b, p1a, p1b, dm, dh_b))
            elif (have_grad_4 and bool(c0_4 >= c1_4)) or ((not have_grad_4) and bool(w_p0 >= w_p1)):
                pm = (p0a + p0b) / TWO
                stk.append((p0a, pm, p1a, p1b, dl_b, dh_b))
                stk.append((pm, p0b, p1a, p1b, dl_b, dh_b))
            else:
                pm = (p1a + p1b) / TWO
                stk.append((p0a, p0b, p1a, pm, dl_b, dh_b))
                stk.append((p0a, p0b, pm, p1b, dl_b, dh_b))

    min_all = lb_00
    for m in (min_reg2, min_3a, min_3b, min_3c, min_diag, min_4):
        min_all = arb_min(min_all, m)
    tot_boxes = n_00 + n_reg2 + n_3a + n_3b + n_3c + n_diag + n_4
    margin_s = (min_all - mu).str(6)
    return dict(
        name=name,
        wall_ns=time.perf_counter_ns() - t_start,
        tot_boxes=tot_boxes,
        counts=(n_00, n_reg2, n_3a, n_3b, n_3c, n_diag, n_4),
        min_ratio_str=min_all.str(12),
        min_margin_str=margin_s,
    )


# ===========================================================================
# CHECK 3: All 20 Monotone n <= 3 Boolean Base Cases over ALL d in [0, 0.05]
# ===========================================================================
def eval_G_vertex_over_s(bits, x, d_iv):
    """Exact cancellation-free enclosure of G((T_rho f)(x)) / s(d) on interval d_iv subset [0, 0.05]
    (including d_lo == 0!)."""
    # Exact polynomial p_x(d) = sum_{y=0..7} d^{hd}*(1-d)^{3-hd}*bits[y]:
    # Count how many y at Hamming distance k = 0,1,2,3 have bits[y] != bits[x]!
    diff_cnt = [0, 0, 0, 0]
    for y in range(8):
        if bits[y] != bits[x]:
            hd = bin(x ^ y).count("1")
            diff_cnt[hd] += 1
    # Note diff_cnt[0] == 0 ALWAYS!
    # So |p_x(d) - bits[x]| = d * [diff_cnt[1]*(1-d)^2 + diff_cnt[2]*d*(1-d) + diff_cnt[3]*d^2] =: d * q(d)
    om = ONE - d_iv
    q = arb(diff_cnt[1]) * om * om + arb(diff_cnt[2]) * d_iv * om + arb(diff_cnt[3]) * d_iv * d_iv
    # Denominator s(d) / (2*sqrt(d)) = 1 - sqrt(d)/(1 + sqrt(1-d))
    sd = sqrt_nonneg(d_iv)
    s_den = TWO * (ONE - sd / (ONE + (ONE - d_iv).sqrt()))
    if bits[x] == 1:
        # 1 - p_x(d) = d * q(d).
        if diff_cnt[1] > 0:
            # sqrt(1 - p_x) = sqrt(d)*sqrt(q), so sqrt(d) cancels identically!
            sq_q = q.sqrt()
            t_arg = sd * sq_q
            return sq_q * gtilde_val(t_arg) / s_den
        else:
            # Interior vertex (h_x = 0): 1 - p_x(d) = O(d^2), G >= 0!
            # Exact factorization: 1 - p_x(d) = d^2 * q2, sqrt(1-p_x) = d * sqrt(q2)
            q2 = arb(diff_cnt[2]) * om + arb(diff_cnt[3]) * d_iv
            sq_q2 = sqrt_nonneg(q2)
            return sd * sq_q2 * gtilde_val(d_iv * sq_q2) / s_den
    else:
        # p_x(d) = d * q(d), G(d*q) = d*q*(4*L - sqrt(d*q)*psi(sqrt(d*q)))
        # Divide by s(d) = sqrt(d) * s_den -> sqrt(d) * q * (4*L - ...) / s_den >= 0!
        t_arg = sqrt_nonneg(d_iv * q)
        return sd * q * (FOUR * L - t_arg * psi_val(t_arg)) / s_den


def run_check3():
    t0 = time.perf_counter_ns()
    edges = [(u, v) for u in range(8) for v in range(8) if u != v and (u & v) == u]
    mono3 = []
    for mask in range(256):
        bits = [(mask >> i) & 1 for i in range(8)]
        if all(bits[u] <= bits[v] for u, v in edges):
            mono3.append(bits)
    assert len(mono3) == 20, f"Expected 20 monotone n<=3 functions, got {len(mono3)}"

    dictators = [
        [(x >> b) & 1 for x in range(8)] for b in range(3)
    ]

    # Partition d in [0, 0.05] into 64 exact contiguous rational subintervals:
    # 16 fine intervals on [0, 0.005] (preserving sharp sqrt(d) resolution near 0) + 48 on [0.005, 0.05]!
    d_mid = arb(5) / arb(1000)
    d_max = arb(5) / arb(100)
    d_ivs = (
        [(d_mid * arb(k) / arb(16)).union(d_mid * arb(k + 1) / arb(16)) for k in range(16)]
        + [(d_mid + (d_max - d_mid) * arb(k) / arb(48)).union(d_mid + (d_max - d_mid) * arb(k + 1) / arb(48)) for k in range(48)]
    )
    n_d = len(d_ivs)

    n_const = 0
    n_dict = 0
    n_strict = 0
    min_strict_gap = arb(100)
    worst_fn = None

    for idx, bits in enumerate(mono3):
        k = sum(bits)
        if k in (0, 8):
            n_const += 1
            continue
        if bits in dictators:
            # Exact algebraic identity: for dictator, T_rho g takes values {d, 1-d} equally,
            # so y(g) = z(g) = (G(d) + G(1-d))/(2*s(d)) = b(d)/s(d) == 1 == S(1/2)!
            # Also verify numerically on all d_ivs!
            for d_iv in d_ivs:
                y_iv = sum((eval_G_vertex_over_s(bits, x, d_iv) for x in range(8)), ZERO) / EIGHT
                d_dict = y_iv - ONE
                assert d_dict.is_finite() and bool(d_dict.contains(ZERO)), (
                    f"Dictator identity check failed on {d_iv}: {y_iv}"
                )
            n_dict += 1
            continue

        # Non-constant, non-dictator monotone function: certify STRICT sqrt(y*z) > S(k/8) on ALL d in [0, 0.05]!
        bits_dual = [1 - bits[7 - x] for x in range(8)]
        Sc = S_val_pt(arb(k) / EIGHT)
        fn_min = arb(100)
        for d_iv in d_ivs:
            y_iv = sum((eval_G_vertex_over_s(bits, x, d_iv) for x in range(8)), ZERO) / EIGHT
            z_iv = sum((eval_G_vertex_over_s(bits_dual, x, d_iv) for x in range(8)), ZERO) / EIGHT
            gap = (y_iv * z_iv).sqrt() - Sc
            assert bool(gap > ZERO), f"Base case idx={idx} (k={k}) failed on {d_iv}: {gap}"
            fn_min = arb_min(fn_min, arb(gap.lower()))
        n_strict += 1
        if bool(fn_min < min_strict_gap):
            min_strict_gap = fn_min
            worst_fn = (idx, k)

    assert n_const == 2 and n_dict == 3 and n_strict == 15
    assert bool(min_strict_gap >= arb(2221670) / arb(100000000)), f"Check 3 gap < 0.02221670: {min_strict_gap}"

    # Also certify exact n=4 average-influence bound (1/4)*sum_{k=1}^4 Inf_k(h) <= b_4(2*E[h]-1)
    # across ALL 168 monotone n=4 Boolean functions (implies min_i Inf_i(g) <= b_4(2*E[g]-1) for all n >= 4 by Jensen)!
    n_mono4 = 0
    masks_lo = (0x5555, 0x3333, 0x0F0F, 0x00FF)
    for mask in range(65536):
        is_mono = True
        for b in range(4):
            m_lo = masks_lo[b]
            if (mask & m_lo) & (~((mask >> (1 << b)) & m_lo)):
                is_mono = False
                break
        if not is_mono:
            continue
        n_mono4 += 1
        tot_diff = 0
        for b in range(4):
            m_lo = masks_lo[b]
            tot_diff += ((mask & m_lo) ^ ((mask >> (1 << b)) & m_lo)).bit_count()
        k4 = mask.bit_count()
        b4_32 = min(12, 18 - abs(2 * k4 - 16), 4 * min(k4, 16 - k4))
        assert tot_diff <= b4_32, f"n=4 b_4 bound failed for mask={mask}: {tot_diff}/32 > {b4_32}/32"
    assert n_mono4 == 168, f"Expected 168 monotone n=4 functions, got {n_mono4}"

    return dict(
        wall_ns=time.perf_counter_ns() - t0,
        total_fns=len(mono3),
        n_const=n_const,
        n_dict=n_dict,
        n_strict=n_strict,
        n_mono4=n_mono4,
        min_strict_gap=min_strict_gap,
        worst_fn=worst_fn,
        n_evals=18 * n_d,
    )


# ===========================================================================
# CHECK 4: 2D Cauchy-Schwarz across all 19 bands (Zero .pkl, pure arb)
# ===========================================================================
def cs_coeffs(u1, u2, s_lo, s_hi, al, mu, Lam):
    """Exact certified (A_lo, B_lo, A_hi, B_hi, C0) from exact point u1, u2 in (0, 1).
    Returns None if c1(t_i, s_hi) <= 0 or c2(t_i, s_lo) <= 0."""
    if not (bool(u1 > ZERO) and bool(u1 < ONE) and bool(u2 > ZERO) and bool(u2 < ONE)):
        return None
    t1 = (ONE - u1 * u1).sqrt()
    t2 = (ONE - u2 * u2).sqrt()
    rml = (mu / Lam).sqrt()
    c01 = rml * u1
    c02 = rml * u2
    sh_lo = s_lo / (FOUR * L)
    sh_hi = s_hi / (FOUR * L)
    c1_hi_1 = HALF - al * (ONE - t1) / (TWO * Lam) - sh_hi * c01
    c1_hi_2 = HALF - al * (ONE - t2) / (TWO * Lam) - sh_hi * c02
    c2_lo_1 = HALF - (ONE - al) * (ONE - t1) / (TWO * Lam) + sh_lo * c01
    c2_lo_2 = HALF - (ONE - al) * (ONE - t2) / (TWO * Lam) + sh_lo * c02
    if not (bool(c1_hi_1 > ZERO) and bool(c1_hi_2 > ZERO) and bool(c2_lo_1 > ZERO) and bool(c2_lo_2 > ZERO)):
        return None
    c1_lo_1 = HALF - al * (ONE - t1) / (TWO * Lam) - sh_lo * c01
    c1_lo_2 = HALF - al * (ONE - t2) / (TWO * Lam) - sh_lo * c02
    c2_hi_1 = HALF - (ONE - al) * (ONE - t1) / (TWO * Lam) + sh_hi * c01
    c2_hi_2 = HALF - (ONE - al) * (ONE - t2) / (TWO * Lam) + sh_hi * c02
    A_lo = (c1_lo_1 * c2_lo_2).sqrt()
    B_lo = (c2_lo_1 * c1_lo_2).sqrt()
    A_hi = (c1_hi_1 * c2_hi_2).sqrt()
    B_hi = (c2_hi_1 * c1_hi_2).sqrt()
    C0 = (c01 * c02).sqrt()
    return (A_lo, B_lo, A_hi, B_hi, C0)


def opt_u12_arb(c_m, x_m, s_lo, s_hi, al, mu, Lam, u_hint=None):
    """Fast pure-arb coordinate search for near-optimal (u1, u2) at midpoint (c_m, x_m)."""
    sc = S_val_pt(c_m)
    up = S_val_pt(c_m + x_m / TWO)
    um = S_val_pt(c_m - x_m / TWO)

    def eval_u(u1, u2):
        cc = cs_coeffs(u1, u2, s_lo, s_hi, al, mu, Lam)
        if cc is None:
            return None
        A_lo, B_lo, A_hi, B_hi, C0 = cc
        v_lo = arb((A_lo * up + B_lo * um + C0 * x_m - sc).mid())
        v_hi = arb((A_hi * up + B_hi * um + C0 * x_m - sc).mid())
        return arb_min(v_lo, v_hi)

    best = None
    if u_hint is not None:
        u1, u2 = u_hint
        best = eval_u(u1, u2)
    if best is None:
        u0 = TWO * (Lam * mu).sqrt() * x_m / sc
        if bool(u0 > arb(4) / FIVE):
            u0 = arb(4) / FIVE
        if bool(u0 < ONE / arb(10000)):
            u0 = ONE / arb(10000)
        while eval_u(arb(u0.mid()), arb(u0.mid())) is None:
            u0 = u0 * THREE / FOUR
        u1 = arb(u0.mid())
        u2 = arb(u0.mid())
        best = eval_u(u1, u2)

    if u_hint is not None:
        step = arb_min(u1 / arb(16), ONE / arb(32))
        max_it = 10
    else:
        step = arb_min(u1 / FOUR, ONE / EIGHT)
        max_it = 20
    # 4 cardinal + 2 diagonal directions (fast, captures symmetric + skew coupling)
    dirs = [(ONE, ZERO), (-ONE, ZERO), (ZERO, ONE), (ZERO, -ONE), (ONE, ONE), (-ONE, -ONE)]
    min_step = arb_min(u1 / arb(2048), ONE / arb(2048))
    for _ in range(max_it):
        improved = False
        for d1, d2 in dirs:
            nu1 = arb((u1 + d1 * step).mid())
            nu2 = arb((u2 + d2 * step).mid())
            v = eval_u(nu1, nu2)
            if v is not None and bool(v > best):
                best = v
                u1, u2 = nu1, nu2
                improved = True
        if not improved:
            step = step / TWO
            if bool(step < min_step):
                break
    return u1, u2


def quad_min_sym(h0, h1, l2, h):
    """Exact certified lower bound on h0 + h1*t + (1/2)*l2*t^2 for t in [-h, +h]."""
    q2 = l2 / TWO
    v_l = h0 - h1 * h + q2 * h * h
    v_r = h0 + h1 * h + q2 * h * h
    best = arb_min_lo(v_l, v_r)
    if bool(q2 > ZERO):
        tv = -h1 / l2
        if bool(tv.upper() >= (-h).lower()) and bool(tv.lower() <= h.upper()):
            vv = h0 - (h1 * h1) / (TWO * l2)
            best = arb_min_lo(best, vv)
    elif not bool(q2 <= ZERO):
        t_iv = (-h).union(h)
        v_iv = h0 + t_iv * (h1 + q2 * t_iv)
        best = arb_min_lo(best, v_iv)
    return best


def eval_H_line_lb(c_a, c_b, alpha_x, beta_x, A, B, C0):
    """Exact 2nd-order Taylor lower bound on H(c) = A*S(c + x(c)/2) + B*S(c - x(c)/2) + C0*x(c) - S(c)
    for c in [c_a, c_b] where x(c) = alpha_x * c + beta_x is affine in c.
    Sound even across knots a1, a2, 1-a2, 1-a1 since H is C^1 with piecewise-continuous H'' >= L2.
    Note: nonpositive early-exit returns (arb(H_m.lower()) <= 0) are rejection indicators only
    (callers accept iff lb > 0), not certified full-segment lower bounds on min_{[c_a, c_b]} H."""
    c_m = (c_a + c_b) / TWO
    h_c = (c_b - c_a) / TWO
    x_m = alpha_x * c_m + beta_x
    up_m = c_m + x_m / TWO
    um_m = c_m - x_m / TWO
    H_m = A * S_val_pt(up_m) + B * S_val_pt(um_m) + C0 * x_m - S_val_pt(c_m)
    if not bool(H_m > ZERO):
        return arb(H_m.lower())
    sp = ONE + alpha_x / TWO
    sm = ONE - alpha_x / TWO
    H_p_m = A * sp * S_deriv_pt(up_m) + B * sm * S_deriv_pt(um_m) + C0 * alpha_x - S_deriv_pt(c_m)
    up_lo = c_a + (alpha_x * c_a + beta_x) / TWO
    up_hi = c_b + (alpha_x * c_b + beta_x) / TWO
    um_lo = c_a - (alpha_x * c_a + beta_x) / TWO
    um_hi = c_b - (alpha_x * c_b + beta_x) / TWO
    um_a = arb_min_lo(um_lo, um_hi)
    um_b = arb_max_hi(um_lo, um_hi)
    d2_p = S_d2_encl(up_lo, up_hi)
    d2_m = S_d2_encl(um_a, um_b)
    d2_c = S_d2_encl(c_a, c_b)
    L2 = arb((A * sp * sp * d2_p + B * sm * sm * d2_m - d2_c).lower())
    return quad_min_sym(H_m, H_p_m, L2, h_c)


def cert_check4_seg_worker(task):
    ctx.prec = PREC
    name, dl_p, dh_p, al_p, mu_p, lam_p, seg_idx = task
    t0 = time.perf_counter_ns()
    d_lo, d_hi = rat(dl_p), rat(dh_p)
    al, mu, Lam = rat(al_p), rat(mu_p), rat(lam_p)
    s_lo = s_arb(d_lo)
    s_hi = s_arb(d_hi)

    # Exact 3-segment partition of c in [1/512, 1/2] matching exact piecewise-linear b_4(2c-1):
    segs = [
        (C_HALF_COLLAR, ONE / arb(16), TWO, ZERO),
        (ONE / arb(16), FIVE / arb(16), ONE, ONE / arb(16)),
        (FIVE / arb(16), HALF, ZERO, THREE / EIGHT),
    ]
    c0, c1, at, bt = segs[seg_idx]
    th_edges = [ZERO, ONE / arb(128), ONE / arb(32), ONE / EIGHT, ONE / FOUR, HALF, ONE]

    c_pts = [c0, c1]
    for kn in [A1, ONE / arb(128), ONE / arb(64), ONE / arb(32), ONE / EIGHT, THREE / arb(16), A2, THREE / EIGHT]:
        if bool(kn > c0) and bool(kn < c1):
            c_pts.append(kn)
    for i in range(len(c_pts)):
        for j in range(i + 1, len(c_pts)):
            if bool(c_pts[j] < c_pts[i]):
                c_pts[i], c_pts[j] = c_pts[j], c_pts[i]

    stk = []
    for ic in range(len(c_pts) - 1):
        # Fix x_bot ONCE per initial c-strip so bisected children share the exact same
        # global (c, theta) affine coordinate chart (zero horizontal gap slivers!).
        # Since S is strictly increasing on [0, 1/2], x_bot_strip <= 0.002 * S(c) for ALL c in [c_pts[ic], c_pts[ic+1]].
        x_bot_strip = (S_val_pt(c_pts[ic]).lower() * X_SMALL_RATIO).lower()
        assert bool(x_bot_strip > ZERO) and bool(x_bot_strip < at * c_pts[ic] + bt), (
            f"{name} seg{seg_idx} invalid x_bot_strip={x_bot_strip} at c={c_pts[ic]}"
        )
        for it in range(len(th_edges) - 1):
            stk.append((c_pts[ic], c_pts[ic + 1], th_edges[it], th_edges[it + 1], x_bot_strip, None))

    n_boxes = 0
    area_covered = ZERO
    min_abs = arb(100)
    min_norm = arb(100)

    while stk:
        c_a, c_b, th_a, th_b, x_bot, u_hint = stk.pop()
        n_boxes += 1
        c_m = (c_a + c_b) / TWO
        th_m = (th_a + th_b) / TWO
        x_top_m = at * c_m + bt
        x_m = x_bot + th_m * (x_top_m - x_bot)

        # Quick analytic symmetric candidate for small/moderate x avoids search on ~70% of boxes!
        ok = False
        best_lb = arb(-1)
        u_used = u_hint

        candidates = []
        if u_hint is not None:
            candidates.append(("hint", u_hint))
        if bool(th_b <= ONE / EIGHT):
            sc_m = S_val_pt(c_m)
            u_sym = arb((TWO * (Lam * mu).sqrt() * x_m / sc_m).mid())
            if bool(u_sym > ZERO) and bool(u_sym < HALF):
                candidates.append(("sym", (u_sym, u_sym)))
        candidates.append(("opt", None))

        for tag, cand in candidates:
            if tag == "opt":
                u_used = opt_u12_arb(c_m, x_m, s_lo, s_hi, al, mu, Lam, u_hint=u_hint)
            else:
                u_used = cand
            cc = cs_coeffs(u_used[0], u_used[1], s_lo, s_hi, al, mu, Lam)
            if cc is None:
                continue
            A_lo, B_lo, A_hi, B_hi, C0 = cc
            box_lb = arb(100)
            all_pos = True
            for th_e in (th_a, th_b):
                al_e = th_e * at
                be_e = x_bot * (ONE - th_e) + th_e * bt
                lb1 = eval_H_line_lb(c_a, c_b, al_e, be_e, A_lo, B_lo, C0)
                if not bool(lb1 > ZERO):
                    all_pos = False
                    break
                lb2 = eval_H_line_lb(c_a, c_b, al_e, be_e, A_hi, B_hi, C0)
                if not bool(lb2 > ZERO):
                    all_pos = False
                    break
                cur_lb = arb_min_lo(lb1, lb2)
                box_lb = arb_min_lo(box_lb, cur_lb)
            if all_pos:
                ok = True
                best_lb = box_lb
                break

        if ok:
            area_covered = area_covered + (c_b - c_a) * (th_b - th_a)
            min_abs = arb_min_lo(min_abs, best_lb)
            x_max_box = x_bot + th_b * (at * c_b + bt - x_bot)
            sc_lo = arb(S_val_pt(c_a).lower())
            nrm = best_lb / (x_max_box * x_max_box / sc_lo)
            min_norm = arb_min_lo(min_norm, nrm)
        else:
            assert n_boxes < 25000, f"{name} seg{seg_idx} Check4 budget exceeded at c=[{c_a},{c_b}], th=[{th_a},{th_b}]"
            dx_th = (th_b - th_a) * (x_top_m - x_bot)
            if bool((c_b - c_a) >= dx_th):
                stk.append((c_a, c_m, th_a, th_b, x_bot, u_used))
                stk.append((c_m, c_b, th_a, th_b, x_bot, u_used))
            else:
                stk.append((c_a, c_b, th_a, th_m, x_bot, u_used))
                stk.append((c_a, c_b, th_m, th_b, x_bot, u_used))

    # Built-in exact dyadic measure invariant: all accepted leaves partition [c0, c1] x [0, 1] with zero gap!
    assert bool(area_covered == (c1 - c0)), (
        f"{name} seg{seg_idx} area mismatch: covered={area_covered}, expected={c1 - c0}"
    )

    return dict(
        name=name,
        seg_idx=seg_idx,
        wall_ns=time.perf_counter_ns() - t0,
        n_boxes=n_boxes,
        min_abs_str=min_abs.lower().str(25),
        min_norm_str=min_norm.lower().str(25),
    )


# ===========================================================================
# AST ZERO-FLOAT & PORTABILITY AUDIT
# ===========================================================================
def run_ast_audit():
    path = Path(__file__).resolve()
    src = path.read_text(encoding="utf-8")
    tree = ast.parse(src, filename=str(path))
    float_refs = []
    banned_imports = []
    allowed_mods = {"__future__", "argparse", "ast", "multiprocessing", "pathlib", "sys", "time", "flint"}
    float_literals = []
    int_divs = []
    bad_pows = []

    def _is_int_lit(n):
        return (isinstance(n, ast.Constant) and type(n.value) is int) or (
            isinstance(n, ast.UnaryOp)
            and isinstance(n.op, (ast.USub, ast.UAdd))
            and _is_int_lit(n.operand)
        )

    for node in ast.walk(tree):
        if isinstance(node, ast.Name) and node.id == "float":
            float_refs.append(node.lineno)
        elif isinstance(node, ast.Attribute) and node.attr == "float":
            float_refs.append(node.lineno)
        elif isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] not in allowed_mods:
                    banned_imports.append((node.lineno, alias.name))
        elif isinstance(node, ast.ImportFrom):
            if node.module and node.module.split(".")[0] not in allowed_mods:
                banned_imports.append((node.lineno, node.module))
        elif isinstance(node, ast.Constant) and type(node.value).__name__ in ("float", "complex"):
            # Allow zero IEEE-754 float/complex literals in the entire verifier!
            float_literals.append((node.lineno, node.value))
        elif isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
            if _is_int_lit(node.left) or _is_int_lit(node.right):
                int_divs.append(node.lineno)
        elif isinstance(node, ast.AugAssign) and isinstance(node.op, ast.Div):
            int_divs.append(node.lineno)
        elif isinstance(node, ast.BinOp) and isinstance(node.op, ast.Pow):
            if not (isinstance(node.right, ast.Constant) and type(node.right.value) is int and node.right.value >= 1):
                bad_pows.append(node.lineno)
    # Also ensure zero hardcoded home paths (skip check tokens themselves via concatenation)
    bad_prefixes = (
        "/usr/local/google/" + "ho" + "me/",
        "/ho" + "me/",
        "/Us" + "ers/",
    )
    has_hardcoded_home = any(
        any(pref in ln for pref in bad_prefixes) for ln in src.splitlines()
    )
    assert not float_refs, f"Zero-Float violation: float refs at lines {float_refs}"
    assert not banned_imports, f"Disallowed imports found: {banned_imports}"
    assert not float_literals, f"IEEE-754 float/complex literals found at lines {float_literals}"
    assert not int_divs, f"True-division with int literal or /= found at lines {int_divs}"
    assert not bad_pows, f"Non-positive-integer exponent in ** found at lines {bad_pows}"
    assert not has_hardcoded_home, "Hardcoded user home path found!"
    return dict(
        path=str(path),
        lines=len(src.splitlines()),
        float_calls=len(float_refs),
        float_literals=len(float_literals),
        int_divs=len(int_divs),
        bad_pows=len(bad_pows),
        banned_imports=len(banned_imports),
        hardcoded_paths=has_hardcoded_home,
    )


# ===========================================================================
# MAIN ENTRYPOINT
# ===========================================================================
def main():
    parser = argparse.ArgumentParser(description="Standalone 96-bit Zero-Float flint.arb verifier for Yu's conjecture on [0.90, 1].")
    parser.add_argument("--workers", type=int, default=28, help="Max worker processes (<= 28).")
    args = parser.parse_args()
    workers = max(1, min(args.workers, 28))

    t_all = time.perf_counter_ns()
    print("=" * 84, flush=True)
    print("Yu's q = 1/2 Conjecture on rho in [0.90, 1] — Geometric-Mean Zero-Float Arb Verifier", flush=True)
    print(f"Precision: {PREC} bits | Bands: {len(BAND_SPECS)} | Workers: {workers}", flush=True)
    print("=" * 84, flush=True)

    # [AST] Zero-Float audit first
    ast_res = run_ast_audit()
    print(
        f"[AST]     PASS | {ast_res['lines']} lines | float() calls: {ast_res['float_calls']} | "
        f"float literals: {ast_res['float_literals']} | int-lit divs: {ast_res['int_divs']} | "
        f"banned imports: {ast_res['banned_imports']} | hardcoded paths: {ast_res['hardcoded_paths']}",
        flush=True,
    )

    # [Check 0] Kernel concavity & monotonicity lemmas
    c0 = run_check0()
    print(
        f"[Check 0] PASS in {fmt_ns(c0['wall_ns'])}s | {c0['n_intervals']} intervals | "
        f"min(w0)={c0['min_w0'].str(8)} | min(1-t^2*w0)={c0['min_1mt2w0'].str(8)} | "
        f"min(-G''_int)={c0['min_gpp_int'].str(8)} | "
        f"max(gtilde')={c0['max_gtp'].str(8)} | min(dK_ode/dt)={c0['min_dkode'].str(8)}",
        flush=True,
    )

    # [Check 1] Profile S_iso + small-x + linear half-collar
    c1 = run_check1()
    print(
        f"[Check 1] PASS in {fmt_ns(c1['wall_ns'])}s | {c1['n_intervals']} collar intervals | "
        f"rho={c1['rho'].str(10)} | kap0={c1['kap0'].str(10)} | "
        f"K_sup<={c1['K_sup'].str(9)} < 0.79186 | K_eff<={c1['K_eff'].str(9)} <= 0.79715422 | "
        f"min_smallx_margin={c1['min_smallx_margin'].str(8)}",
        flush=True,
    )
    print(
        "  C1 margins: " + " | ".join(f"{nm}={m_lo.str(8)}" for nm, _, m_lo in c1["band_margins"]),
        flush=True,
    )

    # [Check 3] All 20 monotone n <= 3 base cases over ALL d in [0, 0.05] + 168 n=4 b_4 check
    c3 = run_check3()
    print(
        f"[Check 3] PASS in {fmt_ns(c3['wall_ns'])}s | {c3['total_fns']} monotone n<=3 fns "
        f"({c3['n_const']} const, {c3['n_dict']} dict, {c3['n_strict']} strict) + {c3['n_mono4']} n=4 b4 fns | "
        f"{c3['n_evals']} d-interval evals | min_strict_gap={c3['min_strict_gap'].str(8)} "
        f"(idx={c3['worst_fn'][0]}, k={c3['worst_fn'][1]}/8)",
        flush=True,
    )

    # [Check 2] Pointwise two-point inequality (Theorem 5.1) across all 19 bands (parallel)
    t_c2 = time.perf_counter_ns()
    n_w2 = min(workers, len(BAND_SPECS))
    with mp.Pool(n_w2) as pool:
        c2_res = pool.map(cert_check2_band_worker, BAND_SPECS)
    c2_wall_ns = time.perf_counter_ns() - t_c2
    c2_tot_boxes = sum(r["tot_boxes"] for r in c2_res)
    print(f"\n[Check 2] PASS in {fmt_ns(c2_wall_ns)}s wall | total boxes = {c2_tot_boxes:,}", flush=True)
    for r in c2_res:
        cnt = r["counts"]
        print(
            f"  {r['name']:3s}: {r['tot_boxes']:6d} boxes ({fmt_ns(r['wall_ns']):>5s}s) | "
            f"min_ratio={r['min_ratio_str']} | min_margin=+{r['min_margin_str']} | "
            f"[(0,0)={cnt[0]}, R2={cnt[1]}, 3a={cnt[2]}, 3b={cnt[3]}, 3c={cnt[4]}, Diag={cnt[5]}, R4={cnt[6]}]",
            flush=True,
        )

    # [Check 4] 2D Cauchy-Schwarz across all 19 bands x 3 segments = 57 parallel tasks
    t_c4 = time.perf_counter_ns()
    c4_tasks = [
        (nm, dl, dh, al_p, mu_p, lam_p, seg_idx)
        for (nm, dl, dh, al_p, mu_p, lam_p) in BAND_SPECS
        for seg_idx in (0, 1, 2)
    ]
    n_w4 = min(workers, len(c4_tasks))
    with mp.Pool(n_w4) as pool:
        c4_raw = pool.map(cert_check4_seg_worker, c4_tasks)
    c4_wall_ns = time.perf_counter_ns() - t_c4

    # Aggregate Check 4 per band using exact arb comparisons
    by_band = {}
    for item in c4_raw:
        nm = item["name"]
        if nm not in by_band:
            by_band[nm] = dict(boxes=0, min_abs=arb(100), min_norm=arb(100), seg_boxes=[0, 0, 0], max_ns=item["wall_ns"])
        rec = by_band[nm]
        rec["boxes"] += item["n_boxes"]
        rec["seg_boxes"][item["seg_idx"]] = item["n_boxes"]
        if item["wall_ns"] > rec["max_ns"]:
            rec["max_ns"] = item["wall_ns"]
        rec["min_abs"] = arb_min(rec["min_abs"], arb(arb(item["min_abs_str"]).lower()))
        rec["min_norm"] = arb_min(rec["min_norm"], arb(arb(item["min_norm_str"]).lower()))

    c4_tot_boxes = sum(v["boxes"] for v in by_band.values())
    print(f"\n[Check 4] PASS in {fmt_ns(c4_wall_ns)}s wall | total boxes = {c4_tot_boxes:,}", flush=True)
    for nm, _, _, al_p, mu_p, lam_p in BAND_SPECS:
        rec = by_band[nm]
        sb = rec["seg_boxes"]
        print(
            f"  {nm:3s} (al={al_p[0]}/{al_p[1]}, mu={mu_p[0]}/{mu_p[1]}, Lam={lam_p[0]}/{lam_p[1]}): "
            f"{rec['boxes']:6d} boxes (max_seg {fmt_ns(rec['max_ns']):>5s}s) | "
            f"min_abs={rec['min_abs'].str(8)} | min_norm={rec['min_norm'].str(8)} | segs={sb}",
            flush=True,
        )

    tot_wall_ns = time.perf_counter_ns() - t_all
    print("\n" + "=" * 84, flush=True)
    print(
        f"ALL CHECKS PASSED (AST + Check 0 + Check 1 + Check 2 + Check 3 + Check 4) in {fmt_ns(tot_wall_ns)}s!",
        flush=True,
    )
    print("=" * 84, flush=True)


if __name__ == "__main__":
    main()
