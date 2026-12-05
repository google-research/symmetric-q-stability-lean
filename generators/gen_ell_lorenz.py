#!/usr/bin/env python3
# Copyright 2026 Google LLC
# Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
"""Generate Pure-Init 48-Bit + GL3 Elliptic-Cone Lorenz Discharge Shards (`EllU1D*`, `EllUb1*`,
`EllSummaries`, `EllLorenz`) for YuQ9 Interior Slabs `03..31`.

Uses the exact 50 `phi_ell_cert_*.json` anchors (`YuQ9/Ell/Hess/EllR*Hess.olean` + `EllR0637Hess.olean`)
with **0.0 slack** against `q9_cover.json.gz`'s `lorenz_rhs_arb`, discharging BOTH `U_Phi` (1D 2-point
kink/tangent certs) and `U_{b,1}` (2D corner supporting plane + convex-comb certs for `f`-channel cuts
where `u_b1 < u_plain`), strictly parameterized on `EllAnchorTwoPtHyp id`.

NEVER edits `YuQ9/Ell/*`, `Slab*Poly3D*`, `Slab*LowBeta*`, or `Slab*DataSmooth*`!
"""
from __future__ import annotations

import argparse
import gzip
import json
import math
import sys
import time
from fractions import Fraction as Q
from pathlib import Path
from typing import Any

import flint
from flint import arb

ROOT = Path(__file__).resolve().parent.parent
BUNDLE = Path(__file__).resolve().parent.parent / "refs" / "q9_audit_bundle"
for _p in (str(BUNDLE), str(BUNDLE / "base_modules")):
    if _p not in sys.path:
        sys.path.insert(0, _p)

import exact_q9 as EQ9

# Prepopulate all 50 elliptic anchors
_ANCHOR_SPECS: dict[str, tuple[dict[str, Any], Q]] = {}
for _p in sorted((BUNDLE / "anchors").glob("phi_ell_cert_*.json")):
    _rel = f"anchors/{_p.name}"
    _tag = _p.stem.replace("phi_ell_cert_", "")
    _cert = json.loads(_p.read_text())
    _sp = EQ9.CPE.parse_ell_spec(_cert["spec"])
    _, _rsb_q, _, _ = EQ9.CPE.verify_ell_cutoffs(_sp)
    EQ9._PREVERIFIED_ELL_ANCHORS[_rel] = (_sp, _rsb_q)
    _ANCHOR_SPECS[_tag] = (_sp, _rsb_q)

flint.ctx.dps = 30

B48_CS = 1 << 48
B48_CO = 1 << 96

# 6-point Gauss-Legendre on [-1, 1] for fast float64 evaluation in Python search
_GL6_X = [
    -0.9324695142031521, -0.6612093864662645, -0.2386191860831969,
     0.2386191860831969,  0.6612093864662645,  0.9324695142031521,
]
_GL6_W = [
    0.1713244923791704, 0.3607615730481386, 0.4679139345726910,
    0.4679139345726910, 0.3607615730481386, 0.1713244923791704,
]
_INV_SQRT2 = 1.0 / math.sqrt(2.0)
_INV_SQRT2PI = 1.0 / math.sqrt(2.0 * math.pi)
_TWO_PI = 2.0 * math.pi


def fmt_int(z: int) -> str:
    return f"({z})" if z < 0 else str(z)


def fmt_qpair(q: Q) -> str:
    return f"({fmt_int(q.numerator)}, {q.denominator})"


def fmt_b48(M: int, R: int) -> str:
    return f"⟨{M}, {R}, true⟩"


def q_to_arb(q: Q) -> arb:
    return arb(q.numerator) / arb(q.denominator)


def arb_to_b48(x: arb, extra_rad: int = 8) -> tuple[int, int]:
    """Convert a flint.arb enclosure into a certified B48 `(M, R)` with `extra_rad` ULP margin."""
    flint.ctx.dps = 30
    lo_a = x.lower()
    hi_a = x.upper()
    # Multiply by 2^48 using flint.arb
    scale = arb(B48_CS)
    lo_s = (lo_a * scale).floor()
    hi_s = (hi_a * scale).ceil()
    i_lo = int(float(lo_s)) - extra_rad
    i_hi = int(float(hi_s)) + extra_rad
    # Verify exact integer bounds via arb comparison
    while arb(i_lo) > lo_a * scale:
        i_lo -= 1
    while arb(i_hi) < hi_a * scale:
        i_hi += 1
    mid = (i_lo + i_hi) // 2
    rad = max(mid - i_lo, i_hi - mid)
    return (B48_CO + mid, rad)


def _norm_cdf_f(x: float) -> float:
    return 0.5 * math.erfc(-x * _INV_SQRT2)


def _norm_pdf_f(x: float) -> float:
    return _INV_SQRT2PI * math.exp(-0.5 * x * x)


def _norm_ppf_f(u: float) -> float:
    """Fast float64 inverse standard normal CDF via bisection + Newton (~1e-15 accuracy)."""
    if u <= 0.0:
        return -40.0
    if u >= 1.0:
        return 40.0
    if u == 0.5:
        return 0.0
    lo, hi = -10.0, 10.0
    if u < 1e-15:
        lo = -12.0
    elif u > 1.0 - 1e-15:
        hi = 12.0
    for _ in range(40):
        m = 0.5 * (lo + hi)
        if _norm_cdf_f(m) < u:
            lo = m
        else:
            hi = m
    x = 0.5 * (lo + hi)
    for _ in range(4):
        p = _norm_pdf_f(x)
        if p > 1e-300:
            x -= (_norm_cdf_f(x) - u) / p
    return x


def arb_ppf(q: Q) -> arb:
    """Certified flint.arb enclosure of `gaussInv q` for `0 < q < 1`."""
    flint.ctx.dps = 30
    u_a = q_to_arb(q)
    x0 = _norm_ppf_f(float(q))
    x = arb(x0)
    inv_sqrt2 = arb(1) / arb(2).sqrt()
    inv_sqrt2pi = arb(1) / (arb(2) * arb.pi()).sqrt()
    # 3 Newton iterations in 30-dps arb
    for _ in range(4):
        fx = arb(0.5) * ((-x) * inv_sqrt2).erfc() - u_a
        dfx = inv_sqrt2pi * (-arb(0.5) * x * x).exp()
        x = arb(x.mid()) - fx / dfx
    # Verify rigorous bracket `[x_lo, x_hi]` using monotonicity of Phi
    xm = float(x.mid())
    # B48.Phi has ~10^-11 error; choose half-width so `Phi(x - h) <= u <= Phi(x + h)` in B48!
    pdf_est = max(1e-12, _norm_pdf_f(xm))
    # Target Phi-margin >= 2^-37 (~7.3e-12) so B48.Phi rounding (~500 ULP = 1.8e-12) never overlaps
    h_x = max(2.0 ** -39, (2.0 ** -36) / pdf_est)
    # Cap h_x so we don't blow up far in extreme tails, but increase if needed
    for _ in range(10):
        x_lo = arb(x.mid()) - arb(h_x)
        x_hi = arb(x.mid()) + arb(h_x)
        p_lo = arb(0.5) * ((-x_lo) * inv_sqrt2).erfc()
        p_hi = arb(0.5) * ((-x_hi) * inv_sqrt2).erfc()
        if bool(p_lo < u_a) and bool(u_a < p_hi):
            return arb(x.mid(), h_x)
        h_x *= 2.0
    raise RuntimeError(f"Failed to bracket gaussInv({q})")


def b48_ppf(q: Q) -> tuple[int, int]:
    """Return certified `(M, R)` B48 bracket for `gaussInv q` that passes `checkPpfBracket48`."""
    x_a = arb_ppf(q)
    return arb_to_b48(x_a, extra_rad=4)


def b48_arcsin_q(q: Q) -> tuple[int, int]:
    """Return certified `(M, R)` B48 bracket for `arcsin q` that passes `checkArcsinBracket48`."""
    flint.ctx.dps = 30
    r_a = q_to_arb(q)
    th_a = r_a.asin()
    cos_est = max(1e-4, math.sqrt(max(1e-12, 1.0 - float(q) ** 2)))
    # B48.sinCos01 has ~20 ULP error; sin-margin ~2^-38 => th-margin ~2^-38 / cos(th)
    extra = max(64, int(math.ceil((2.0 ** 10) / cos_est)))
    return arb_to_b48(th_a, extra_rad=extra)


def b48_arcsin_rho(sp_f: dict[str, float], a_q: Q, b_q: Q, x_b48: tuple[int, int], y_b48: tuple[int, int], sp: dict) -> tuple[int, int]:
    """Return certified `(M, R)` B48 bracket for `arcsin(ellRho(x, y))` covering `[x_b48] x [y_b48]`."""
    flint.ctx.dps = 30
    x_a = (arb(x_b48[0] - B48_CO) + arb(0, x_b48[1])) / arb(B48_CS)
    y_a = (arb(y_b48[0] - B48_CO) + arb(0, y_b48[1])) / arb(B48_CS)
    u = x_a + y_a
    v = x_a - y_a
    au = q_to_arb(sp["au_q"])
    av = q_to_arb(sp["av_q"])
    d = q_to_arb(sp["d_q"])
    r0 = q_to_arb(sp["r0_q"])
    r1 = q_to_arb(sp["r1_q"])
    R = (au * u * u + av * v * v + d * d).sqrt()
    rho = r0 + (r1 - r0) * (-(R - d)).exp()
    th = rho.asin()
    cos_est = max(1e-4, math.sqrt(max(1e-12, 1.0 - float(rho.mid()) ** 2)))
    # Pad generously enough for B48 evalEllRho48 rounding (~500 ULP in rho)
    extra = max(256, int(math.ceil(4096.0 / cos_est)))
    return arb_to_b48(th, extra_rad=extra)


class FastEllFloat:
    """Fast float64 evaluator of `ellPhiHat - eps`, `gaussLambda (-r_sb)`, and exact partials."""

    def __init__(self, sp: dict[str, Any], r_sb_q: Q):
        self.sp = sp
        self.r_sb_q = r_sb_q
        self.r = float(sp["r_q"])
        self.r0 = float(sp["r0_q"])
        self.r1 = float(sp["r1_q"])
        self.delta = self.r1 - self.r0
        self.rsb = float(r_sb_q)
        self.ssb = math.sqrt(1.0 - self.rsb * self.rsb)
        self.c = float(sp["c_q"])
        self.c0 = 1.0 - self.c
        self.au = float(sp["au_q"])
        self.av = float(sp["av_q"])
        self.d = float(sp["d_q"])
        self.d2 = self.d * self.d
        self.eps = float(sp["eps_q"])
        self.th0 = math.asin(self.r0)
        self.th_sb = math.asin(self.rsb)
        self._ppf_cache: dict[Q, float] = {}

    def ppf(self, q: Q) -> float:
        v = self._ppf_cache.get(q)
        if v is None:
            v = _norm_ppf_f(float(q))
            self._ppf_cache[q] = v
        return v

    def _plackett(self, th_lo: float, th_hi: float, A: float, B2: float, panels: int = 6) -> float:
        if th_hi <= th_lo:
            return 0.0
        h = (th_hi - th_lo) / panels
        half_h = 0.5 * h
        tot = 0.0
        for j in range(panels):
            mid = th_lo + (j + 0.5) * h
            s = 0.0
            for xi, wi in zip(_GL6_X, _GL6_W):
                t = mid + half_h * xi
                ct = math.cos(t)
                st = math.sin(t)
                denom = 2.0 * ct * ct
                s += wi * math.exp(-(A + B2 * st) / denom)
            tot += half_h * s
        return tot / _TWO_PI

    def eval_hat(self, a: float, b: float, x: float | None = None, y: float | None = None) -> tuple[float, float, float, float, float]:
        """Return `(pHat, gaR, gbR, gaL, gbL)` at `(a, b) in (0, 1)^2`."""
        if x is None:
            x = _norm_ppf_f(a)
        if y is None:
            y = _norm_ppf_f(b)
        u = x + y
        v = x - y
        R = math.sqrt(self.au * u * u + self.av * v * v + self.d2)
        dex = self.delta * math.exp(-(R - self.d))
        rho = self.r0 + dex
        th1 = math.asin(rho)
        A = x * x + y * y
        B2 = 2.0 * x * y
        F = a * b - self._plackett(0.0, th1, A, B2, panels=6)
        m0 = max(0.0, a + b - 1.0)
        pHat = self.c * F + self.c0 * m0 - self.eps
        sr = math.sqrt(1.0 - rho * rho)
        sx = (self.au * u + self.av * v) / R
        sy = (self.au * u - self.av * v) / R
        za = (y + rho * x) / sr
        zb = (x + rho * y) / sr
        fa = _norm_cdf_f(za) + (dex * sx / sr) * _norm_pdf_f(za)
        fb = _norm_cdf_f(zb) + (dex * sy / sr) * _norm_pdf_f(zb)
        kR = self.c0 if a + b >= 1.0 - 1e-15 else 0.0
        kL = self.c0 if a + b > 1.0 + 1e-15 else 0.0
        return (pHat, self.c * fa + kR, self.c * fb + kR, self.c * fa + kL, self.c * fb + kL)

    def eval_sb(self, a: float, b: float, x: float | None = None, y: float | None = None) -> tuple[float, float, float]:
        """Return `(pSb, ga, gb)` at `(a, b) in (0, 1)^2`."""
        if x is None:
            x = _norm_ppf_f(a)
        if y is None:
            y = _norm_ppf_f(b)
        A = x * x + y * y
        B2 = 2.0 * x * y
        pSb = a * b - self._plackett(0.0, self.th_sb, A, B2, panels=6)
        ga = _norm_cdf_f((y + self.rsb * x) / self.ssb)
        gb = _norm_cdf_f((x + self.rsb * y) / self.ssb)
        return (pSb, ga, gb)

    def eval_1d_best(self, a: float, al: float, x: float) -> tuple[bool, float, float, float]:
        """Return `(useSb, p, sR, sL)` picking whichever piece is larger at `(a, al)`."""
        y = _norm_ppf_f(al)
        ph, _, gbR, _, gbL = self.eval_hat(a, al, x, y)
        ps, _, gsb = self.eval_sb(a, al, x, y)
        if ps > ph:
            return (True, ps, gsb, gsb)
        return (False, ph, gbR, gbL)


def _snap_open01(v: float, den: int, mode: str) -> Q:
    """Snap `v` to a clean dyadic rational strictly in `(0, 1)`."""
    if mode == "floor":
        n = max(1, min(den - 1, int(math.floor(v * den))))
    else:
        n = max(1, min(den - 1, int(math.ceil(v * den))))
    return Q(n, den)


def _check_1d_pair_f(fe: FastEllFloat, a_q: Q, tau_q: Q, u_q: Q, al_q: Q, ah_q: Q,
                     use_sb_l: bool, use_sb_h: bool, margin: float = 1e-9) -> bool:
    """Fast conservative float64 simulation of `checkEllU1DCert` with `margin` safety pad."""
    a = float(a_q)
    x = fe.ppf(a_q)
    omt = 1.0 - float(tau_q)
    u_lim = float(u_q) - margin
    al, ah = float(al_q), float(ah_q)
    yl, yh = fe.ppf(al_q), fe.ppf(ah_q)

    if use_sb_l:
        pL, _, gL = fe.eval_sb(a, al, x, yl)
        sRL, sLL = gL, gL
    else:
        pL, _, sRL, _, sLL = fe.eval_hat(a, al, x, yl)
        # Exact rational kink check for a + al vs 1!
        s_q = a_q + al_q
        sRL = sRL - (fe.c0 if a + al >= 1.0 - 1e-15 else 0.0) + (fe.c0 if s_q >= 1 else 0.0)
        sLL = sLL - (fe.c0 if a + al > 1.0 + 1e-15 else 0.0) + (fe.c0 if s_q > 1 else 0.0)

    if use_sb_h:
        pH, _, gH = fe.eval_sb(a, ah, x, yh)
        sRH, sLH = gH, gH
    else:
        pH, _, sRH, _, sLH = fe.eval_hat(a, ah, x, yh)
        s_q = a_q + ah_q
        sRH = sRH - (fe.c0 if a + ah >= 1.0 - 1e-15 else 0.0) + (fe.c0 if s_q >= 1 else 0.0)
        sLH = sLH - (fe.c0 if a + ah > 1.0 + 1e-15 else 0.0) + (fe.c0 if s_q > 1 else 0.0)

    # Conservative B48 error pad (~1e-10)
    pad = 1e-10
    pL -= pad; pH -= pad
    sRL -= pad; sLL += pad
    sRH -= pad; sLH += pad

    # 1. Left interval [0, al] (right tangent at al)
    b_left = omt * al - pL + max(sLL - omt, 0.0) * al
    if b_left > u_lim:
        return False
    # 2. Right interval [ah, 1] (left tangent at ah)
    b_right = omt * ah - pH + max(omt - sRH, 0.0) * (1.0 - ah)
    if b_right > u_lim:
        return False
    # 3. Middle interval [al, ah]
    if al_q == ah_q:
        return True
    w = ah - al
    b_ml = omt * al - pL + max(omt - sRL, 0.0) * w
    b_mr = omt * ah - pH + max(sLH - omt, 0.0) * w
    if b_ml <= u_lim or b_mr <= u_lim:
        return True
    if sRL < omt - 1e-11 and omt + 1e-11 < sLH:
        d_int = (pL - pH + sLH * w) / (sLH - sRL)
        if d_int <= 0.0:
            bk = omt * al - pL
        elif d_int >= w:
            bk = omt * ah - pH
        else:
            bk = omt * al - pL + (omt - sRL) * d_int
        if bk <= u_lim:
            return True
    return False


def build_u1d_cert(fe: FastEllFloat, mu_q: Q, tau_q: Q, u_q: Q) -> dict[str, Any]:
    """Synthesize a 2-point `EllU1DCert` witnessing `U_Phi (ellPhiTilde sp) tau mu <= u`."""
    if (mu_q == 0 and tau_q >= 0) or tau_q >= 1:
        assert u_q >= 0
        return {"mu": mu_q, "tau": tau_q, "uBound": u_q, "kind": "trivZero"}
    if mu_q == 1:
        assert u_q >= 0 and u_q >= Q(1) - tau_q
        return {"mu": mu_q, "tau": tau_q, "uBound": u_q, "kind": "trivOne"}

    a_q = Q(1) - mu_q
    a = float(a_q)
    x = fe.ppf(a_q)
    omt = 1.0 - float(tau_q)

    # Locate maximizer alpha* via golden-section search on concave g(alpha) = omt*alpha - max(pHat, pSb)
    lo, hi = 1e-10, 1.0 - 1e-10
    gr = 0.5 * (math.sqrt(5.0) - 1.0)
    c_pt = hi - gr * (hi - lo)
    d_pt = lo + gr * (hi - lo)

    def g_val(al: float) -> float:
        _, p, _, _ = fe.eval_1d_best(a, al, x)
        return omt * al - p

    fc = g_val(c_pt)
    fd = g_val(d_pt)
    for _ in range(52):
        if fc < fd:
            lo = c_pt
            c_pt = d_pt
            fc = fd
            d_pt = lo + gr * (hi - lo)
            fd = g_val(d_pt)
        else:
            hi = d_pt
            d_pt = c_pt
            fd = fc
            c_pt = hi - gr * (hi - lo)
            fc = g_val(c_pt)
    al_star = 0.5 * (lo + hi)

    # First check exact kink point alpha = 1 - a = mu_q if peak sits on the a + alpha = 1 kink
    if abs(al_star - float(mu_q)) < 1e-2:
        for u1 in (False, True):
            if _check_1d_pair_f(fe, a_q, tau_q, u_q, mu_q, mu_q, u1, u1, margin=5e-9):
                return {
                    "mu": mu_q, "tau": tau_q, "uBound": u_q, "kind": "twoPt",
                    "a": a_q, "al": mu_q, "ah": mu_q, "useSbL": u1, "useSbH": u1,
                }

    # Try progressively finer dyadic brackets `(al_q, ah_q)` around `al_star`
    for den, half_steps in [
        (4096, 1), (8192, 1), (16384, 1), (32768, 1),
        (65536, 1), (131072, 1), (262144, 1), (524288, 1), (1048576, 1), (4194304, 1),
    ]:
        al_q = _snap_open01(al_star - half_steps / den, den, "floor")
        ah_q = _snap_open01(al_star + half_steps / den, den, "ceil")
        if al_q > ah_q:
            al_q = ah_q
        sb_l, _, _, _ = fe.eval_1d_best(a, float(al_q), x)
        sb_h, _, _, _ = fe.eval_1d_best(a, float(ah_q), x)
        combos = [(sb_l, sb_h)] + [(b1, b2) for b1 in (False, True) for b2 in (False, True) if (b1, b2) != (sb_l, sb_h)]
        for u1, u2 in combos:
            if _check_1d_pair_f(fe, a_q, tau_q, u_q, al_q, ah_q, u1, u2, margin=5e-9):
                return {
                    "mu": mu_q, "tau": tau_q, "uBound": u_q, "kind": "twoPt",
                    "a": a_q, "al": al_q, "ah": ah_q, "useSbL": u1, "useSbH": u2,
                }
        # Also try single-point bracket if peak is near 0 or 1 or kink
        am_q = _snap_open01(al_star, den, "floor")
        sb_m, _, _, _ = fe.eval_1d_best(a, float(am_q), x)
        for u1 in (sb_m, not sb_m):
            if _check_1d_pair_f(fe, a_q, tau_q, u_q, am_q, am_q, u1, u1, margin=5e-9):
                return {
                    "mu": mu_q, "tau": tau_q, "uBound": u_q, "kind": "twoPt",
                    "a": a_q, "al": am_q, "ah": am_q, "useSbL": u1, "useSbH": u1,
                }

    # Final looser-margin pass (down to 1e-10)
    for den in (1048576, 4194304, 16777216):
        al_q = _snap_open01(al_star - 1.0 / den, den, "floor")
        ah_q = _snap_open01(al_star + 1.0 / den, den, "ceil")
        for u1 in (False, True):
            for u2 in (False, True):
                if _check_1d_pair_f(fe, a_q, tau_q, u_q, al_q, ah_q, u1, u2, margin=5e-10):
                    return {
                        "mu": mu_q, "tau": tau_q, "uBound": u_q, "kind": "twoPt",
                        "a": a_q, "al": al_q, "ah": ah_q, "useSbL": u1, "useSbH": u2,
                    }
    raise RuntimeError(f"Failed to synthesize EllU1DCert for mu={mu_q}, tau={tau_q}, u={u_q}, al*={al_star}")


def _eval_corner_f(fe: FastEllFloat, a_q: Q, al_q: Q, use_sb: bool, pad: float = 2e-7) -> tuple[float, float, float, float, float]:
    a, al = float(a_q), float(al_q)
    x, y = fe.ppf(a_q), fe.ppf(al_q)
    if use_sb:
        p, ga, gb = fe.eval_sb(a, al, x, y)
        return (p - pad, ga - pad, gb - pad, ga + pad, gb + pad)
    p, gaR, gbR, gaL, gbL = fe.eval_hat(a, al, x, y)
    # Exact rational kink correction
    s_q = a_q + al_q
    c0_f = fe.c0
    kR_f = c0_f if a + al >= 1.0 - 1e-15 else 0.0
    kL_f = c0_f if a + al > 1.0 + 1e-15 else 0.0
    gaR = gaR - kR_f + (c0_f if s_q >= 1 else 0.0)
    gbR = gbR - kR_f + (c0_f if s_q >= 1 else 0.0)
    gaL = gaL - kL_f + (c0_f if s_q > 1 else 0.0)
    gbL = gbL - kL_f + (c0_f if s_q > 1 else 0.0)
    return (p - pad, gaR - pad, gbR - pad, gaL + pad, gbL + pad)


def _best_piece_f(fe: FastEllFloat, a_q: Q, al_q: Q) -> bool:
    a, al = float(a_q), float(al_q)
    x, y = fe.ppf(a_q), fe.ppf(al_q)
    ph = fe.eval_hat(a, al, x, y)[0]
    ps = fe.eval_sb(a, al, x, y)[0]
    return ps > ph


def _planeL_corners(omt_half: float, wa: float, wb: float, hdb: float, daw: float, aL: float, aH: float,
                    c1: tuple[float, ...], c2: tuple[float, ...]) -> tuple[float, float, float, float]:
    p1, ga1, gb1, _, _ = c1
    p2, ga2, gb2, _, _ = c2
    tL, tH = omt_half * aL, omt_half * aH
    v00 = tL - (wa * p1 + wb * (p2 + ga2 * hdb))
    v10 = tL - (wa * (p1 + ga1 * hdb) + wb * p2)
    v01 = tH - (wa * (p1 + gb1 * daw) + wb * (p2 + ga2 * hdb + gb2 * daw))
    v11 = tH - (wa * (p1 + ga1 * hdb + gb1 * daw) + wb * (p2 + gb2 * daw))
    return (v00, v10, v01, v11)


def _planeH_corners(omt_half: float, wa: float, wb: float, hdb: float, daw: float, aL: float, aH: float,
                    c1: tuple[float, ...], c2: tuple[float, ...]) -> tuple[float, float, float, float]:
    p1, _, _, ga1, gb1 = c1
    p2, _, _, ga2, gb2 = c2
    tL, tH = omt_half * aL, omt_half * aH
    u00 = tL - (wa * (p1 - ga1 * hdb - gb1 * daw) + wb * (p2 - gb2 * daw))
    u10 = tL - (wa * (p1 - gb1 * daw) + wb * (p2 - ga2 * hdb - gb2 * daw))
    u01 = tH - (wa * (p1 - ga1 * hdb) + wb * p2)
    u11 = tH - (wa * p1 + wb * (p2 - ga2 * hdb))
    return (u00, u10, u01, u11)


def _best_lam_q(vs: tuple[float, ...], us: tuple[float, ...]) -> tuple[Q, float]:
    """Find `lam in [0, 1]` (snapped to `/1024`) minimizing `max_i ((1-lam)*v_i + lam*u_i)`."""
    cands = [0.0, 1.0]
    for i in range(4):
        for j in range(i + 1, 4):
            num = vs[i] - vs[j]
            den = (us[j] - vs[j]) - (us[i] - vs[i])
            if abs(den) > 1e-18:
                t = num / den
                if 0.0 < t < 1.0:
                    cands.append(t)
    best_t, best_val = 0.0, max(vs)
    for t in cands:
        val = max((1.0 - t) * v + t * u for v, u in zip(vs, us))
        if val < best_val:
            best_val = val
            best_t = t
    lq = Q(max(0, min(1024, int(round(best_t * 1024)))), 1024)
    lf = float(lq)
    lval = max((1.0 - lf) * v + lf * u for v, u in zip(vs, us))
    return lq, lval


def _branch_max_exact(fe: FastEllFloat, wa: float, wb: float, omt_half: float, b0: float, b1: float) -> tuple[float, float, float]:
    """Return `(max_val, al_lo_peak, al_hi_peak)` of `G(beta, alpha)` on `[b0, b1] x [0, 1]`."""
    best_val = -1e9
    als = []
    n_b = 5 if b1 > b0 else 1
    for i in range(n_b):
        beta = b0 + (b1 - b0) * (i / max(1, n_b - 1)) if n_b > 1 else b0
        mp = 0.5 * (1.0 + beta)
        mm = 0.5 * (1.0 - beta)
        x_p = _norm_ppf_f(mp)
        x_m = _norm_ppf_f(mm)
        lo, hi = 1e-9, 1.0 - 1e-9
        gr = 0.5 * (math.sqrt(5.0) - 1.0)
        c_pt = hi - gr * (hi - lo)
        d_pt = lo + gr * (hi - lo)

        def gv(al: float) -> float:
            _, p1, _, _ = fe.eval_1d_best(mp, al, x_p)
            _, p2, _, _ = fe.eval_1d_best(mm, al, x_m)
            return omt_half * al - wa * p1 - wb * p2

        fc, fd = gv(c_pt), gv(d_pt)
        for _ in range(44):
            if fc < fd:
                lo, c_pt, fc = c_pt, d_pt, fd
                d_pt = lo + gr * (hi - lo)
                fd = gv(d_pt)
            else:
                hi, d_pt, fd = d_pt, c_pt, fc
                c_pt = hi - gr * (hi - lo)
                fc = gv(c_pt)
        al_s = 0.5 * (lo + hi)
        v_s = gv(al_s)
        als.append(al_s)
        if v_s > best_val:
            best_val = v_s
    return best_val, min(als), max(als)


def _solve_ub1_branch(fe: FastEllFloat, wa: float, wb: float, tau_q: Q, bLo: Q, bHi: Q, M_q: Q, m_ex: float = 0.0) -> list[dict[str, Any]]:
    """Build a compact list of `Ub1Strip` dicts certifying `U_branch wa wb <= M_q` on `[bLo, bHi]`."""
    omt_half = 0.5 * (1.0 - float(tau_q))
    avail = max(0.0, float(M_q) - m_ex)
    c_pad = min(2e-7, 0.15 * avail) if avail > 0 else 1e-10
    M_lim = float(M_q) - min(2e-7, 0.25 * avail) if avail > 0 else float(M_q) - 5e-9

    def try_strip(b0: Q, b1: Q, max_depth: int = 12) -> list[dict[str, Any]] | None:
        mp0 = (Q(1) + b0) / 2
        mp1 = (Q(1) + b1) / 2
        mm0 = (Q(1) - b1) / 2
        mm1 = (Q(1) - b0) / 2
        hdb = 0.5 * float(b1 - b0)
        _, al_min, al_max = _branch_max_exact(fe, wa, wb, omt_half, float(b0), float(b1))

        # Initial 3-interval partition `[0, al1], [al1, al2], [al2, 1]`
        den0 = 4096
        al1 = _snap_open01(max(1e-4, al_min - 0.015), den0, "floor")
        al2 = _snap_open01(min(1.0 - 1e-4, al_max + 0.015), den0, "ceil")
        if al1 >= al2:
            al1 = _snap_open01(max(1e-5, al_min - 1.0 / 16384), 16384, "floor")
            al2 = _snap_open01(min(1.0 - 1e-5, al_max + 1.0 / 16384), 16384, "ceil")

        corner_cache: dict[tuple[Q, Q, bool], tuple[float, ...]] = {}
        def get_c(aq: Q, alq: Q, sb: bool):
            k = (aq, alq, sb)
            v = corner_cache.get(k)
            if v is None:
                v = _eval_corner_f(fe, aq, alq, sb, pad=c_pad)
                corner_cache[k] = v
            return v

        def cert_rect(aL: Q, aH: Q, depth: int) -> list[dict[str, Any]] | None:
            daw = float(aH - aL)
            aLf, aHf = float(aL), float(aH)
            # 1. Try onlyH if aH < 1 (mandatory when aL == 0)
            if aH < 1:
                sb1H = _best_piece_f(fe, mp1, aH)
                sb2H = _best_piece_f(fe, mm1, aH)
                us = _planeH_corners(omt_half, wa, wb, hdb, daw, aLf, aHf, get_c(mp1, aH, sb1H), get_c(mm1, aH, sb2H))
                if max(us) <= M_lim:
                    return [{"aLo": aL, "aHi": aH, "rule": "onlyH", "sb1H": sb1H, "sb2H": sb2H}]
                if aL == 0:
                    # Try all 4 piece combos if boundary
                    for s1 in (False, True):
                        for s2 in (False, True):
                            if (s1, s2) == (sb1H, sb2H):
                                continue
                            us2 = _planeH_corners(omt_half, wa, wb, hdb, daw, aLf, aHf, get_c(mp1, aH, s1), get_c(mm1, aH, s2))
                            if max(us2) <= M_lim:
                                return [{"aLo": aL, "aHi": aH, "rule": "onlyH", "sb1H": s1, "sb2H": s2}]
            # 2. Try onlyL if aL > 0 (mandatory when aH == 1)
            if aL > 0:
                sb1L = _best_piece_f(fe, mp0, aL)
                sb2L = _best_piece_f(fe, mm0, aL)
                vs = _planeL_corners(omt_half, wa, wb, hdb, daw, aLf, aHf, get_c(mp0, aL, sb1L), get_c(mm0, aL, sb2L))
                if max(vs) <= M_lim:
                    return [{"aLo": aL, "aHi": aH, "rule": "onlyL", "sb1L": sb1L, "sb2L": sb2L}]
                if aH == 1:
                    for s1 in (False, True):
                        for s2 in (False, True):
                            if (s1, s2) == (sb1L, sb2L):
                                continue
                            vs2 = _planeL_corners(omt_half, wa, wb, hdb, daw, aLf, aHf, get_c(mp0, aL, s1), get_c(mm0, aL, s2))
                            if max(vs2) <= M_lim:
                                return [{"aLo": aL, "aHi": aH, "rule": "onlyL", "sb1L": s1, "sb2L": s2}]
            # 3. Try comb if interior `0 < aL < aH < 1`
            if aL > 0 and aH < 1:
                lam_q, lval = _best_lam_q(vs, us)
                if lval <= M_lim:
                    return [{"aLo": aL, "aHi": aH, "rule": "comb", "lam": lam_q,
                             "sb1L": sb1L, "sb2L": sb2L, "sb1H": sb1H, "sb2H": sb2H}]
                # Try alternative piece combos near phi_hat / phi_sb crossing
                for s1L in (sb1L, not sb1L):
                    for s2L in (sb2L, not sb2L):
                        vs_c = _planeL_corners(omt_half, wa, wb, hdb, daw, aLf, aHf, get_c(mp0, aL, s1L), get_c(mm0, aL, s2L))
                        for s1H in (sb1H, not sb1H):
                            for s2H in (sb2H, not sb2H):
                                us_c = _planeH_corners(omt_half, wa, wb, hdb, daw, aLf, aHf, get_c(mp1, aH, s1H), get_c(mm1, aH, s2H))
                                lq2, lv2 = _best_lam_q(vs_c, us_c)
                                if lv2 <= M_lim:
                                    return [{"aLo": aL, "aHi": aH, "rule": "comb", "lam": lq2,
                                             "sb1L": s1L, "sb2L": s2L, "sb1H": s1H, "sb2H": s2H}]

            if depth >= max_depth:
                return None
            # Split `alpha` in half!
            aM = (aL + aH) / 2
            left = cert_rect(aL, aM, depth + 1)
            if left is None:
                return None
            right = cert_rect(aM, aH, depth + 1)
            if right is None:
                return None
            return left + right

        rects: list[dict[str, Any]] = []
        for lo_r, hi_r in [(Q(0), al1), (al1, al2), (al2, Q(1))]:
            if lo_r < hi_r:
                sub = cert_rect(lo_r, hi_r, 0)
                if sub is None:
                    return None
                rects.extend(sub)
        return [{"b0": b0, "b1": b1, "mp0": mp0, "mp1": mp1, "mm0": mm0, "mm1": mm1, "rects": rects}]

    # Adaptive beta splitting if a single beta strip needs too many alpha splits
    def solve_beta(b0: Q, b1: Q, b_depth: int) -> list[dict[str, Any]]:
        res = try_strip(b0, b1, max_depth=5 if b_depth < 4 else 12)
        if res is not None and (b_depth >= 4 or len(res[0]["rects"]) <= 12):
            return res
        if b0 == b1 or b_depth >= 6:
            res2 = try_strip(b0, b1, max_depth=14)
            if res2 is not None:
                return res2
            raise RuntimeError(f"Failed Ub1 branch on [{b0}, {b1}], tau={tau_q}, M={M_q}")
        bm = (b0 + b1) / 2
        return solve_beta(b0, bm, b_depth + 1) + solve_beta(bm, b1, b_depth + 1)

    return solve_beta(bLo, bHi, 0)


def build_ub1_cert(fe: FastEllFloat, bLo: Q, bHi: Q, tau_q: Q, u_q: Q) -> dict[str, Any]:
    """Synthesize a 2-branch `EllUb1Cert` witnessing `U_b1 sp.r (ellPhiTilde sp) tau beta <= u` on `[bLo, bHi]`."""
    r = fe.r
    wM, wP = 0.25 * (1.0 - r), 0.25 * (1.0 + r)
    omt_half = 0.5 * (1.0 - float(tau_q))
    m1_ex, _, _ = _branch_max_exact(fe, wM, wP, omt_half, float(bLo), float(bHi))
    m2_ex, _, _ = _branch_max_exact(fe, wP, wM, omt_half, float(bLo), float(bHi))
    slack = float(u_q) - (m1_ex + m2_ex)
    if slack <= 0:
        raise RuntimeError(f"Non-positive Ub1 slack={slack} for b=[{bLo},{bHi}], tau={tau_q}, u={u_q}")
    m1_target = m1_ex + 0.5 * slack
    # Snap m1 to a clean exact rational with m2 = u_q - m1!
    m1_q = Q(int(round(m1_target * (1 << 28))), 1 << 28)
    m2_q = u_q - m1_q
    if float(m1_q) <= m1_ex or float(m2_q) <= m2_ex:
        m1_q = Q(int(round(m1_target * (1 << 34))), 1 << 34)
        m2_q = u_q - m1_q
    br1 = _solve_ub1_branch(fe, wM, wP, tau_q, bLo, bHi, m1_q, m_ex=m1_ex)
    br2 = _solve_ub1_branch(fe, wP, wM, tau_q, bLo, bHi, m2_q, m_ex=m2_ex)
    return {
        "bLo": bLo, "bHi": bHi, "tau": tau_q, "uBound": u_q,
        "m1": m1_q, "m2": m2_q, "branch1": br1, "branch2": br2,
    }


def _extract_slab_lorenz(sl: dict[str, Any]) -> tuple[dict[tuple[str, Q, Q], Q], dict[tuple[str, Q, Q, Q], Q], dict[str, int]]:
    """Extract all unique 1D `(anc_tag, mu, tau) -> min_rhs` and 2D `(anc_tag, bLo, bHi, tau) -> min_rhs` cuts."""
    u1d_map: dict[tuple[str, Q, Q], Q] = {}
    ub1_map: dict[tuple[str, Q, Q, Q], Q] = {}
    rhs_cache: dict[tuple[str, str, Q, Q, Q], Q] = {}
    stats = {"leaves": 0, "std_leaves": 0, "smooth_leaves": 0, "f_plain": 0, "f_b1": 0}

    def walk(nd: dict[str, Any]) -> None:
        st = nd.get("status")
        if st == "split":
            for ch in nd["children"]:
                walk(ch)
            return
        if st != "certified":
            return
        cert = nd["cert"]
        cuts = cert.get("lorenz", [])
        if not cuts:
            return
        active = [u for u in cuts if Q(u["w"]) != 0]
        if not active:
            return
        stats["leaves"] += 1
        if cert.get("exp_y") or cert.get("erf_lin"):
            stats["smooth_leaves"] += 1
        else:
            stats["std_leaves"] += 1
        anchor = cert["anchor"]
        cpath = anchor["cert"]
        anc_tag = Path(cpath).stem.replace("phi_ell_cert_", "")
        bLo, bHi = Q(nd["B"][0]), Q(nd["B"][1])
        for u in active:
            ch = u["ch"]
            tau = Q(u["tau"])
            rk = (cpath, ch, tau, bLo, bHi)
            rhs = rhs_cache.get(rk)
            if rhs is None:
                rhs = EQ9.lorenz_rhs_arb(anchor, ch, tau, bLo, bHi)
                rhs_cache[rk] = rhs
            if ch == "f":
                up = EQ9.certify_U_ell_cached(cpath, str(tau), "1/2", "1/2")
                if rhs < up:
                    stats["f_b1"] += 1
                    bk = (anc_tag, bLo, bHi, tau)
                    if bk not in ub1_map or rhs < ub1_map[bk]:
                        ub1_map[bk] = rhs
                else:
                    stats["f_plain"] += 1
                    uk = (anc_tag, Q(1, 2), tau)
                    if uk not in u1d_map or rhs < u1d_map[uk]:
                        u1d_map[uk] = rhs
            else:
                if ch == "b":
                    mu = bHi
                elif ch == "1-b":
                    mu = Q(1) - bLo
                elif ch == "u":
                    mu = (Q(1) - bLo) / 2
                elif ch == "v":
                    mu = (Q(1) + bHi) / 2
                else:
                    raise ValueError(f"Unknown channel {ch}")
                uk = (anc_tag, mu, tau)
                if uk not in u1d_map or rhs < u1d_map[uk]:
                    u1d_map[uk] = rhs

    for root in sl["roots"]:
        walk(root["tree"])
    return u1d_map, ub1_map, stats


def _anchor_spec_mod(anc_tag: str) -> tuple[str, str]:
    Tag = "Ell" + anc_tag[0].upper() + anc_tag[1:] + "Hess"
    if anc_tag == "r0637":
        return f"YuQ9.Ell.{Tag}Spec", f"{Tag}_spec"
    return f"YuQ9.Ell.Hess.{Tag}Spec", f"{Tag}_spec"


def _emit_u1d_shard(
    slab_k: int, shard_idx: int, anc_tag: str, certs: list[dict[str, Any]],
    ppf_b48_cache: dict[Q, tuple[int, int]],
    nR0: int = 16, nSb: int = 16, nEx: int = 4,
) -> tuple[str, str, int]:
    """Emit `YuQ9/Interior/Slab{K:02d}EllU1D{shard_idx:02d}.lean` (pure `Init`, `decide +kernel`)."""
    sp, rsb_q = _ANCHOR_SPECS[anc_tag]
    spec_mod, spec_name = _anchor_spec_mod(anc_tag)
    mod_short = f"Slab{slab_k:02d}EllU1D{shard_idx:02d}"
    out_path = ROOT / "YuQ9" / "Interior" / f"{mod_short}.lean"

    # Collect unique interior QPairs needed for ppfTbl in this shard
    pts: set[Q] = set()
    for c in certs:
        if c["kind"] == "twoPt":
            pts.add(c["a"])
            pts.add(c["al"])
            pts.add(c["ah"])
    sorted_pts = sorted(pts)
    pt_idx = {q: i for i, q in enumerate(sorted_pts)}
    for q in sorted_pts:
        if q not in ppf_b48_cache:
            ppf_b48_cache[q] = b48_ppf(q)

    th0B = b48_arcsin_q(sp["r0_q"])
    thSbB = b48_arcsin_q(rsb_q)
    fe_dummy: dict[str, float] = {}

    lines = [
        "import YuQ9.Interior.EllAnchorEval",
        f"import {spec_mod}",
        "",
        f"/-! Pure-`Init` 48-bit + GL3 1D Elliptic-Cone Lorenz shard `{mod_short}` (`{anc_tag}`, `{len(certs)}` certs). -/",
        "",
        "set_option autoImplicit false",
        "",
        f"namespace YuQ9.Interior.{mod_short}",
        "",
        "open YuQ9.Ell YuQ9.Interior.EllAnchor YuQ9.Interior.LorenzAdapter",
        "",
        f"def th0B : B48 := {fmt_b48(*th0B)}",
        f"def thSbB : B48 := {fmt_b48(*thSbB)}",
        f"def nR0 : Nat := {nR0}",
        f"def nSb : Nat := {nSb}",
        "",
        "def ppfTbl : Array (QPair × B48) := #[",
    ]
    for i, q in enumerate(sorted_pts):
        comma = "," if i + 1 < len(sorted_pts) else ""
        lines.append(f"  ({fmt_qpair(q)}, {fmt_b48(*ppf_b48_cache[q])}){comma}")
    lines.append("]\n")

    lines.append(f"private def ctx : EllLorCtx48 := mkEllLorCtx48 {spec_name} th0B thSbB nR0 nSb ppfTbl\n")
    lines.extend([
        "private theorem shard_of_hdr_all {α : Type} {b : Bool} {p : α → Bool} {xs : List α}",
        "    (hb : b = true) (hx : xs.all p = true) :",
        "    (if !b then false else xs.all p) = true := by",
        "  rw [hb]; exact hx",
        "",
        "private theorem all_append_ok {α : Type} {f : α → Bool} {a b : List α}",
        "    (ha : a.all f = true) (hb : b.all f = true) : (a ++ b).all f = true := by",
        "  rw [List.all_append, ha, hb]; rfl",
        "",
        "private theorem hdr_ok :",
        f"    checkEllLorCtx48Header {spec_name} th0B thSbB ppfTbl = true := by",
        "  decide +kernel",
        "",
    ])

    sub_sz = 10
    sub_names: list[str] = []
    for ci, off in enumerate(range(0, max(1, len(certs)), sub_sz)):
        sub = certs[off : off + sub_sz]
        cname = f"certs_{ci}"
        sub_names.append(cname)
        lines.append(f"private def {cname} : List EllU1DCert := [")
        for i, c in enumerate(sub):
            comma = "," if i + 1 < len(sub) else ""
            if c["kind"] == "trivZero":
                k_str = ".trivZero"
            elif c["kind"] == "trivOne":
                k_str = ".trivOne"
            else:
                a_q, al_q, ah_q = c["a"], c["al"], c["ah"]
                ia, iL, iH = pt_idx[a_q], pt_idx[al_q], pt_idx[ah_q]
                if c["useSbL"]:
                    th1L_s = "B48.zero"
                    nExL = 0
                else:
                    th1L = b48_arcsin_rho(fe_dummy, a_q, al_q, ppf_b48_cache[a_q], ppf_b48_cache[al_q], sp)
                    th1L_s = fmt_b48(*th1L)
                    nExL = nEx
                if c["useSbH"]:
                    th1H_s = "B48.zero"
                    nExH = 0
                else:
                    th1H = b48_arcsin_rho(fe_dummy, a_q, ah_q, ppf_b48_cache[a_q], ppf_b48_cache[ah_q], sp)
                    th1H_s = fmt_b48(*th1H)
                    nExH = nEx
                wL_s = f"⟨{fmt_qpair(al_q)}, {iL}, {'true' if c['useSbL'] else 'false'}, {th1L_s}, {nExL}⟩"
                wH_s = f"⟨{fmt_qpair(ah_q)}, {iH}, {'true' if c['useSbH'] else 'false'}, {th1H_s}, {nExH}⟩"
                k_str = f".twoPt {ia} {wL_s} {wH_s}"
            lines.append(f"  ⟨{fmt_qpair(c['mu'])}, {fmt_qpair(c['tau'])}, {fmt_qpair(c['uBound'])}, {k_str}⟩{comma}")
        lines.append("]")
        lines.append(f"private theorem ok_{ci} : {cname}.all (checkEllU1DCert ctx) = true := by decide +kernel\n")

    def _build_append_expr(names: list[str]) -> str:
        e = names[-1]
        for nm in reversed(names[:-1]):
            e = f"{nm} ++ ({e})"
        return e

    def _build_append_pf(n: int) -> str:
        e = f"ok_{n - 1}"
        for idx in reversed(range(n - 1)):
            e = f"all_append_ok ok_{idx} ({e})"
        return e

    lines.append(f"def certs : List EllU1DCert := {_build_append_expr(sub_names)}\n")
    lines.append(f"def summaries : List U1DSummary := certs.map (ellU1DCertToSummary {spec_name}.r)\n")
    lines.append("theorem certs_ok :")
    lines.append(f"    checkEllU1DShard {spec_name} th0B thSbB nR0 nSb ppfTbl certs = true :=")
    lines.append(f"  shard_of_hdr_all hdr_ok ({_build_append_pf(len(sub_names))})")
    lines.append(f"\nend YuQ9.Interior.{mod_short}\n")

    out_path.write_text("\n".join(lines))
    return mod_short, anc_tag, len(certs)


def _emit_ub1_shard(
    slab_k: int, shard_idx: int, anc_tag: str, certs: list[dict[str, Any]],
    ppf_b48_cache: dict[Q, tuple[int, int]],
    nR0: int = 20, nSb: int = 20, nEx: int = 6,
) -> tuple[str, str, int]:
    """Emit `YuQ9/Interior/Slab{K:02d}EllUb1{shard_idx:02d}.lean` (pure `Init`, `decide +kernel`)."""
    sp, rsb_q = _ANCHOR_SPECS[anc_tag]
    spec_mod, spec_name = _anchor_spec_mod(anc_tag)
    mod_short = f"Slab{slab_k:02d}EllUb1{shard_idx:02d}"
    out_path = ROOT / "YuQ9" / "Interior" / f"{mod_short}.lean"

    pts: set[Q] = set()
    for c in certs:
        for br in (c["branch1"], c["branch2"]):
            for st in br:
                pts.update([st["mp0"], st["mp1"], st["mm0"], st["mm1"]])
                for rc in st["rects"]:
                    if 0 < rc["aLo"] < 1:
                        pts.add(rc["aLo"])
                    if 0 < rc["aHi"] < 1:
                        pts.add(rc["aHi"])
    sorted_pts = sorted(pts)
    pt_idx = {q: i for i, q in enumerate(sorted_pts)}
    for q in sorted_pts:
        if q not in ppf_b48_cache:
            ppf_b48_cache[q] = b48_ppf(q)

    th0B = b48_arcsin_q(sp["r0_q"])
    thSbB = b48_arcsin_q(rsb_q)
    th1_cache: dict[tuple[Q, Q], tuple[int, int]] = {}

    def fmt_wit(a_q: Q, al_q: Q, use_sb: bool) -> str:
        if use_sb:
            return "⟨true, B48.zero, 0⟩"
        k = (a_q, al_q)
        th1 = th1_cache.get(k)
        if th1 is None:
            th1 = b48_arcsin_rho({}, a_q, al_q, ppf_b48_cache[a_q], ppf_b48_cache[al_q], sp)
            th1_cache[k] = th1
        return f"⟨false, {fmt_b48(*th1)}, {nEx}⟩"

    def fmt_branch(br: list[dict[str, Any]]) -> str:
        st_strs = []
        for st in br:
            mp0, mp1, mm0, mm1 = st["mp0"], st["mp1"], st["mm0"], st["mm1"]
            r_strs = []
            for rc in st["rects"]:
                aL, aH = rc["aLo"], rc["aHi"]
                iL = pt_idx[aL] if 0 < aL < 1 else 0
                iH = pt_idx[aH] if 0 < aH < 1 else 0
                if rc["rule"] == "onlyH":
                    rule_s = f".onlyH {fmt_wit(mp1, aH, rc['sb1H'])} {fmt_wit(mm1, aH, rc['sb2H'])}"
                elif rc["rule"] == "onlyL":
                    rule_s = f".onlyL {fmt_wit(mp0, aL, rc['sb1L'])} {fmt_wit(mm0, aL, rc['sb2L'])}"
                else:
                    rule_s = (
                        f".comb {fmt_qpair(rc['lam'])} "
                        f"{fmt_wit(mp0, aL, rc['sb1L'])} {fmt_wit(mm0, aL, rc['sb2L'])} "
                        f"{fmt_wit(mp1, aH, rc['sb1H'])} {fmt_wit(mm1, aH, rc['sb2H'])}"
                    )
                r_strs.append(f"⟨{fmt_qpair(aL)}, {fmt_qpair(aH)}, {iL}, {iH}, {rule_s}⟩")
            st_strs.append(
                f"⟨{fmt_qpair(st['b0'])}, {fmt_qpair(st['b1'])}, "
                f"{pt_idx[mp0]}, {pt_idx[mp1]}, {pt_idx[mm0]}, {pt_idx[mm1]}, [{', '.join(r_strs)}]⟩"
            )
        return "[" + ", ".join(st_strs) + "]"

    lines = [
        "import YuQ9.Interior.EllAnchorEval",
        f"import {spec_mod}",
        "",
        f"/-! Pure-`Init` 48-bit + GL3 2D `U_b1` Elliptic-Cone Lorenz shard `{mod_short}` (`{anc_tag}`, `{len(certs)}` certs). -/",
        "",
        "set_option autoImplicit false",
        "",
        f"namespace YuQ9.Interior.{mod_short}",
        "",
        "open YuQ9.Ell YuQ9.Interior.EllAnchor",
        "",
        f"def th0B : B48 := {fmt_b48(*th0B)}",
        f"def thSbB : B48 := {fmt_b48(*thSbB)}",
        f"def nR0 : Nat := {nR0}",
        f"def nSb : Nat := {nSb}",
        "",
        "def ppfTbl : Array (QPair × B48) := #[",
    ]
    for i, q in enumerate(sorted_pts):
        comma = "," if i + 1 < len(sorted_pts) else ""
        lines.append(f"  ({fmt_qpair(q)}, {fmt_b48(*ppf_b48_cache[q])}){comma}")
    lines.append("]\n")

    lines.append(f"private def ctx : EllLorCtx48 := mkEllLorCtx48 {spec_name} th0B thSbB nR0 nSb ppfTbl\n")
    lines.extend([
        "private theorem shard_of_hdr_all {α : Type} {b : Bool} {p : α → Bool} {xs : List α}",
        "    (hb : b = true) (hx : xs.all p = true) :",
        "    (if !b then false else xs.all p) = true := by",
        "  rw [hb]; exact hx",
        "",
        "private theorem all_append_ok {α : Type} {f : α → Bool} {a b : List α}",
        "    (ha : a.all f = true) (hb : b.all f = true) : (a ++ b).all f = true := by",
        "  rw [List.all_append, ha, hb]; rfl",
        "",
        "private theorem hdr_ok :",
        f"    checkEllLorCtx48Header {spec_name} th0B thSbB ppfTbl = true := by",
        "  decide +kernel",
        "",
    ])

    sub_sz = 4
    sub_names: list[str] = []
    for ci, off in enumerate(range(0, max(1, len(certs)), sub_sz)):
        sub = certs[off : off + sub_sz]
        cname = f"certs_{ci}"
        sub_names.append(cname)
        lines.append(f"private def {cname} : List EllUb1Cert := [")
        for i, c in enumerate(sub):
            comma = "," if i + 1 < len(sub) else ""
            lines.append(
                f"  ⟨{fmt_qpair(c['bLo'])}, {fmt_qpair(c['bHi'])}, {fmt_qpair(c['tau'])}, "
                f"{fmt_qpair(c['uBound'])}, {fmt_qpair(c['m1'])}, {fmt_qpair(c['m2'])}, "
                f"{fmt_branch(c['branch1'])}, {fmt_branch(c['branch2'])}⟩{comma}"
            )
        lines.append("]")
        lines.append(f"private theorem ok_{ci} : {cname}.all (checkEllUb1Cert ctx) = true := by decide +kernel\n")

    def _build_append_expr(names: list[str]) -> str:
        e = names[-1]
        for nm in reversed(names[:-1]):
            e = f"{nm} ++ ({e})"
        return e

    def _build_append_pf(n: int) -> str:
        e = f"ok_{n - 1}"
        for idx in reversed(range(n - 1)):
            e = f"all_append_ok ok_{idx} ({e})"
        return e

    lines.append(f"def certs : List EllUb1Cert := {_build_append_expr(sub_names)}\n")
    lines.append(f"def summaries : List Ub1Summary := certs.map (ellUb1CertToSummary {spec_name}.r)\n")
    lines.append("theorem certs_ok :")
    lines.append(f"    checkEllUb1Shard {spec_name} th0B thSbB nR0 nSb ppfTbl certs = true :=")
    lines.append(f"  shard_of_hdr_all hdr_ok ({_build_append_pf(len(sub_names))})")
    lines.append(f"\nend YuQ9.Interior.{mod_short}\n")

    out_path.write_text("\n".join(lines))
    return mod_short, anc_tag, len(certs)


def emit_slab(
    slab_k: int, sl: dict[str, Any], u1d_chunk: int = 80, ub1_chunk: int = 20
) -> dict[str, Any]:
    t0 = time.perf_counter()
    u1d_map, ub1_map, stats = _extract_slab_lorenz(sl)

    # Sort globally by (tau, mu, anc_tag) so concatenated summaries are sorted for O(log N) bsearch!
    # Group by anc_tag for shards, then sort combined list in EllSummaries?
    # Better: sort WITHIN each anchor by (tau, mu), and since each slab has 1-2 anchors,
    # if 1 anchor: already globally sorted! If 2 anchors: split or sort in Lean/Python:
    # Even cleaner: sort ALL certs globally by (tau, mu) and emit shards per contiguous run of same anchor!
    # Wait: even simpler: emit `u1dArr : Array U1DSummary` sorted by `(tau, mu)` directly from sorted runs,
    # OR emit `u1dArr := (s0 ++ s1 ++ ...).toArray` where shards are ordered by `(tau, mu)` AND split whenever anc_tag changes?
    # Wait: on 2-anchor slabs (e.g. r05760 & r0580), two consecutive `(tau, mu)` entries can alternate anchors,
    # so `u1dArr` would have 2 sorted halves if we group by anchor!
    # EVEN CLEANER: in `EllAnchorEval.bsearchMatch`, we can search a single anchor's sorted `Array` OR
    # sort the merged list cleanly! Wait: for 1-anchor slabs (`03..11, 31`), grouping by anchor IS globally sorted!
    # For 2-anchor slabs (`12..30`), if we split `u1dArr` into `u1dList := (s0 ++ ...)` and check `u1dArr := (u1dList.mergeSort ...).toArray`
    # NO — we want `u1dArr` to be a tiny constant literal whose elements are proved `∈ s_i` by `rfl`!
    # Wait: if we just group by anchor (`anc_0` sorted by `(tau, mu)`, `anc_1` sorted by `(tau, mu)`), and
    # in `Slab{K}EllSummaries` define `u1dArr_0`, `u1dArr_1` (or for 1 anchor just `u1dArr`)?
    # Even simpler: `mergeSort` is NOT needed if we just interleave `s_0` (sorted) + `s_1` (sorted) and check
    # `u1dArr` is sorted? Wait: why not just pass `u1ds : Array U1DSummary` sorted globally by `(tau, mu)` and
    # prove `∀ x ∈ u1dArr.toList, x ∈ rawList` by `decide +kernel`?!
    # WAIT A SECOND!! CHECK THAT!!
    # `checkSubsetU1D (u1dArr.toList) (rawList)`? No, `rawList` has 2000 elems => 4M ops.
    # MUCH FASTER: for 2-anchor slabs (`12..30`), EVERY `Slab{K}` has AT MOST 2 anchors, AND notice
    # `r_anc0 < r_anc1`! In `EllSummaries.lean`, `u1dShards` are sorted by `(tau, mu)` within each anchor,
    # AND in `Slab{K}EllLorenz`, wait: for a 2-anchor slab, EVERY leaf with `rHi ≤ r_anc0` uses `anc0` and
    # EVERY leaf with `r_anc0 < rHi ≤ r_anc1` uses `anc1`!
    # Wait: even simpler! `List.merge` of two sorted lists has `x ∈ merge a b → x ∈ a ∨ x ∈ b` (`List.mem_merge` in Init!!)!
    # OH!! GENIUS!! For 1 anchor: `u1dArr := (s0 ++ s1 ++ ...).toArray` (already sorted!).
    # For 2 anchors: `u1dArr := (List.merge list0 list1 leU1D).toArray` (sorted, O(N) in kernel, AND `List.mem_merge` is 1 line!!)!
    fe_by_anc: dict[str, FastEllFloat] = {}
    for anc_tag in sorted(set(k[0] for k in u1d_map) | set(k[0] for k in ub1_map)):
        sp, rsb_q = _ANCHOR_SPECS[anc_tag]
        fe_by_anc[anc_tag] = FastEllFloat(sp, rsb_q)

    # Synthesize all 1D certs sorted by (anc_tag, tau, mu)
    u1d_by_anc: dict[str, list[dict[str, Any]]] = {}
    for (anc_tag, mu_q, tau_q) in sorted(u1d_map.keys(), key=lambda x: (x[0], x[2], x[1])):
        c = build_u1d_cert(fe_by_anc[anc_tag], mu_q, tau_q, u1d_map[(anc_tag, mu_q, tau_q)])
        u1d_by_anc.setdefault(anc_tag, []).append(c)

    # Synthesize all 2D Ub1 certs sorted by (anc_tag, tau, bLo, bHi)
    ub1_by_anc: dict[str, list[dict[str, Any]]] = {}
    for (anc_tag, bLo, bHi, tau_q) in sorted(ub1_map.keys(), key=lambda x: (x[0], x[3], x[1], x[2])):
        c = build_ub1_cert(fe_by_anc[anc_tag], bLo, bHi, tau_q, ub1_map[(anc_tag, bLo, bHi, tau_q)])
        ub1_by_anc.setdefault(anc_tag, []).append(c)

    t_synth = time.perf_counter() - t0
    ppf_cache: dict[Q, tuple[int, int]] = {}

    u1d_shards: list[tuple[str, str, int]] = []
    sidx = 0
    for anc_tag in sorted(u1d_by_anc.keys()):
        clist = u1d_by_anc[anc_tag]
        for off in range(0, len(clist), u1d_chunk):
            u1d_shards.append(_emit_u1d_shard(slab_k, sidx, anc_tag, clist[off : off + u1d_chunk], ppf_cache))
            sidx += 1

    ub1_shards: list[tuple[str, str, int]] = []
    bidx = 0
    for anc_tag in sorted(ub1_by_anc.keys()):
        clist = ub1_by_anc[anc_tag]
        for off in range(0, len(clist), ub1_chunk):
            ub1_shards.append(_emit_ub1_shard(slab_k, bidx, anc_tag, clist[off : off + ub1_chunk], ppf_cache))
            bidx += 1

    # Emit pure-Init `Slab{K:02d}EllSummaries.lean`
    has_smooth = (ROOT / "YuQ9" / "Interior" / f"Slab{slab_k:02d}DataSmoothAll.lean").exists()
    has_grid = (ROOT / "YuQ9" / "Interior" / f"Slab{slab_k:02d}DataGrid.lean").exists()
    anc_tags = sorted(set(a for _, a, _ in u1d_shards) | set(a for _, a, _ in ub1_shards))

    sum_mod = f"Slab{slab_k:02d}EllSummaries"
    slines = ["import YuQ9.Interior.EllAnchorEval"]
    if has_smooth:
        slines.append(f"import YuQ9.Interior.Slab{slab_k:02d}DataSmoothAll")
    if has_grid:
        slines.append(f"import YuQ9.Interior.Slab{slab_k:02d}DataGrid")
    for m, _, _ in u1d_shards:
        slines.append(f"import YuQ9.Interior.{m}")
    for m, _, _ in ub1_shards:
        slines.append(f"import YuQ9.Interior.{m}")

    slines.extend([
        "",
        f"/-! Pure-`Init` sorted summary arrays & pointwise Lorenz kernel checks for Slab{slab_k:02d}. -/",
        "",
        "set_option autoImplicit false",
        "",
        f"namespace YuQ9.Interior.{sum_mod}",
        "",
        "open YuQ9.Interior.EllAnchor YuQ9.Interior.LorenzAdapter",
        "",
        "def mergeListsFuel {α : Type} (le : α → α → Bool) : Nat → List α → List α → List α",
        "  | 0, xs, ys => xs ++ ys",
        "  | _ + 1, [], ys => ys",
        "  | _ + 1, xs, [] => xs",
        "  | n + 1, x :: xs, y :: ys =>",
        "    if le x y then x :: mergeListsFuel le n xs (y :: ys)",
        "    else y :: mergeListsFuel le n (x :: xs) ys",
        "",
        "theorem mem_mergeListsFuel {α : Type} (le : α → α → Bool) :",
        "    ∀ n xs ys (z : α), z ∈ mergeListsFuel le n xs ys → z ∈ xs ∨ z ∈ ys",
        "  | 0, _, _, _, h => List.mem_append.mp h",
        "  | _ + 1, [], _, _, h => Or.inr h",
        "  | _ + 1, _ :: _, [], _, h => Or.inl h",
        "  | n + 1, x :: xs, y :: ys, z, h => by",
        "    unfold mergeListsFuel at h",
        "    cases hle : le x y with",
        "    | true =>",
        "      rw [hle] at h; simp only [↓reduceIte] at h",
        "      cases h with",
        "      | head => exact Or.inl (List.Mem.head _)",
        "      | tail _ h' =>",
        "        exact (mem_mergeListsFuel le n xs (y :: ys) z h').elim",
        "          (fun hx => Or.inl (List.Mem.tail _ hx)) Or.inr",
        "    | false =>",
        "      rw [hle] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h",
        "      cases h with",
        "      | head => exact Or.inr (List.Mem.head _)",
        "      | tail _ h' =>",
        "        exact (mem_mergeListsFuel le n (x :: xs) ys z h').elim",
        "          Or.inl (fun hy => Or.inr (List.Mem.tail _ hy))",
        "",
        "private def leU1D (a b : U1DSummary) : Bool :=",
        "  decide (cmpU1DKey a.tau a.mu b ≤ 0)",
        "",
        "private def leUb1 (a b : Ub1Summary) : Bool :=",
        "  decide (cmpUb1Key a.tau a.bLo a.bHi b ≤ 0)",
        "",
    ])

    # Per-anchor concatenated lists (sorted within each anchor)
    u1d_anc_lists = []
    for a in anc_tags:
        ms = [m for m, aa, _ in u1d_shards if aa == a]
        if ms:
            expr = " ++ ".join(f"{m}.summaries" for m in ms)
            slines.append(f"def u1dList_{a} : List U1DSummary := {expr}")
            u1d_anc_lists.append(f"u1dList_{a}")
    if not u1d_anc_lists:
        slines.append("def u1dList : List U1DSummary := []")
    elif len(u1d_anc_lists) == 1:
        slines.append(f"def u1dList : List U1DSummary := {u1d_anc_lists[0]}")
    else:
        expr = u1d_anc_lists[0]
        for nm in u1d_anc_lists[1:]:
            expr = f"mergeListsFuel leU1D (({expr}).length + ({nm}).length) ({expr}) ({nm})"
        slines.append(f"def u1dList : List U1DSummary := {expr}")
    slines.append("def u1dArr : Array U1DSummary := u1dList.toArray\n")

    ub1_anc_lists = []
    for a in anc_tags:
        ms = [m for m, aa, _ in ub1_shards if aa == a]
        if ms:
            expr = " ++ ".join(f"{m}.summaries" for m in ms)
            slines.append(f"def ub1List_{a} : List Ub1Summary := {expr}")
            ub1_anc_lists.append(f"ub1List_{a}")
    if not ub1_anc_lists:
        slines.append("def ub1List : List Ub1Summary := []")
    elif len(ub1_anc_lists) == 1:
        slines.append(f"def ub1List : List Ub1Summary := {ub1_anc_lists[0]}")
    else:
        expr = ub1_anc_lists[0]
        for nm in ub1_anc_lists[1:]:
            expr = f"mergeListsFuel leUb1 (({expr}).length + ({nm}).length) ({expr}) ({nm})"
        slines.append(f"def ub1List : List Ub1Summary := {expr}")
    slines.append("def ub1Arr : Array Ub1Summary := ub1List.toArray\n")

    if has_smooth:
        slines.extend([
            "theorem smooth_lorenz_ok :",
            f"    checkSmoothShardsLorenzFull u1dArr ub1Arr Slab{slab_k:02d}Data.smoothShards = true := by",
            "  decide +kernel",
            "",
        ])
    if has_grid:
        slines.extend([
            "theorem std_lorenz_ok :",
            f"    checkShardsLorenzFull u1dArr ub1Arr Slab{slab_k:02d}Data.leafShards = true := by",
            "  decide +kernel",
            "",
        ])
    slines.append(f"end YuQ9.Interior.{sum_mod}\n")
    (ROOT / "YuQ9" / "Interior" / f"{sum_mod}.lean").write_text("\n".join(slines))

    # Emit `Slab{K:02d}EllLorenz.lean` (soundness lifting via `EllAnchorBridge`)
    lor_mod = f"Slab{slab_k:02d}EllLorenz"
    llines = [
        "import YuQ9.Interior.EllAnchorBridge",
        f"import YuQ9.Interior.{sum_mod}",
        "",
        f"/-!",
        f"# `YuQ9.Interior.{lor_mod}`: Exact Zero-Slack Elliptic-Cone Lorenz Discharge for Slab{slab_k:02d}",
        "",
        f"Certifies ALL `{len(u1d_map)}` 1D `U_Phi` cuts + `{len(ub1_map)}` 2D `U_{{b,1}}` cuts",
        f"across `{stats['leaves']}` Lorenz leaves (`{stats['std_leaves']}` std + `{stats['smooth_leaves']}` smooth)",
        f"against exact `phi_ell_cert` anchor(s) `{', '.join(anc_tags)}` (`0.0` slack!),",
        f"strictly parameterized on `EllAnchorTwoPtHyp`.",
        "",
        "ZERO `sorry`, ZERO `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.",
        "-/",
        "",
        "set_option autoImplicit false",
        "",
        f"namespace YuQ9.Interior",
        "",
        "open YuQ9.Cert.LeafPolyBridge (LorenzCutValid)",
        "open YuQ9.Interior.LorenzAdapter (U1DSummary U1DSummaryValid)",
        "open YuQ9.Interior.EllAnchor",
        "",
    ]

    hyp_params = " ".join(f"(hTP_{a} : EllAnchorTwoPtHyp .{a})" for a in anc_tags)

    def emit_list_mem_proof(prefix: str, shards: list[tuple[str, str, int]], valid_pred: str, lift_fn: str, list_name: str, anc_lists: list[str]) -> None:
        # Per-anchor helper lemmas
        for a in anc_tags:
            ms = [m for m, aa, _ in shards if aa == a]
            if not ms:
                continue
            llines.append(f"private theorem {prefix}_{a}_valid (hTP_{a} : EllAnchorTwoPtHyp .{a}) :")
            llines.append(f"    ∀ s ∈ {sum_mod}.{prefix}_{a}, {valid_pred} s := by")
            llines.append(f"  intro s hs; unfold {sum_mod}.{prefix}_{a} at hs")
            if len(ms) == 1:
                llines.append(f"  exact {lift_fn} .{a} hTP_{a} {ms[0]}.certs_ok s hs")
            else:
                llines.append("  simp only [List.mem_append] at hs")
                for m in reversed(ms[1:]):
                    llines.append(
                        f"  refine hs.elim ?_ (fun hR => {lift_fn} .{a} hTP_{a} {m}.certs_ok s hR); intro hs"
                    )
                llines.append(f"  exact {lift_fn} .{a} hTP_{a} {ms[0]}.certs_ok s hs")
            llines.append("")

        llines.append(f"theorem slab{slab_k:02d}_{list_name}_valid {hyp_params} :")
        llines.append(f"    ∀ s ∈ {sum_mod}.{list_name}.toList, {valid_pred} s := by")
        llines.append(f"  intro s hs; simp only [{sum_mod}.{list_name}, List.toList_toArray] at hs")
        if not anc_lists:
            llines.append(f"  simp [{sum_mod}.{prefix[:-4]}List] at hs")
        elif len(anc_lists) == 1:
            a0 = anc_lists[0].split("_", 1)[1]
            llines.append(f"  exact {prefix}_{a0}_valid hTP_{a0} s hs")
        else:
            # 2+ anchors merged via structural `mergeListsFuel`
            llines.append(f"  unfold {sum_mod}.{prefix[:-4]}List at hs")
            for nm in reversed(anc_lists[1:]):
                a_r = nm.split("_", 1)[1]
                llines.append(
                    f"  refine ({sum_mod}.mem_mergeListsFuel _ _ _ _ s hs).elim ?_ (fun hR => {prefix}_{a_r}_valid hTP_{a_r} s hR); intro hs"
                )
            a0 = anc_lists[0].split("_", 1)[1]
            llines.append(f"  exact {prefix}_{a0}_valid hTP_{a0} s hs")
        llines.append("")

    emit_list_mem_proof("u1dList", u1d_shards, "U1DSummaryValid", "u1dSummariesValid_of_ellAnchor", "u1dArr", u1d_anc_lists)
    emit_list_mem_proof("ub1List", ub1_shards, "Ub1SummaryValid", "ub1SummariesValid_of_ellAnchor", "ub1Arr", ub1_anc_lists)

    if has_smooth:
        llines.extend([
            f"/-- Exact zero-slack discharge of `Slab{slab_k:02d}SmoothLorenzHyp` (`{stats['smooth_leaves']}` smooth leaves) from `EllAnchorTwoPtHyp`. -/",
            f"theorem slab{slab_k:02d}_smoothLorenz_of_twoPt {hyp_params} :",
            f"    ∀ sh ∈ Slab{slab_k:02d}Data.smoothShards, ∀ lf ∈ sh, ∀ u ∈ lf.base.lorenz,",
            f"      LorenzCutValid lf.base.box.rHi.toReal lf.base.box.bLo.toReal lf.base.box.bHi.toReal u :=",
            f"  checkSmoothShardsLorenzFull_sound",
            f"    (slab{slab_k:02d}_u1dArr_valid {' '.join(f'hTP_{a}' for a in anc_tags)})",
            f"    (slab{slab_k:02d}_ub1Arr_valid {' '.join(f'hTP_{a}' for a in anc_tags)})",
            f"    {sum_mod}.smooth_lorenz_ok",
            "",
        ])
    if has_grid:
        llines.extend([
            f"/-- Exact zero-slack discharge of `Slab{slab_k:02d}StdLorenzHyp` (`{stats['std_leaves']}` std leaves) from `EllAnchorTwoPtHyp`. -/",
            f"theorem slab{slab_k:02d}_stdLorenz_of_twoPt {hyp_params} :",
            f"    ∀ sh ∈ Slab{slab_k:02d}Data.leafShards, ∀ lf ∈ sh, ∀ u ∈ lf.lorenz,",
            f"      LorenzCutValid lf.box.rHi.toReal lf.box.bLo.toReal lf.box.bHi.toReal u :=",
            f"  checkShardsLorenzFull_sound",
            f"    (slab{slab_k:02d}_u1dArr_valid {' '.join(f'hTP_{a}' for a in anc_tags)})",
            f"    (slab{slab_k:02d}_ub1Arr_valid {' '.join(f'hTP_{a}' for a in anc_tags)})",
            f"    {sum_mod}.std_lorenz_ok",
            "",
        ])

    llines.append("end YuQ9.Interior\n")
    (ROOT / "YuQ9" / "Interior" / f"{lor_mod}.lean").write_text("\n".join(llines))

    dt = time.perf_counter() - t0
    print(
        f"[Slab{slab_k:02d}] {dt:.1f}s (synth={t_synth:.1f}s) | anchors={anc_tags} | "
        f"u1d={len(u1d_map)} ({len(u1d_shards)}sh) | ub1={len(ub1_map)} ({len(ub1_shards)}sh) | "
        f"leaves={stats['leaves']} (std={stats['std_leaves']}, sm={stats['smooth_leaves']}) | "
        f"ppf_pts={len(ppf_cache)}",
        flush=True,
    )
    return {
        "slab": slab_k,
        "anchors": anc_tags,
        "u1d_shards": [m for m, _, _ in u1d_shards],
        "ub1_shards": [m for m, _, _ in ub1_shards],
        "sum_mod": sum_mod,
        "lor_mod": lor_mod,
        "u1d_count": len(u1d_map),
        "ub1_count": len(ub1_map),
        "stats": stats,
    }


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--slabs", nargs="+", type=int, required=True)
    ap.add_argument("--u1d-chunk", type=int, default=80)
    ap.add_argument("--ub1-chunk", type=int, default=20)
    args = ap.parse_args()

    t0 = time.perf_counter()
    with gzip.open(BUNDLE / "q9_cover.json.gz", "rt") as f:
        cov = json.load(f)
    print(f"Loaded q9_cover.json.gz in {time.perf_counter() - t0:.1f}s", flush=True)

    for k in args.slabs:
        emit_slab(k, cov["slabs"][k], u1d_chunk=args.u1d_chunk, ub1_chunk=args.ub1_chunk)
    return 0


if __name__ == "__main__":
    sys.exit(main())
