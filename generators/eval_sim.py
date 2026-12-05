#!/usr/bin/env python3
# Copyright 2026 Google LLC
# Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
"""Exact bit-for-bit Python mirror of YuHalf.Cert.{Jet,KernelEval,ProfileEval,Check2Eval,Check4Eval}.
Guarantees every exported witness leaf in C2Tree and C4Tree evaluates to `true` in Lean's kernel."""

from dataclasses import dataclass
from ball96_sim import (
    B, CS, CO, ZERO, ONE, TWO, THREE, FOUR, FIVE, SIX, EIGHT, HALF, PI, SQRT_PI,
    nsub, ofRat, ofInt, b_hull, b_max, b_min, b_interOpt,
    b_add, b_neg, b_sub, b_mul, b_sq, b_inv, b_div,
    b_sqrtNonneg, b_sqrt, b_exactEq, b_midPt,
    b_pos, b_nonneg, b_lt, b_le, b_negPred, b_nonpos,
)

# ===========================================================================
# Jet2 & Jet4 (mirrors YuHalf/Cert/Jet.lean)
# ===========================================================================
@dataclass(frozen=True)
class Jet2:
    c0: B; c1: B; c2: B

def j2_var(x: B) -> Jet2: return Jet2(x, ONE, ZERO)
def j2_add(a: Jet2, b: Jet2) -> Jet2: return Jet2(b_add(a.c0, b.c0), b_add(a.c1, b.c1), b_add(a.c2, b.c2))
def j2_neg(a: Jet2) -> Jet2: return Jet2(b_neg(a.c0), b_neg(a.c1), b_neg(a.c2))
def j2_sub(a: Jet2, b: Jet2) -> Jet2: return Jet2(b_sub(a.c0, b.c0), b_sub(a.c1, b.c1), b_sub(a.c2, b.c2))
def j2_scale(s: B, a: Jet2) -> Jet2: return Jet2(b_mul(s, a.c0), b_mul(s, a.c1), b_mul(s, a.c2))
def j2_addConst(c: B, a: Jet2) -> Jet2: return Jet2(b_add(c, a.c0), a.c1, a.c2)
def j2_mul(a: Jet2, b: Jet2) -> Jet2:
    return Jet2(
        b_mul(a.c0, b.c0),
        b_add(b_mul(a.c0, b.c1), b_mul(a.c1, b.c0)),
        b_add(b_add(b_mul(a.c0, b.c2), b_mul(a.c1, b.c1)), b_mul(a.c2, b.c0)),
    )
def j2_div(a: Jet2, b: Jet2) -> Jet2:
    q0 = b_div(a.c0, b.c0)
    q1 = b_div(b_sub(a.c1, b_mul(q0, b.c1)), b.c0)
    q2 = b_div(b_sub(b_sub(a.c2, b_mul(q0, b.c2)), b_mul(q1, b.c1)), b.c0)
    return Jet2(q0, q1, q2)
def j2_sqrt(a: Jet2) -> Jet2:
    s0 = b_sqrt(a.c0)
    two_s0 = b_mul(TWO, s0)
    s1 = b_div(a.c1, two_s0)
    s2 = b_div(b_sub(a.c2, b_mul(s1, s1)), two_s0)
    return Jet2(s0, s1, s2)

@dataclass(frozen=True)
class Jet4:
    c0: B; c1: B; c2: B; c3: B; c4: B

def j4_var(x: B) -> Jet4: return Jet4(x, ONE, ZERO, ZERO, ZERO)
def j4_add(a: Jet4, b: Jet4) -> Jet4:
    return Jet4(b_add(a.c0, b.c0), b_add(a.c1, b.c1), b_add(a.c2, b.c2), b_add(a.c3, b.c3), b_add(a.c4, b.c4))
def j4_neg(a: Jet4) -> Jet4:
    return Jet4(b_neg(a.c0), b_neg(a.c1), b_neg(a.c2), b_neg(a.c3), b_neg(a.c4))
def j4_sub(a: Jet4, b: Jet4) -> Jet4:
    return Jet4(b_sub(a.c0, b.c0), b_sub(a.c1, b.c1), b_sub(a.c2, b.c2), b_sub(a.c3, b.c3), b_sub(a.c4, b.c4))
def j4_scale(s: B, a: Jet4) -> Jet4:
    return Jet4(b_mul(s, a.c0), b_mul(s, a.c1), b_mul(s, a.c2), b_mul(s, a.c3), b_mul(s, a.c4))
def j4_addConst(c: B, a: Jet4) -> Jet4:
    return Jet4(b_add(c, a.c0), a.c1, a.c2, a.c3, a.c4)
def j4_mul(a: Jet4, b: Jet4) -> Jet4:
    m0 = b_mul(a.c0, b.c0)
    m1 = b_add(b_mul(a.c0, b.c1), b_mul(a.c1, b.c0))
    m2 = b_add(b_add(b_mul(a.c0, b.c2), b_mul(a.c1, b.c1)), b_mul(a.c2, b.c0))
    m3 = b_add(b_add(b_add(b_mul(a.c0, b.c3), b_mul(a.c1, b.c2)), b_mul(a.c2, b.c1)), b_mul(a.c3, b.c0))
    m4 = b_add(
        b_add(b_add(b_add(b_mul(a.c0, b.c4), b_mul(a.c1, b.c3)), b_mul(a.c2, b.c2)), b_mul(a.c3, b.c1)),
        b_mul(a.c4, b.c0),
    )
    return Jet4(m0, m1, m2, m3, m4)
def j4_div(a: Jet4, b: Jet4) -> Jet4:
    q0 = b_div(a.c0, b.c0)
    q1 = b_div(b_sub(a.c1, b_mul(q0, b.c1)), b.c0)
    q2 = b_div(b_sub(b_sub(a.c2, b_mul(q0, b.c2)), b_mul(q1, b.c1)), b.c0)
    q3 = b_div(b_sub(b_sub(b_sub(a.c3, b_mul(q0, b.c3)), b_mul(q1, b.c2)), b_mul(q2, b.c1)), b.c0)
    q4 = b_div(
        b_sub(b_sub(b_sub(b_sub(a.c4, b_mul(q0, b.c4)), b_mul(q1, b.c3)), b_mul(q2, b.c2)), b_mul(q3, b.c1)),
        b.c0,
    )
    return Jet4(q0, q1, q2, q3, q4)
def j4_sqrt(a: Jet4) -> Jet4:
    s0 = b_sqrt(a.c0)
    two_s0 = b_mul(TWO, s0)
    s1 = b_div(a.c1, two_s0)
    s2 = b_div(b_sub(a.c2, b_mul(s1, s1)), two_s0)
    s3 = b_div(b_sub(b_sub(a.c3, b_mul(s1, s2)), b_mul(s2, s1)), two_s0)
    s4 = b_div(b_sub(b_sub(b_sub(a.c4, b_mul(s1, s3)), b_mul(s2, s2)), b_mul(s3, s1)), two_s0)
    return Jet4(s0, s1, s2, s3, s4)

# ===========================================================================
# KernelEval (mirrors YuHalf/Cert/KernelEval.lean)
# ===========================================================================
cL = ofRat(672, 1000)
cU = ofRat(-174, 1000)
cV = ofRat(197, 1000)
fourL = b_mul(FOUR, cL)
twoL = b_mul(TWO, cL)

ALL_BANDS = [
    ("B0a", (0, 1),       (1, 100000),  (808, 1000), (8061, 10000), (815, 1000)),
    ("B0b", (1, 100000),  (5, 100000),  (808, 1000), (8086, 10000), (820, 1000)),
    ("B0c", (5, 100000),  (15, 100000), (808, 1000), (8118, 10000), (825, 1000)),
    ("B0d", (15, 100000), (3, 10000),   (808, 1000), (8159, 10000), (830, 1000)),
    ("B1a", (3, 10000),   (6, 10000),   (808, 1000), (8199, 10000), (835, 1000)),
    ("B1b", (6, 10000),   (12, 10000),  (808, 1000), (8255, 10000), (845, 1000)),
    ("B2a", (12, 10000),  (22, 10000),  (808, 1000), (8334, 10000), (860, 1000)),
    ("B2b", (22, 10000),  (35, 10000),  (808, 1000), (8427, 10000), (875, 1000)),
    ("B3",  (35, 10000),  (50, 10000),  (808, 1000), (8518, 10000), (890, 1000)),
    ("B4",  (50, 10000),  (90, 10000),  (74, 100),   (8624, 10000), (960, 1000)),
    ("B5",  (90, 10000),  (140, 10000), (72, 100),   (8810, 10000), (970, 1000)),
    ("B6",  (140, 10000), (200, 10000), (70, 100),   (8988, 10000), (1000, 1000)),
    ("B7",  (200, 10000), (260, 10000), (70, 100),   (9160, 10000), (970, 1000)),
    ("B8",  (260, 10000), (320, 10000), (68, 100),   (9305, 10000), (1000, 1000)),
    ("B9",  (320, 10000), (370, 10000), (68, 100),   (9432, 10000), (990, 1000)),
    ("B10", (370, 10000), (420, 10000), (68, 100),   (9528, 10000), (975, 1000)),
    ("B11", (420, 10000), (460, 10000), (68, 100),   (9616, 10000), (980, 1000)),
    ("B12", (460, 10000), (485, 10000), (68, 100),   (9682, 10000), (985, 1000)),
    ("B13", (485, 10000), (500, 10000), (68, 100),   (9722, 10000), (985, 1000)),
]

def eta0Arb(d: B) -> B:
    if b_exactEq(d, ZERO): return ZERO
    return b_sub(b_sqrtNonneg(d), b_div(d, b_add(ONE, b_sqrtNonneg(b_sub(ONE, d)))))

def sArb(d: B) -> B: return b_mul(TWO, eta0Arb(d))

def KOdeArb(d: B) -> B:
    if b_exactEq(d, ZERO): return ONE
    den = b_sub(ONE, b_div(b_sqrtNonneg(d), b_add(ONE, b_sqrtNonneg(b_sub(ONE, d)))))
    return b_div(b_sub(ONE, d), b_sq(den))

def dOverS2Arb(d: B) -> B:
    if b_exactEq(d, ZERO): return ofRat(1, 4)
    den = b_sub(ONE, b_div(b_sqrtNonneg(d), b_add(ONE, b_sqrtNonneg(b_sub(ONE, d)))))
    return b_div(ONE, b_mul(FOUR, b_sq(den)))

def bArb(p: B) -> B:
    return b_mul(TWO, b_sub(b_add(b_sqrtNonneg(p), b_sqrtNonneg(b_sub(ONE, p))), ONE))

def GArb(p: B) -> B:
    h = bArb(p)
    poly = b_add(cL, b_add(b_mul(cU, h), b_mul(cV, b_sq(h))))
    den = b_add(ONE, b_mul(h, poly))
    num = b_sub(b_mul(TWO, p), ONE)
    return b_mul(h, b_add(ONE, b_div(num, den)))

def GTaylor4(p: B) -> Jet4:
    pj = j4_var(p)
    om = Jet4(b_sub(ONE, p), b_neg(ONE), ZERO, ZERO, ZERO)
    sp, som = j4_sqrt(pj), j4_sqrt(om)
    h = j4_scale(TWO, j4_addConst(b_neg(ONE), j4_add(sp, som)))
    h2 = j4_mul(h, h)
    lam = j4_addConst(cL, j4_add(j4_scale(cU, h), j4_scale(cV, h2)))
    den = j4_addConst(ONE, j4_mul(h, lam))
    num = Jet4(b_sub(b_mul(TWO, p), ONE), TWO, ZERO, ZERO, ZERO)
    return j4_mul(h, j4_addConst(ONE, j4_div(num, den)))

def GTaylor2(p: B) -> Jet2:
    pj = j2_var(p)
    om = Jet2(b_sub(ONE, p), b_neg(ONE), ZERO)
    sp, som = j2_sqrt(pj), j2_sqrt(om)
    h = j2_scale(TWO, j2_addConst(b_neg(ONE), j2_add(sp, som)))
    h2 = j2_mul(h, h)
    lam = j2_addConst(cL, j2_add(j2_scale(cU, h), j2_scale(cV, h2)))
    den = j2_addConst(ONE, j2_mul(h, lam))
    num = Jet2(b_sub(b_mul(TWO, p), ONE), TWO, ZERO)
    return j2_mul(h, j2_addConst(ONE, j2_div(num, den)))

def GJet(p: B) -> tuple[B, B, B]:
    j = GTaylor2(p)
    return (j.c0, j.c1, b_mul(TWO, j.c2))

def psiJet(t: B) -> tuple[B, B, B]:
    tj = j2_var(t)
    om = Jet2(b_sub(ONE, b_sq(t)), b_neg(b_mul(TWO, t)), b_neg(ONE))
    sq = j2_sqrt(om)
    den1 = j2_addConst(ONE, sq)
    frac1 = j2_div(Jet2(b_mul(TWO, t), TWO, ZERO), den1)
    beta = j2_addConst(TWO, j2_neg(frac1))
    h = j2_mul(tj, beta)
    h2 = j2_mul(h, h)
    lam = j2_addConst(cL, j2_add(j2_scale(cU, h), j2_scale(cV, h2)))
    t1 = j2_div(j2_scale(twoL, j2_addConst(TWO, beta)), den1)
    b2 = j2_mul(beta, beta)
    b3 = j2_mul(b2, beta)
    t2 = j2_mul(b3, j2_addConst(cU, j2_scale(cV, h)))
    t3 = j2_mul(j2_scale(TWO, beta), j2_addConst(b_neg(ONE), j2_scale(twoL, lam)))
    num = j2_add(j2_sub(t1, t2), t3)
    res = j2_div(num, j2_addConst(ONE, j2_mul(h, lam)))
    return (res.c0, res.c1, b_mul(TWO, res.c2))

def psiVal(t: B) -> B:
    sq = b_sqrt(b_sub(ONE, b_sq(t)))
    den1 = b_add(ONE, sq)
    beta = b_sub(TWO, b_div(b_mul(TWO, t), den1))
    h = b_mul(t, beta)
    lam = b_add(cL, b_mul(h, b_add(cU, b_mul(cV, h))))
    t1 = b_div(b_mul(twoL, b_add(TWO, beta)), den1)
    b3 = b_mul(beta, b_sq(beta))
    t2 = b_mul(b3, b_add(cU, b_mul(cV, h)))
    t3 = b_mul(b_mul(TWO, beta), b_sub(b_mul(twoL, lam), ONE))
    return b_div(b_add(b_sub(t1, t2), t3), b_add(ONE, b_mul(h, lam)))

def gtildeVal(t: B) -> B:
    sq = b_sqrt(b_sub(ONE, b_sq(t)))
    inner = b_sub(b_add(cL, b_div(ONE, b_add(ONE, sq))), b_div(b_mul(t, psiVal(t)), FOUR))
    return b_sub(FOUR, b_mul(b_mul(FOUR, t), inner))

def KdRArb(r: B, d: B) -> B:
    r2 = b_sq(r)
    m = b_add(r2, b_mul(b_mul(d, b_sub(ONE, d)), b_sq(b_sub(ONE, r2))))
    sm = b_sqrt(m)
    d1 = b_add(sm, r)
    d2 = b_add(b_add(b_sqrt(b_add(b_add(r2, ONE), b_mul(TWO, sm))), r), ONE)
    return b_div(ONE, b_mul(d1, d2))

def KdAbArb(a: B, b: B, d: B) -> B:
    ab = b_mul(a, b)
    m = b_add(ab, b_mul(b_mul(d, b_sub(ONE, d)), b_sq(b_sub(b, a))))
    sm = b_sqrtNonneg(m)
    sa, sb = b_sqrtNonneg(a), b_sqrtNonneg(b)
    d1 = b_add(sm, b_mul(sa, sb))
    d2 = b_add(b_add(b_sqrtNonneg(b_add(b_add(a, b), b_mul(TWO, sm))), sa), sb)
    return b_div(ONE, b_mul(d1, d2))

def GDerivPt(p: B) -> B:
    if b_exactEq(p, ZERO): return fourL
    if b_le(p, ofRat(1, 16)):
        t = b_sqrtNonneg(p)
        psi0, psi1, _ = psiJet(t)
        return b_sub(fourL, b_div(b_mul(t, b_add(b_mul(THREE, psi0), b_mul(t, psi1))), TWO))
    return GJet(p)[1]

def GDerivSafe(pLo: B, pHi: B) -> B:
    return b_hull(GDerivPt(pHi), GDerivPt(pLo))

def GValEncl(pLo: B, pHi: B) -> B:
    if b_exactEq(pLo, ONE) and b_exactEq(pHi, ONE): return ZERO
    if not b_lt(pLo, ONE): return B(0, 0, False)
    ga, gb = GArb(pLo), GArb(pHi)
    glo = b_min(ga, gb)
    gpLo = GDerivPt(pLo)
    if b_nonpos(gpLo):
        ghi = ga
    elif b_lt(pHi, ONE):
        gpHi = GDerivPt(pHi)
        if b_nonneg(gpHi):
            ghi = gb
        elif b_pos(gpLo) and b_negPred(gpHi):
            num = b_add(b_sub(b_mul(gpLo, gb), b_mul(gpHi, ga)),
                        b_mul(b_mul(gpLo, b_neg(gpHi)), b_sub(pHi, pLo)))
            ghi = b_div(num, b_sub(gpLo, gpHi))
        else:
            ghi = b_add(ga, b_mul(b_max(ZERO, gpLo), b_sub(pHi, pLo)))
    else:
        ghi = b_add(ga, b_mul(b_max(ZERO, gpLo), b_sub(pHi, pLo)))
    return b_interOpt(b_hull(glo, ghi), GArb(b_hull(pLo, pHi)))

def fSh(p: B) -> B: return b_sub(p, b_div(GArb(p), fourL))
def shEnclNonneg(p0Lo: B, p0Hi: B, p1Lo: B, p1Hi: B) -> B:
    return b_hull(b_sub(fSh(p1Lo), fSh(p0Hi)), b_sub(fSh(p1Hi), fSh(p0Lo)))

def quadMinInterval(q0: B, q1: B, q2: B, xLo: B, xHi: B) -> B:
    vLo = b_add(q0, b_mul(xLo, b_add(q1, b_mul(q2, xLo))))
    vHi = b_add(q0, b_mul(xHi, b_add(q1, b_mul(q2, xHi))))
    best = b_min(vLo, vHi)
    if b_pos(q2):
        xv = b_div(b_neg(q1), b_mul(TWO, q2))
        if b_lt(xv, xLo) or b_lt(xHi, xv): return best
        return b_min(best, b_sub(q0, b_div(b_sq(q1), b_mul(FOUR, q2))))
    if b_nonpos(q2): return best
    xIv = b_hull(xLo, xHi)
    return b_min(best, b_add(q0, b_mul(xIv, b_add(q1, b_mul(q2, xIv)))))

def precomputeCornerConsts(tMax: B, nSub: int = 8) -> dict[str, B]:
    acc = dict(w0Lo=ofInt(100), w0Hi=ofInt(-100), phi1Hi=ZERO, psiHi=ofInt(-100), cgHi=ZERO, cqLo=ofInt(100))
    bN = ofInt(nSub)
    for k in range(nSub - 1, -1, -1):
        tk = b_hull(b_div(b_mul(tMax, ofInt(k)), bN), b_div(b_mul(tMax, ofInt(k + 1)), bN))
        pj0, pj1, pj2 = psiJet(tk)
        w0 = b_div(b_add(b_add(b_mul(THREE, pj0), b_mul(b_mul(FIVE, tk), pj1)), b_mul(b_sq(tk), pj2)), FOUR)
        phi1 = b_div(b_add(b_mul(THREE, pj0), b_mul(tk, pj1)), TWO)
        sq = b_sqrt(b_sub(ONE, b_sq(tk)))
        cg = b_sub(b_add(cL, b_div(ONE, b_add(ONE, sq))), b_div(b_mul(tk, pj0), FOUR))
        cq = b_sub(b_div(ONE, sq), b_div(b_mul(tk, phi1), TWO))
        acc = dict(
            w0Lo=b_min(acc["w0Lo"], w0),
            w0Hi=b_max(acc["w0Hi"], w0),
            phi1Hi=b_max(acc["phi1Hi"], phi1),
            psiHi=b_max(acc["psiHi"], pj0),
            cgHi=b_max(acc["cgHi"], cg),
            cqLo=b_min(acc["cqLo"], cq),
        )
    return acc

# ===========================================================================
# ProfileEval (mirrors YuHalf/Cert/ProfileEval.lean)
# ===========================================================================
cA1 = ofRat(1, 256)
cA2 = ofRat(1, 4)
cHalfCollar = ofRat(1, 512)
xSmallRatio = ofRat(1, 500)

def expNeg32(u: B) -> B:
    okDom = b_nonneg(u) and b_le(u, FOUR)
    acc = ONE
    for m in range(31, 0, -1):
        acc = b_sub(ONE, b_mul(b_div(u, ofInt(m)), acc))
    return B(acc.M, acc.R + (1 << 46), okDom and acc.ok)

def erfInt32(e: B) -> B:
    if b_exactEq(e, ZERO):
        return ZERO
    okDom = b_nonneg(e) and b_le(e, TWO)
    w = b_sq(e)
    acc = ONE
    for m in range(31, 0, -1):
        acc = b_sub(ONE, b_mul(b_mul(w, ofRat(2 * m - 1, (2 * m + 1) * m)), acc))
    poly = b_mul(e, acc)
    return B(poly.M, poly.R + (1 << 46), okDom and poly.ok)

def _expNeg60(u60: int, nTerms: int) -> int:
    acc = 1 << 60
    for m in range(nTerms, 0, -1):
        acc = nsub(1 << 60, (u60 * acc) // (m << 60))
    return acc

def _erfQ60(w60: int, nTerms: int) -> int:
    acc = 1 << 60
    for m in range(nTerms, 0, -1):
        num = 2 * m - 1
        den = (2 * m + 1) * m
        acc = nsub(1 << 60, (w60 * num * acc) // (den << 60))
    return acc

def _newtonStep60(t60: int, x60: int, nTerms: int) -> int:
    w60 = (x60 * x60) >> 60
    fx60 = (x60 * _erfQ60(w60, nTerms)) >> 60
    dfx60 = max(1, _expNeg60(w60, nTerms))
    if t60 < fx60:
        raw = nsub(x60, ((fx60 - t60) << 60) // dfx60)
    else:
        raw = x60 + (((t60 - fx60) << 60) // dfx60)
    return min(2 << 60, raw)

def newtonErfGuess96(T: B) -> int:
    t60 = min(2 << 60, T.loNat() >> 36)
    x = _newtonStep60(t60, t60, 12)
    x = _newtonStep60(t60, x, 12)
    x = _newtonStep60(t60, x, 16)
    x = _newtonStep60(t60, x, 20)
    x = _newtonStep60(t60, x, 24)
    x = _newtonStep60(t60, x, 28)
    x = _newtonStep60(t60, x, 30)
    x = _newtonStep60(t60, x, 31)
    return x << 36

def erfcinv2c(c: B) -> B:
    if b_exactEq(c, HALF): return ZERO
    T = b_mul(b_div(SQRT_PI, TWO), b_sub(ONE, b_mul(TWO, c)))
    tLo, tHi = T.lowerBall(), T.upperBall()
    narrow = not ((1 << 50) < T.R)
    gLoM = CO + newtonErfGuess96(tLo)
    gHiM = gLoM if narrow else (CO + newtonErfGuess96(tHi))
    pad = 1 << 54
    eLo = B(max(CO, nsub(gLoM, pad)), 0, T.ok)
    eHi = B(min(CO + (CS << 1), gHiM + pad), 0, T.ok)
    okB = (b_nonneg(eLo) and b_le(eLo, eHi) and b_le(eHi, TWO)
           and b_le(erfInt32(eLo), tLo) and b_le(tHi, erfInt32(eHi)))
    return b_hull(B(eLo.M, 0, okB), B(eHi.M, 0, okB))

def YValDerivLeft(c: B) -> tuple[B, B]:
    if b_exactEq(c, HALF): return (ONE, ZERO)
    e = erfcinv2c(c)
    return (expNeg32(b_sq(e)), b_mul(b_mul(TWO, SQRT_PI), e))

def YValLeft(c: B) -> B:
    if b_exactEq(c, HALF): return ONE
    return expNeg32(b_sq(erfcinv2c(c)))

cY1, cY1p = YValDerivLeft(cA1)
cY2, cY2p = YValDerivLeft(cA2)
wY1 = b_sub(cY1, b_mul(cA1, cY1p))
wY2 = b_sub(cY2, b_mul(cA2, cY2p))
rhoIso = b_div(wY2, b_sub(wY2, wY1))
kap0Iso = b_add(cY2p, b_mul(rhoIso, b_sub(cY1p, cY2p)))

def SValDerivExactPt(p0: B) -> tuple[B, B]:
    okPt = p0.ok and p0.R == 0 and b_nonneg(p0) and b_le(p0, ONE)
    isRight = b_lt(HALF, p0)
    p = b_sub(ONE, p0) if isRight else p0
    if b_exactEq(p, ZERO):
        sv, sdvLeft = ZERO, kap0Iso
    elif b_exactEq(p, HALF):
        sv, sdvLeft = ONE, ZERO
    elif b_le(p, cA1):
        sv, sdvLeft = b_mul(kap0Iso, p), kap0Iso
    else:
        Yp, Ypp = YValDerivLeft(p)
        if b_le(cA2, p):
            sv, sdvLeft = Yp, Ypp
        else:
            sv = b_sub(b_mul(kap0Iso, p), b_mul(rhoIso, b_sub(b_add(cY1, b_mul(cY1p, b_sub(p, cA1))), Yp)))
            sdvLeft = b_sub(kap0Iso, b_mul(rhoIso, b_sub(cY1p, Ypp)))
    sdv = b_neg(sdvLeft) if isRight else sdvLeft
    return (B(sv.M, sv.R, okPt and sv.ok), B(sdv.M, sdv.R, okPt and sdv.ok))

def SValExactPt(p0: B) -> B: return SValDerivExactPt(p0)[0]
def SDerivExactPt(p0: B) -> B: return SValDerivExactPt(p0)[1]

def SValDerivPt(c: B) -> tuple[B, B]:
    cl, ch = c.lower01(), c.upper01()
    if b_exactEq(cl, ch):
        return SValDerivExactPt(cl)
    vl, dl = SValDerivExactPt(cl)
    vh, dh = SValDerivExactPt(ch)
    lo = b_min(vl, vh)
    hi = ONE if (b_lt(cl, HALF) and b_lt(HALF, ch)) else b_max(vl, vh)
    return (b_hull(lo, hi), b_hull(dh, dl))

def SValPt(c: B) -> B: return SValDerivPt(c)[0]
def SDerivPt(c: B) -> B: return SValDerivPt(c)[1]

def mergeB(cur: B, nxt: B) -> B:
    return b_hull(cur, nxt) if cur.ok else nxt

def SD2Encl(uLo: B, uHi: B) -> B:
    ul, uh = uLo.lower01(), uHi.upper01()
    okOrd = b_le(ul, uh)
    if b_le(uh, HALF):
        wLo, wHi = ul, uh
    elif b_le(HALF, ul):
        wLo, wHi = b_sub(ONE, uh).lower01(), b_sub(ONE, ul).upper01()
    else:
        wLo, wHi = b_min(ul, b_sub(ONE, uh).lower01()).lower01(), HALF
    isPt = b_exactEq(wLo, wHi)
    acc0 = B(0, 0, False)
    acc1 = mergeB(acc0, ZERO) if (b_lt(wLo, cA1) or (isPt and b_exactEq(wLo, cA1))) else acc0
    twoPi = b_mul(TWO, PI)
    if (b_lt(wLo, cA2) and b_lt(cA1, wHi)) or (isPt and (b_exactEq(wLo, cA1) or b_exactEq(wLo, cA2))):
        pLo = b_max(wLo, cA1).lower01()
        pHi = b_min(wHi, cA2).upper01()
        yLo = YValLeft(pLo)
        yHi = yLo if b_exactEq(pLo, pHi) else YValLeft(pHi)
        twoPiRho = b_mul(twoPi, rhoIso)
        acc2 = mergeB(acc1, b_hull(b_neg(b_div(twoPiRho, yLo)), b_neg(b_div(twoPiRho, yHi))))
    else:
        acc2 = acc1
    if b_lt(cA2, wHi) or (isPt and b_exactEq(wHi, cA2)):
        pLo = b_max(wLo, cA2).lower01()
        pHi = wHi.upper01()
        yLo = YValLeft(pLo)
        if b_exactEq(pHi, HALF):
            yHi = ONE
        elif b_exactEq(pLo, pHi):
            yHi = yLo
        else:
            yHi = YValLeft(pHi)
        acc3 = mergeB(acc2, b_hull(b_neg(b_div(twoPi, yLo)), b_neg(b_div(twoPi, yHi))))
    else:
        acc3 = acc2
    return B(acc3.M, acc3.R, okOrd and acc3.ok)
