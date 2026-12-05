#!/usr/bin/env python3
# Copyright 2026 Google LLC
# Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
"""Exact bit-for-bit Python mirror of YuHalf/Cert/Check2Eval.lean and YuHalf/Cert/Check4Eval.lean."""

from ball96_sim import (
    B, CO, ZERO, ONE, TWO, THREE, FOUR, FIVE, SIX, HALF,
    ofRat, ofInt, b_hull, b_max, b_min, b_add, b_neg, b_sub, b_mul, b_sq, b_div,
    b_sqrtNonneg, b_sqrt, b_exactEq, b_midPt,
    b_pos, b_nonneg, b_lt, b_le, b_nonpos,
)
from eval_sim import (
    cL, fourL, xSmallRatio,
    sArb, KOdeArb, dOverS2Arb, GArb, GTaylor4, GJet, psiJet, gtildeVal,
    KdRArb, KdAbArb, GDerivPt, GDerivSafe, GValEncl, shEnclNonneg,
    quadMinInterval, precomputeCornerConsts,
    SValPt, SDerivPt, SValDerivPt, SD2Encl,
)

# ===========================================================================
# Check2Eval (mirrors YuHalf/Cert/Check2Eval.lean)
# ===========================================================================
delta0   = ofRat(1, 256)
t1Corner = ofRat(1, 16)
delta1   = ofRat(1, 256)
pQuad    = ofRat(63, 64)
tQuad    = ofRat(1, 8)
pMid     = HALF

cD0      = precomputeCornerConsts(t1Corner, 8)
cT0Small = precomputeCornerConsts(ofRat(1, 64), 4)
cHalf    = precomputeCornerConsts(b_add(b_div(ONE, b_sqrt(TWO)), ofRat(1, 1000)).upperBall(), 16)


def checkReg1(al: B, mu: B) -> bool:
    num = b_mul(b_mul(b_mul(TWO, cD0["w0Lo"]), b_mul(al, b_sq(cL))),
                b_sub(fourL, b_mul(t1Corner, cD0["psiHi"])))
    lb00 = b_div(b_div(num, b_sq(cD0["phi1Hi"])), t1Corner)
    return b_lt(mu, lb00)


def checkReg2Leaf(al: B, mu: B, lam: B, c11Amgm: B, r0: B, r1: B, t0a: B, t0b: B, dlS: B, dhS: B, tag: int) -> bool:
    kloS = KOdeArb(dlS)
    if tag == 0 or tag == 1:
        if not b_le(t0b, ofRat(1, 64)):
            return False
        r = b_hull(r0, r1)
        t0 = b_hull(t0a, t0b)
        kd = KdRArb(r, dhS)
        onePlusR = b_add(ONE, r)
        oneMinusR = b_sub(ONE, r)
        oneMinusR2 = b_sub(ONE, b_sq(r))
        if b_exactEq(dlS, ZERO):
            lamBRaw = ZERO
        else:
            lamBRaw = b_sub(
                b_mul(b_mul(b_mul(lam, dlS), b_sub(ONE, dlS)), b_mul(b_sq(oneMinusR2), kd)),
                b_div(b_mul(b_mul(b_mul(lam, cT0Small["w0Hi"]), b_mul(dhS, b_sq(t0))),
                            b_mul(onePlusR, b_sq(oneMinusR))), FOUR)
            )
        lamB = lamBRaw if b_nonneg(lamBRaw) else ZERO
        shFac = b_sub(ONE, b_mul(b_mul(b_div(cT0Small["cqLo"], TWO), t0), onePlusR))
        dFac1 = b_sub(b_mul(b_mul(FOUR, b_sq(onePlusR)), kd),
                      b_div(b_mul(b_mul(cT0Small["w0Hi"], b_sq(t0)), onePlusR), b_sub(ONE, dhS)))
        alLin = b_add(b_mul(al, r), b_sub(ONE, al))
        cgFac = b_sub(ONE, b_mul(cT0Small["cgHi"], t0))
        if tag == 0:
            sFac1 = b_add(b_mul(alLin, cgFac), lamB)
            lb = b_div(b_mul(b_mul(kloS, b_sq(cL)), b_mul(dFac1, sFac1)), b_sq(shFac))
            return b_pos(shFac) and b_nonneg(dFac1) and b_lt(mu, lb)
        else:
            if not b_pos(r0):
                return False
            qHi = b_div(b_mul(b_mul(dhS, b_sub(ONE, dhS)), b_sq(b_sub(ONE, b_sq(r0)))), b_sq(r0))
            sq1q = b_sqrt(b_add(ONE, qHi))
            f1 = b_div(b_add(ONE, sq1q), TWO)
            f2 = b_div(b_add(ONE, b_sqrt(b_add(ONE, b_div(b_sub(sq1q, ONE), TWO)))), TWO)
            prodLo = b_div(ONE, b_mul(f1, f2))
            remD = b_div(b_mul(b_mul(b_mul(cT0Small["w0Hi"], b_sq(t0)), onePlusR), alLin), b_sub(ONE, dhS))
            num2 = b_add(b_sub(b_mul(b_mul(prodLo, c11Amgm), cgFac), remD), b_mul(dFac1, lamB))
            lb2 = b_div(b_mul(b_mul(kloS, b_sq(cL)), num2), b_sq(shFac))
            return b_pos(shFac) and b_nonneg(dFac1) and b_lt(mu, lb2)
    elif tag == 2:
        if not (b_pos(t0a) and b_le(t0b, tQuad)):
            return False
        r = b_hull(r0, r1)
        kd = KdRArb(r, dhS)
        p0Iv = b_hull(b_sub(ONE, b_sq(t0b)), b_sub(ONE, b_sq(t0a)))
        p1Iv = b_hull(b_sub(ONE, b_sq(b_mul(r1, t0b))), b_sub(ONE, b_sq(b_mul(r0, t0a))))
        kdPq = KdAbArb(p0Iv, p1Iv, dhS)
        twIv = b_hull(b_mul(r0, t0a), t0b)
        pj0, pj1, pj2 = psiJet(twIv)
        w0w = b_div(b_add(b_add(b_mul(THREE, pj0), b_mul(b_mul(FIVE, twIv), pj1)), b_mul(b_sq(twIv), pj2)), FOUR)
        w0wHi = w0w.upperBall()
        rem1 = b_div(b_mul(w0wHi, b_sq(t0b)), b_mul(b_sub(ONE, dhS), b_add(ONE, r0))).upperBall()
        if b_pos(r0):
            remUse = b_min(rem1, b_div(b_mul(b_mul(t0b, b_sq(t0b)), w0wHi), b_mul(TWO, b_mul(r0, t0a))).upperBall())
        else:
            remUse = rem1
        t0a3 = b_mul(t0a, b_sq(t0a))
        dPol = b_sub(b_add(b_mul(FOUR, kd.lowerBall()), b_mul(b_mul(FOUR, t0a3), kdPq.lowerBall())), remUse)
        if not b_pos(dPol):
            return False
        gRtLo = gtildeVal(b_mul(r1, t0b)).lowerBall()
        gTLo = gtildeVal(t0b).lowerBall()
        sPol = b_add(b_mul(b_mul(al, r0), gRtLo), b_mul(b_sub(ONE, al), gTLo))
        if b_exactEq(dlS, ZERO):
            lamPol = ZERO
        else:
            lamPol = b_mul(b_mul(b_mul(lam, dlS), b_sub(ONE, dlS)), b_mul(b_sq(b_sub(ONE, b_sq(r1))), dPol))
        denSqrt = b_add(b_sqrt(b_sub(ONE, b_sq(t0a))), b_sqrt(b_sub(ONE, b_sq(b_mul(r0, t0a)))))
        shPolHi = b_add(
            b_sub(b_div(ONE, b_mul(cL, b_add(ONE, r0))), b_div(t0a, b_mul(cL, denSqrt))),
            b_mul(t0b, b_sub(ONE, b_div(GDerivPt(b_sq(t0b)).lowerBall(), fourL)))
        )
        lbB = b_div(b_mul(b_mul(b_div(kloS, FOUR), dPol), b_add(sPol, lamPol)), b_sq(shPolHi))
        return b_pos(shPolHi) and b_lt(mu, lbB)
    return False


def checkReg3aSmoothLeaf(al: B, mu: B, lam: B, s0a: B, s0b: B, sva: B, svb: B, da: B, db: B, tag: int) -> bool:
    s0Lo, s0Hi = s0a.lowerBall(), s0b.upperBall()
    svLo, svHi = sva.lowerBall(), svb.upperBall()
    daLo, dbHi = da.lowerBall(), db.upperBall()
    s0m, svm, dm = b_midPt(s0Lo, s0Hi), b_midPt(svLo, svHi), b_midPt(daLo, dbHi)
    hs0 = b_max(b_sub(s0Hi, s0m).upperBall(), b_sub(s0m, s0Lo).upperBall())
    hsv = b_max(b_sub(svHi, svm).upperBall(), b_sub(svm, svLo).upperBall())
    hd  = b_max(b_sub(dbHi, dm).upperBall(), b_sub(dm, daLo).upperBall())
    p0m = b_sq(s0m)
    p1m = b_sub(ONE, b_sq(svm))
    zm  = b_sub(p1m, p0m)
    g0m, g1m = GArb(p0m), GArb(p1m)
    dmVal = b_div(b_sub(b_sub(b_add(GArb(b_add(p0m, b_mul(dm, zm))), GArb(b_sub(p1m, b_mul(dm, zm)))), g0m), g1m), TWO)
    spm = b_add(b_mul(al, g1m), b_mul(b_sub(ONE, al), g0m))
    shm = b_sub(b_sub(p1m, b_div(g1m, fourL)), b_sub(p0m, b_div(g0m, fourL)))
    sm  = sArb(dm)
    pmVal = b_sub(b_mul(dmVal, b_add(spm, b_mul(lam, dmVal))), b_mul(mu, b_mul(b_sq(sm), b_sq(shm))))
    p0a = b_sq(s0Lo).lowerBall()
    p0b = b_sq(s0Hi).upperBall()
    va  = b_sq(svLo).lowerBall()
    vb  = b_sq(svHi).upperBall()
    p1a = b_sub(ONE, vb).lowerBall()
    p1b = b_sub(ONE, va).upperBall()
    zLoPt = b_sub(p1a, p0b)
    zHiPt = b_sub(p1b, p0a)
    dLoVal = b_div(b_sub(b_sub(b_add(GArb(b_add(p0b, b_mul(daLo, zLoPt))), GArb(b_sub(p1a, b_mul(daLo, zLoPt)))), GArb(p0b)), GArb(p1a)), TWO).lowerBall()
    dHiVal = b_div(b_sub(b_sub(b_add(GArb(b_add(p0a, b_mul(dbHi, zHiPt))), GArb(b_sub(p1b, b_mul(dbHi, zHiPt)))), GArb(p0a)), GArb(p1b)), TWO).upperBall()
    if not (b_pos(pmVal) and b_pos(dLoVal) and b_lt(p0b, p1a)):
        return False
    s0Iv = b_hull(s0Lo, s0Hi)
    svIv = b_hull(svLo, svHi)
    dIv  = b_hull(daLo, dbHi)
    dBigIv = b_hull(dLoVal, dHiVal)
    pdLo  = b_add(b_mul(b_sub(ONE, daLo), p0a), b_mul(daLo, p1a)).lowerBall()
    pdHi  = b_add(b_mul(b_sub(ONE, dbHi), p0b), b_mul(dbHi, p1b)).upperBall()
    p1dLo = b_add(b_mul(dbHi, p0a), b_mul(b_sub(ONE, dbHi), p1a)).lowerBall()
    p1dHi = b_add(b_mul(daLo, p0b), b_mul(b_sub(ONE, daLo), p1b)).upperBall()
    if not (b_pos(pdLo) and b_lt(p1dHi, ONE)):
        return False
    gpPd  = GDerivSafe(pdLo, pdHi)
    gpP1d = GDerivSafe(p1dLo, p1dHi)
    gp0   = GDerivSafe(p0a, p0b)
    gpv   = GDerivSafe(va, vb)
    dg0Ds0 = b_mul(b_mul(TWO, s0Iv), gp0)
    dg1Dsv = b_sub(b_mul(FOUR, b_sub(ONE, b_div(svIv, b_sqrt(b_sub(ONE, b_sq(svIv)))))), b_mul(b_mul(TWO, svIv), gpv))
    dDDs0 = b_mul(s0Iv, b_sub(b_add(b_mul(b_sub(ONE, dIv), gpPd), b_mul(dIv, gpP1d)), gp0))
    dDDsv = b_sub(b_mul(b_neg(svIv), b_add(b_mul(dIv, gpPd), b_mul(b_sub(ONE, dIv), gpP1d))), b_div(dg1Dsv, TWO))
    zIv = b_hull(zLoPt, zHiPt)
    dDDd = b_div(b_mul(zIv, b_sub(gpPd, gpP1d)), TWO)
    dSpDs0 = b_mul(b_sub(ONE, al), dg0Ds0)
    dSpDsv = b_mul(al, dg1Dsv)
    dshDs0 = b_mul(b_mul(b_neg(TWO), s0Iv), b_sub(ONE, b_div(gp0, fourL)))
    dshDsv = b_sub(b_mul(b_neg(TWO), svIv), b_div(dg1Dsv, fourL))
    g0Iv = GValEncl(p0a, p0b)
    g1Iv = GValEncl(p1a, p1b)
    spIv = b_add(b_mul(al, g1Iv), b_mul(b_sub(ONE, al), g0Iv))
    shIv = shEnclNonneg(p0a, p0b, p1a, p1b)
    sIv  = b_hull(sArb(daLo).lowerBall(), sArb(dbHi).upperBall())
    sPrimeIv = b_sub(b_div(ONE, b_sqrt(dIv)), b_div(ONE, b_sqrt(b_sub(ONE, dIv))))
    dtFac = b_add(spIv, b_mul(b_mul(TWO, lam), dBigIv))
    twoMuS2Sh = b_mul(b_mul(TWO, mu), b_mul(b_sq(sIv), shIv))
    dPDs0 = b_sub(b_add(b_mul(dtFac, dDDs0), b_mul(dBigIv, dSpDs0)), b_mul(twoMuS2Sh, dshDs0))
    dPDsv = b_sub(b_add(b_mul(dtFac, dDDsv), b_mul(dBigIv, dSpDsv)), b_mul(twoMuS2Sh, dshDsv))
    dPDd  = b_sub(b_mul(dtFac, dDDd), b_mul(b_mul(TWO, mu), b_mul(b_mul(sIv, sPrimeIv), b_sq(shIv))))
    rad = b_add(b_mul(dPDs0.absMax(), hs0), b_add(b_mul(dPDsv.absMax(), hsv), b_mul(dPDd.absMax(), hd)))
    return b_pos(b_sub(pmVal.lowerBall(), rad))


def checkReg3aQuadLeaf(al: B, mu: B, lam: B, p0a: B, p0b: B, ta: B, tb: B, dlS: B, dhS: B, tag: int) -> bool:
    if tag == 0:
        return b_lt(delta1, b_mul(ta, dlS))
    elif tag == 1:
        dhEff = b_min(dhS, b_div(delta1, ta).upperBall()).upperBall() if b_pos(ta) else dhS
        if b_lt(dhEff, dlS):
            return True
        vLo = b_mul(ta, dlS)
        vHiRaw = b_mul(tb, dhEff)
        vHi = delta1 if b_lt(delta1, vHiRaw) else vHiRaw
        if b_lt(delta1, vLo):
            return True
        p1Lo = b_sub(ONE, vHi)
        p1Hi = b_sub(ONE, vLo)
        zLo = b_sub(p1Lo, p0b)
        zHi = b_sub(p1Hi, p0a)
        sdLo = b_sqrtNonneg(dlS)
        sdHi = b_sqrtNonneg(dhEff)
        z0Lo = b_sub(ONE, p0b)
        aD = b_div(b_mul(TWO, z0Lo), b_add(b_sqrt(b_add(tb, z0Lo)), b_sqrtNonneg(tb)))
        gpLo = GDerivPt(b_add(p0b, b_mul(dhEff, zHi))).lowerBall()
        cSqrtHi = b_div(FOUR, b_add(b_sqrt(p1Lo), b_sqrt(b_sub(p1Lo, b_mul(dhEff, zHi))))).upperBall()
        bD = b_add(b_mul(b_div(zHi, TWO), b_sub(b_add(fourL, cSqrtHi), gpLo)),
                   b_div(b_mul(tb, sdHi), b_sqrt(b_add(ta, zLo))))
        g0Lo = GValEncl(p0a, p0b).lowerBall()
        g0OverSd = b_div(g0Lo, sdHi) if (b_pos(g0Lo) and b_pos(sdHi)) else ZERO
        aS = b_add(b_mul(b_mul(FOUR, al), b_sqrtNonneg(ta)), b_mul(b_sub(ONE, al), g0OverSd))
        bS = b_mul(b_mul(FOUR, al), b_mul(cD0["cgHi"], ta))
        aSh = b_sub(ONE, b_sub(p0a, b_div(GArb(p0a), fourL)))
        bShRaw = b_mul(b_div(b_sqrtNonneg(ta), cL), b_sub(ONE, b_mul(cD0["cgHi"], b_sqrtNonneg(vHi))))
        bSh = bShRaw if b_nonneg(bShRaw) else ZERO
        ds2Lo = dOverS2Arb(dlS)
        okPos = (b_nonneg(bD) and b_pos(b_sub(aD, b_mul(bD, sdHi)))
                 and b_nonneg(b_sub(aS, b_mul(bS, sdHi)))
                 and b_pos(b_sub(aSh, b_mul(bSh, sdHi))))
        aT = b_add(aS, b_mul(lam, aD))
        bT = b_add(bS, b_mul(lam, bD))
        q0 = b_sub(b_mul(ds2Lo, b_mul(aD, aT)), b_mul(mu, b_sq(aSh)))
        q1 = b_add(b_neg(b_mul(ds2Lo, b_add(b_mul(aD, bT), b_mul(bD, aT)))), b_mul(b_mul(TWO, mu), b_mul(aSh, bSh)))
        q2 = b_sub(b_mul(ds2Lo, b_mul(bD, bT)), b_mul(mu, b_sq(bSh)))
        pMin = quadMinInterval(q0, q1, q2, sdLo, sdHi)
        return okPos and b_pos(pMin)
    return False


def checkReg3bQuadLeaf(al: B, mu: B, p0a: B, p0b: B, va: B, vb: B, dLo: B, dHi: B, tag: int) -> bool:
    if tag == 0:
        return b_lt(vb, b_mul(ofInt(1024), dLo))
    elif tag == 1:
        sratHi = ofRat(1, 1024)
        ds2Lo = dOverS2Arb(dLo)
        p1Lo = b_sub(ONE, vb)
        p1Hi = b_sub(ONE, va)
        zHi = b_sub(p1Hi, p0a)
        svLo = b_sqrtNonneg(va)
        svHi = b_sqrtNonneg(vb)
        z0Lo = b_sub(ONE, p0b)
        aD = b_div(b_mul(TWO, z0Lo), b_add(b_sqrt(b_add(ONE, b_mul(sratHi, z0Lo))), ONE))
        gpLo = GDerivPt(b_add(p0b, b_mul(dHi, zHi))).lowerBall()
        cSqrtHi = b_div(FOUR, b_add(b_sqrt(p1Lo), b_sqrt(b_sub(p1Lo, b_mul(dHi, zHi))))).upperBall()
        bD = b_add(b_mul(b_div(zHi, TWO), b_sub(b_add(fourL, cSqrtHi), gpLo)), svHi)
        g0Lo = GValEncl(p0a, p0b).lowerBall()
        g0OverSv = b_div(g0Lo, svHi) if (b_pos(g0Lo) and b_pos(svHi)) else ZERO
        aS = b_add(b_mul(FOUR, al), b_mul(b_sub(ONE, al), g0OverSv))
        bS = b_mul(b_mul(FOUR, al), cD0["cgHi"])
        aSh = b_sub(ONE, b_sub(p0a, b_div(GArb(p0a), fourL)))
        bShRaw = b_mul(b_div(ONE, cL), b_sub(ONE, b_mul(cD0["cgHi"], svHi)))
        bSh = bShRaw if b_nonneg(bShRaw) else ZERO
        okPos = (b_nonneg(bD) and b_pos(b_sub(aD, b_mul(bD, svHi)))
                 and b_nonneg(b_sub(aS, b_mul(bS, svHi)))
                 and b_pos(b_sub(aSh, b_mul(bSh, svHi))))
        q0 = b_sub(b_mul(ds2Lo, b_mul(aD, aS)), b_mul(mu, b_sq(aSh)))
        q1 = b_add(b_neg(b_mul(ds2Lo, b_add(b_mul(aD, bS), b_mul(bD, aS)))), b_mul(b_mul(TWO, mu), b_mul(aSh, bSh)))
        q2 = b_sub(b_mul(ds2Lo, b_mul(bD, bS)), b_mul(mu, b_sq(bSh)))
        pMin = quadMinInterval(q0, q1, q2, svLo, svHi)
        return okPos and b_pos(pMin)
    return False


def checkReg3cLeaf(al: B, mu: B, lam: B, p0a: B, p0b: B, p1a: B, p1b: B, dlB: B, dhB: B, tag: int) -> bool:
    if tag == 0:
        if not (b_pos(dlB) and b_lt(p0b, p1a)):
            return False
        zPt = b_sub(p1a, p0b)
        dHiPt = b_div(b_sub(b_sub(b_add(GArb(b_add(p0b, b_mul(dhB, zPt))), GArb(b_sub(p1a, b_mul(dhB, zPt)))), GArb(p0b)), GArb(p1a)), TWO)
        dOverD = b_div(dHiPt.lowerBall(), dhB)
        g0Lo = GValEncl(p0a, p0b).lowerBall()
        g1Lo = GValEncl(p1a, p1b).lowerBall()
        spLo = b_add(b_mul(al, g1Lo), b_mul(b_sub(ONE, al), g0Lo))
        dLoC = b_mul(dlB, dOverD)
        shHi = shEnclNonneg(p0a, p0b, p1a, p1b).upperBall()
        lbDir = b_div(b_mul(b_mul(dOverS2Arb(dlB), dOverD), b_add(spLo, b_mul(lam, dLoC))), b_sq(shHi))
        return b_pos(dOverD) and b_pos(shHi) and b_lt(mu, lbDir)
    elif tag == 1:
        if not b_lt(p0b, p1a):
            return False
        uLo, uHi = b_sub(ONE, p0b), b_sub(ONE, p0a)
        vLo, vHi = b_sub(ONE, p1b), b_sub(ONE, p1a)
        kdUv = KdAbArb(b_hull(vLo, vHi), b_hull(uLo, uHi), dhB)
        kdPq = KdAbArb(b_hull(p0a, p0b), b_hull(p1a, p1b), dhB)
        dOverDz2 = b_sub(b_add(b_mul(FOUR, kdUv.lowerBall()), b_mul(FOUR, kdPq.lowerBall())),
                         b_div(cHalf["w0Hi"], b_mul(b_sub(ONE, dhB), b_add(b_sqrtNonneg(uLo), b_sqrtNonneg(vLo)))))
        g0Lo = GValEncl(p0a, p0b).lowerBall()
        g1Lo = GValEncl(p1a, p1b).lowerBall()
        spLo = b_add(b_mul(al, g1Lo), b_mul(b_sub(ONE, al), g0Lo))
        dLoC = ZERO if b_exactEq(dlB, ZERO) else b_mul(b_mul(dlB, b_sub(ONE, dlB)), b_mul(b_sq(b_sub(p1a, p0b)), dOverDz2))
        shZ1 = b_div(shEnclNonneg(p0a, p0b, p1a, p1b).upperBall(), b_sub(p1a, p0b)).upperBall()
        shZ2 = b_add(
            b_sub(b_div(ONE, b_mul(cL, b_add(b_sqrtNonneg(uLo), b_sqrtNonneg(vLo)))),
                  b_div(ONE, b_mul(cL, b_add(b_sqrtNonneg(p0b), b_sqrtNonneg(p1b))))),
            b_sub(ONE, b_div(GDerivPt(uHi).lowerBall(), fourL))
        ).upperBall()
        shZ = b_min(shZ1, shZ2)
        lbK = b_div(b_mul(b_mul(b_div(KOdeArb(dlB), FOUR), dOverDz2), b_add(spLo, b_mul(lam, dLoC))), b_sq(shZ))
        return b_pos(dOverDz2) and b_pos(shZ) and b_lt(mu, lbK)
    return False


def checkReg4aLeaf(al: B, mu: B, ma: B, mb: B, za: B, zb: B, dlB: B, dhB: B, tag: int) -> bool:
    mm = b_midPt(ma, mb)
    zm = b_midPt(za, zb)
    hm = b_max(b_sub(mb, mm), b_sub(mm, ma))
    hz = b_max(b_sub(zb, zm), b_sub(zm, za))
    p0Lo = b_sub(ma, b_div(zb, TWO))
    p0Hi = b_sub(mb, b_div(za, TWO))
    p1Lo = b_add(ma, b_div(za, TWO))
    p1Hi = b_add(mb, b_div(zb, TWO))
    wIv = b_hull(p0Lo, p1Hi)
    if not (b_pos(p0Lo) and b_lt(p1Hi, ONE) and b_pos(zm) and b_pos(dhB)):
        return False
    if tag == 0:
        p0m = b_sub(mm, b_div(zm, TWO))
        p1m = b_add(mm, b_div(zm, TWO))
        g0m, g1m = GArb(p0m), GArb(p1m)
        fzm = b_div(b_sub(b_sub(b_add(GArb(b_add(p0m, b_mul(dhB, zm))), GArb(b_sub(p1m, b_mul(dhB, zm)))), g0m), g1m),
                    b_mul(b_mul(TWO, dhB), b_sq(zm)))
        spm = b_add(b_mul(al, g1m), b_mul(b_sub(ONE, al), g0m))
        shzm = b_div(b_sub(b_sub(p1m, b_div(g1m, fourL)), b_sub(p0m, b_div(g0m, fourL))), zm)
        ds2LoB = dOverS2Arb(dlB)
        qm = b_sub(b_mul(ds2LoB, b_mul(fzm, spm)), b_mul(mu, b_sq(shzm)))
        if not b_pos(qm):
            return False
        tw = GTaylor4(wIv)
        gppIv = b_mul(TWO, tw.c2)
        g3Iv = b_mul(SIX, tw.c3)
        g4Abs = b_mul(ofInt(24), tw.c4).absMax()
        g3Abs = g3Iv.absMax()
        negGppHalf = b_div(b_neg(gppIv), TWO)
        fzIv = b_hull(b_mul(b_sub(ONE, dhB), negGppHalf), negGppHalf)
        gpW = GDerivSafe(p0Lo, p1Hi)
        shzIv = b_sub(ONE, b_div(gpW, fourL))
        spIv = b_add(b_mul(al, GValEncl(p1Lo, p1Hi)), b_mul(b_sub(ONE, al), GValEncl(p0Lo, p0Hi)))
        negG3Half = b_div(b_neg(g3Iv), TWO)
        dFzDm = b_hull(b_mul(b_sub(ONE, dhB), negG3Half), negG3Half)
        dFzDzRad = b_mul(b_div(zb, ofInt(24)), g4Abs)
        dFzDz = b_hull(b_neg(dFzDzRad), dFzDzRad)
        dShzDm = b_div(b_neg(gppIv), fourL)
        dShzDzRad = b_mul(b_div(zb, b_mul(ofInt(48), cL)), g3Abs)
        dShzDz = b_hull(b_neg(dShzDzRad), dShzDzRad)
        gp0 = GDerivSafe(p0Lo, p0Hi)
        gp1 = GDerivSafe(p1Lo, p1Hi)
        dSpDm = b_add(b_mul(al, gp1), b_mul(b_sub(ONE, al), gp0))
        dSpDz = b_div(b_sub(b_mul(al, gp1), b_mul(b_sub(ONE, al), gp0)), TWO)
        dQDm = b_sub(b_mul(ds2LoB, b_add(b_mul(dFzDm, spIv), b_mul(fzIv, dSpDm))),
                     b_mul(b_mul(TWO, mu), b_mul(shzIv, dShzDm)))
        dQDz = b_sub(b_mul(ds2LoB, b_add(b_mul(dFzDz, spIv), b_mul(fzIv, dSpDz))),
                     b_mul(b_mul(TWO, mu), b_mul(shzIv, dShzDz)))
        rad = b_add(b_mul(dQDm.absMax(), hm), b_mul(dQDz.absMax(), hz))
        return b_pos(b_sub(qm.lowerBall(), rad))
    elif tag == 1:
        if b_le(p1Hi, ofRat(1, 16)):
            twS = b_hull(b_sqrt(p0Lo), b_sqrt(p1Hi))
            pj0, pj1, pj2 = psiJet(twS)
            w0d = b_div(b_add(b_add(b_mul(THREE, pj0), b_mul(b_mul(FIVE, twS), pj1)), b_mul(b_sq(twS), pj2)), FOUR)
            m20 = b_div(w0d.lowerBall(), b_mul(TWO, b_sqrt(p1Hi)))
        else:
            m20 = b_div(b_neg(GJet(wIv)[2]).lowerBall(), TWO)
        sh0 = b_sub(ONE, b_div(GDerivPt(p1Hi).lowerBall(), fourL))
        gWLo = GValEncl(p0Lo, p1Hi).lowerBall()
        lb0 = b_div(b_mul(b_div(KOdeArb(dlB), FOUR), b_mul(m20, gWLo)), b_sq(sh0))
        return b_pos(m20) and b_pos(sh0) and b_pos(gWLo) and b_lt(mu, lb0)
    return False


def checkReg4bLeaf(al: B, mu: B, lam: B, p0a: B, p0b: B, p1a: B, p1b: B, dlB: B, dhB: B, tag: int) -> bool:
    if tag == 0:
        return b_le(p1b, p0a)
    elif tag == 1:
        zMaxBox = b_sub(p1b, p0a)
        mMinBox = b_div(b_add(p0a, p1a), TWO)
        mMaxBox = b_div(b_add(p0b, p1b), TWO)
        inMid = b_le(ofRat(1, 8), mMinBox) and b_le(mMaxBox, ofRat(7, 8)) and b_le(zMaxBox, ofRat(1, 16))
        inHi  = b_le(ofRat(1, 32), mMinBox) and b_le(mMaxBox, ofRat(31, 32)) and b_le(zMaxBox, ofRat(1, 128))
        inSm  = b_le(ofRat(3, 1024), mMinBox) and b_le(mMaxBox, ofRat(1009, 1024)) and b_le(zMaxBox, ofRat(1, 512))
        return inMid or inHi or inSm
    elif tag == 2:
        if not (b_lt(p0b, p1a) and b_nonneg(p0a) and b_le(p1b, ONE) and b_pos(dhB)):
            return False
        zPt = b_sub(p1a, p0b)
        dHiPt = b_div(b_sub(b_sub(b_add(GArb(b_add(p0b, b_mul(dhB, zPt))), GArb(b_sub(p1a, b_mul(dhB, zPt)))), GArb(p0b)), GArb(p1a)), TWO)
        dOverD = b_div(dHiPt.lowerBall(), dhB)
        g0Lo = GValEncl(p0a, p0b).lowerBall()
        g1Lo = GValEncl(p1a, p1b).lowerBall()
        spLo = b_add(b_mul(al, g1Lo), b_mul(b_sub(ONE, al), g0Lo))
        dLoVal = ZERO if b_exactEq(dlB, ZERO) else b_mul(dlB, dOverD)
        shHi = shEnclNonneg(p0a, p0b, p1a, p1b).upperBall()
        lbOff = b_div(b_mul(b_mul(dOverS2Arb(dlB), dOverD), b_add(spLo, b_mul(lam, dLoVal))), b_sq(shHi))
        return b_pos(dOverD) and b_pos(shHi) and b_lt(mu, lbOff)
    elif tag == 3:
        if not (b_lt(p0b, p1a) and b_pos(p0a) and b_lt(p1b, ONE) and b_pos(dhB)):
            return False
        p0m = b_midPt(p0a, p0b)
        p1m = b_midPt(p1a, p1b)
        h0 = b_max(b_sub(p0b, p0m), b_sub(p0m, p0a))
        h1 = b_max(b_sub(p1b, p1m), b_sub(p1m, p1a))
        zm = b_sub(p1m, p0m)
        g0m, g1m = GArb(p0m), GArb(p1m)
        fm = b_div(b_sub(b_sub(b_add(GArb(b_add(p0m, b_mul(dhB, zm))), GArb(b_sub(p1m, b_mul(dhB, zm)))), g0m), g1m), b_mul(TWO, dhB))
        cLam = ZERO if b_exactEq(dlB, ZERO) else b_mul(lam, dlB)
        spm = b_add(b_mul(al, g1m), b_mul(b_sub(ONE, al), g0m))
        tm  = b_add(spm, b_mul(cLam, fm))
        shm = b_sub(b_sub(p1m, b_div(g1m, fourL)), b_sub(p0m, b_div(g0m, fourL)))
        ds2LoB = dOverS2Arb(dlB)
        pm = b_sub(b_mul(ds2LoB, b_mul(fm, tm)), b_mul(mu, b_sq(shm)))
        if not b_pos(pm):
            return False
        zPt = b_sub(p1a, p0b)
        dHiPt = b_div(b_sub(b_sub(b_add(GArb(b_add(p0b, b_mul(dhB, zPt))), GArb(b_sub(p1a, b_mul(dhB, zPt)))), GArb(p0b)), GArb(p1a)), TWO)
        dOverD = b_div(dHiPt.lowerBall(), dhB)
        zHiB = b_sub(p1b, p0a)
        zIv  = b_hull(zPt, zHiB)
        fHi = b_div(b_sub(b_sub(b_add(GArb(b_add(p0a, b_mul(dhB, zHiB))), GArb(b_sub(p1b, b_mul(dhB, zHiB)))), GArb(p0a)), GArb(p1b)), b_mul(TWO, dhB))
        fIv = b_hull(dOverD, fHi.upperBall())
        g0Iv = GValEncl(p0a, p0b)
        g1Iv = GValEncl(p1a, p1b)
        spIv = b_add(b_mul(al, g1Iv), b_mul(b_sub(ONE, al), g0Iv))
        shIv = shEnclNonneg(p0a, p0b, p1a, p1b)
        pdLo  = b_add(b_mul(b_sub(ONE, dhB), p0a), b_mul(dhB, p1a)).lowerBall()
        pdHi  = b_add(b_mul(b_sub(ONE, dhB), p0b), b_mul(dhB, p1b)).upperBall()
        p1dLo = b_add(b_mul(dhB, p0a), b_mul(b_sub(ONE, dhB), p1a)).lowerBall()
        p1dHi = b_add(b_mul(dhB, p0b), b_mul(b_sub(ONE, dhB), p1b)).upperBall()
        gpPd  = GDerivSafe(pdLo, pdHi)
        gpP1d = GDerivSafe(p1dLo, p1dHi)
        gp0   = GDerivSafe(p0a, p0b)
        gp1   = GDerivSafe(p1a, p1b)
        dF0Direct = b_div(b_sub(b_add(b_mul(b_sub(ONE, dhB), gpPd), b_mul(dhB, gpP1d)), gp0), b_mul(TWO, dhB))
        dF1Direct = b_div(b_sub(b_add(b_mul(dhB, gpPd), b_mul(b_sub(ONE, dhB), gpP1d)), gp1), b_mul(TWO, dhB))
        gpp0 = GJet(b_hull(p0a, pdHi))[2]
        gpp1 = GJet(b_hull(p1dLo, p1b))[2]
        dF0Mvt = b_div(b_sub(b_add(b_mul(zIv, gpp0), gpP1d), gpPd), TWO)
        dF1Mvt = b_div(b_sub(b_add(b_mul(b_neg(zIv), gpp1), gpPd), gpP1d), TWO)
        dF0 = dF0Mvt if (dF0Mvt.ok and b_lt(dF0Mvt.absMax(), dF0Direct.absMax())) else dF0Direct
        dF1 = dF1Mvt if (dF1Mvt.ok and b_lt(dF1Mvt.absMax(), dF1Direct.absMax())) else dF1Direct
        ftFac = b_add(spIv, b_mul(b_mul(TWO, cLam), fIv))
        dP0 = b_add(b_mul(ds2LoB, b_add(b_mul(dF0, ftFac), b_mul(fIv, b_mul(b_sub(ONE, al), gp0)))),
                    b_mul(b_mul(TWO, mu), b_mul(shIv, b_sub(ONE, b_div(gp0, fourL)))))
        dP1 = b_sub(b_mul(ds2LoB, b_add(b_mul(dF1, ftFac), b_mul(fIv, b_mul(al, gp1)))),
                    b_mul(b_mul(TWO, mu), b_mul(shIv, b_sub(ONE, b_div(gp1, fourL)))))
        rad = b_add(b_mul(dP0.absMax(), h0), b_mul(dP1.absMax(), h1))
        return b_pos(dOverD) and b_pos(b_sub(pm.lowerBall(), rad))
    return False


def evalC2Str(leafFn, a0: B, b0: B, a1: B, b1: B, a2: B, b2: B, opsStr: str) -> bool:
    stk = [(a0, b0, a1, b1, a2, b2)]
    idx = 0
    n = len(opsStr)
    while idx < n:
        if not stk:
            return False
        x0, y0, x1, y1, x2, y2 = stk.pop()
        c = opsStr[idx]
        idx += 1
        if c == 'X':
            m0 = b_midPt(x0, y0)
            stk.append((m0, y0, x1, y1, x2, y2))
            stk.append((x0, m0, x1, y1, x2, y2))
        elif c == 'Y':
            m1 = b_midPt(x1, y1)
            stk.append((x0, y0, m1, y1, x2, y2))
            stk.append((x0, y0, x1, m1, x2, y2))
        elif c == 'Z':
            m2 = b_midPt(x2, y2)
            stk.append((x0, y0, x1, y1, m2, y2))
            stk.append((x0, y0, x1, y1, x2, m2))
        elif c in ('0', '1', '2', '3'):
            if not leafFn(x0, y0, x1, y1, x2, y2, ord(c) - 48):
                return False
        else:
            return False
    return len(stk) == 0


# ===========================================================================
# Check4Eval (mirrors YuHalf/Cert/Check4Eval.lean)
# ===========================================================================
def uOfNat32(uN: int) -> B:
    return B(CO + (uN << 64), 0, True)


def csCoeffs(u1: B, u2: B, sLo: B, sHi: B, al: B, mu: B, lam: B):
    if not (b_pos(u1) and b_lt(u1, ONE) and b_pos(u2) and b_lt(u2, ONE)):
        return None
    t1 = b_sqrt(b_sub(ONE, b_sq(u1)))
    t2 = b_sqrt(b_sub(ONE, b_sq(u2)))
    rml = b_sqrt(b_div(mu, lam))
    c01, c02 = b_mul(rml, u1), b_mul(rml, u2)
    shLo, shHi = b_div(sLo, fourL), b_div(sHi, fourL)
    twoLam = b_mul(TWO, lam)
    omAl = b_sub(ONE, al)
    d1 = b_div(b_sub(ONE, t1), twoLam)
    d2 = b_div(b_sub(ONE, t2), twoLam)
    c1Hi1 = b_sub(b_sub(HALF, b_mul(al, d1)), b_mul(shHi, c01))
    c1Hi2 = b_sub(b_sub(HALF, b_mul(al, d2)), b_mul(shHi, c02))
    c2Lo1 = b_add(b_sub(HALF, b_mul(omAl, d1)), b_mul(shLo, c01))
    c2Lo2 = b_add(b_sub(HALF, b_mul(omAl, d2)), b_mul(shLo, c02))
    if not (b_pos(c1Hi1) and b_pos(c1Hi2) and b_pos(c2Lo1) and b_pos(c2Lo2)):
        return None
    c1Lo1 = b_sub(b_sub(HALF, b_mul(al, d1)), b_mul(shLo, c01))
    c1Lo2 = b_sub(b_sub(HALF, b_mul(al, d2)), b_mul(shLo, c02))
    c2Hi1 = b_add(b_sub(HALF, b_mul(omAl, d1)), b_mul(shHi, c01))
    c2Hi2 = b_add(b_sub(HALF, b_mul(omAl, d2)), b_mul(shHi, c02))
    aLo = b_sqrt(b_mul(c1Lo1, c2Lo2))
    bLo = b_sqrt(b_mul(c2Lo1, c1Lo2))
    aHi = b_sqrt(b_mul(c1Hi1, c2Hi2))
    bHi = b_sqrt(b_mul(c2Hi1, c1Hi2))
    c0  = b_sqrt(b_mul(c01, c02))
    return (aLo, bLo, aHi, bHi, c0)


def quadMinSym(h0: B, h1: B, l2: B, h: B) -> B:
    q2 = b_div(l2, TWO)
    q2h2 = b_mul(q2, b_sq(h))
    vL = b_add(b_sub(h0, b_mul(h1, h)), q2h2)
    vR = b_add(b_add(h0, b_mul(h1, h)), q2h2)
    best = b_min(vL, vR)
    if b_pos(q2):
        tv = b_div(b_neg(h1), l2)
        if b_lt(tv, b_neg(h)) or b_lt(h, tv):
            return best
        return b_min(best, b_sub(h0, b_div(b_sq(h1), b_mul(TWO, l2))))
    if b_nonpos(q2):
        return best
    tIv = b_hull(b_neg(h), h)
    return b_min(best, b_add(h0, b_mul(tIv, b_add(h1, b_mul(q2, tIv)))))


def evalHLinePairPos(cA: B, cB: B, cM: B, hC: B, scM: B, sdcM: B, d2C: B, alphaX: B, betaX: B, aLo: B, bLo: B, aHi: B, bHi: B, c0: B) -> bool:
    xM = b_add(b_mul(alphaX, cM), betaX)
    halfXM = b_div(xM, TWO)
    upM = b_add(cM, halfXM)
    umM = b_sub(cM, halfXM)
    supM, sdupM = SValDerivPt(upM)
    sumM, sdumM = SValDerivPt(umM)
    c0xM = b_mul(c0, xM)
    hMLo = b_sub(b_add(b_add(b_mul(aLo, supM), b_mul(bLo, sumM)), c0xM), scM)
    hMHi = b_sub(b_add(b_add(b_mul(aHi, supM), b_mul(bHi, sumM)), c0xM), scM)
    if not (b_pos(hMLo) and b_pos(hMHi)):
        return False
    xCA = b_div(b_add(b_mul(alphaX, cA), betaX), TWO)
    xCB = b_div(b_add(b_mul(alphaX, cB), betaX), TWO)
    upLo = b_add(cA, xCA)
    upHi = b_add(cB, xCB)
    umLo = b_sub(cA, xCA)
    umHi = b_sub(cB, xCB)
    umA = b_min(umLo, umHi)
    umB = b_max(umLo, umHi)
    sp = b_add(ONE, b_div(alphaX, TWO))
    sm = b_sub(ONE, b_div(alphaX, TWO))
    spSdup = b_mul(sp, sdupM)
    smSdum = b_mul(sm, sdumM)
    c0Al = b_mul(c0, alphaX)
    hpMLo = b_sub(b_add(b_add(b_mul(aLo, spSdup), b_mul(bLo, smSdum)), c0Al), sdcM)
    hpMHi = b_sub(b_add(b_add(b_mul(aHi, spSdup), b_mul(bHi, smSdum)), c0Al), sdcM)
    d2P = SD2Encl(upLo, upHi)
    d2M = SD2Encl(umA, umB)
    sp2D2P = b_mul(b_sq(sp), d2P)
    sm2D2M = b_mul(b_sq(sm), d2M)
    l2Lo = b_sub(b_add(b_mul(aLo, sp2D2P), b_mul(bLo, sm2D2M)), d2C).lowerBall()
    l2Hi = b_sub(b_add(b_mul(aHi, sp2D2P), b_mul(bHi, sm2D2M)), d2C).lowerBall()
    return b_pos(quadMinSym(hMLo, hpMLo, l2Lo, hC)) and b_pos(quadMinSym(hMHi, hpMHi, l2Hi, hC))


def checkC4Leaf(sLo: B, sHi: B, al: B, mu: B, lam: B, atSlope: B, btInt: B, xBot: B, cA: B, cB: B, thA: B, thB: B, u1N: int, u2N: int) -> bool:
    u1, u2 = uOfNat32(u1N), uOfNat32(u2N)
    cc = csCoeffs(u1, u2, sLo, sHi, al, mu, lam)
    if cc is None:
        return False
    aLo, bLo, aHi, bHi, c0 = cc
    cM = b_midPt(cA, cB)
    hC = b_max(b_sub(cB, cM), b_sub(cM, cA))
    scM, sdcM = SValDerivPt(cM)
    d2C = SD2Encl(cA, cB)
    alA = b_mul(thA, atSlope)
    beA = b_add(b_mul(xBot, b_sub(ONE, thA)), b_mul(thA, btInt))
    if not evalHLinePairPos(cA, cB, cM, hC, scM, sdcM, d2C, alA, beA, aLo, bLo, aHi, bHi, c0):
        return False
    alB = b_mul(thB, atSlope)
    beB = b_add(b_mul(xBot, b_sub(ONE, thB)), b_mul(thB, btInt))
    return evalHLinePairPos(cA, cB, cM, hC, scM, sdcM, d2C, alB, beB, aLo, bLo, aHi, bHi, c0)


def evalC4Str(leafFn, cLo: B, cHi: B, opsStr: str) -> bool:
    stk = [(cLo, cHi, ZERO, ONE)]
    idx = 0
    n = len(opsStr)
    while idx < n:
        if not stk:
            return False
        cA, cB, thA, thB = stk.pop()
        c = opsStr[idx]
        idx += 1
        if c == 'C':
            cM = b_midPt(cA, cB)
            stk.append((cM, cB, thA, thB))
            stk.append((cA, cM, thA, thB))
        elif c == 'T':
            thM = b_midPt(thA, thB)
            stk.append((cA, cB, thM, thB))
            stk.append((cA, cB, thA, thM))
        elif c == 'L':
            if idx + 16 > n:
                return False
            u1N = int(opsStr[idx:idx+8], 16)
            u2N = int(opsStr[idx+8:idx+16], 16)
            idx += 16
            if not leafFn(cA, cB, thA, thB, u1N, u2N):
                return False
        else:
            return False
    return len(stk) == 0


def segSpec(segIdx: int):
    if segIdx == 0:
        return (TWO, ZERO, [
            (ofRat(1, 512), ofRat(1, 256)),
            (ofRat(1, 256), ofRat(1, 128)),
            (ofRat(1, 128), ofRat(1, 64)),
            (ofRat(1, 64),  ofRat(1, 32)),
            (ofRat(1, 32),  ofRat(1, 16)),
        ])
    elif segIdx == 1:
        return (ONE, ofRat(1, 16), [
            (ofRat(1, 16), ofRat(1, 8)),
            (ofRat(1, 8),  ofRat(3, 16)),
            (ofRat(3, 16), ofRat(1, 4)),
            (ofRat(1, 4),  ofRat(5, 16)),
        ])
    else:
        return (ZERO, ofRat(3, 8), [
            (ofRat(5, 16), ofRat(3, 8)),
            (ofRat(3, 8),  ofRat(1, 2)),
        ])
