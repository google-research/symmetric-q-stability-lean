#!/usr/bin/env python3
# Copyright 2026 Google LLC
# Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
"""Generate YuHalf/Cert/YTable.lean and YuHalf/Cert/Data/YTabValid0..5.lean,
and bit-exact verify all 2,615 Check4 trees across all 153 C4 shards."""

import glob
import os
import re
import sys
import time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from ball96_sim import (
    B, CS, CO, ZERO, ONE, TWO, SIX, HALF, PI, SQRT_PI,
    nsub, ofRat, b_hull, b_max, b_min,
    b_add, b_neg, b_sub, b_mul, b_sq, b_div,
    b_sqrt, b_exactEq, b_midPt, b_pos, b_nonneg, b_lt, b_le, b_nonpos,
)
from eval_sim import (
    cA1, cA2, fourL, xSmallRatio, sArb,
    erfInt32, expNeg32, newtonErfGuess96,
    YValDerivLeft, SValPt,
)

# Pre-evaluated ProfileEval constants (matching ProfileEval.lean fast* constants)
y1Pair = YValDerivLeft(cA1)
y2Pair = YValDerivLeft(cA2)
cY1, cY1p = y1Pair
cY2, cY2p = y2Pair
wY1 = b_sub(cY1, b_mul(cA1, cY1p))
wY2 = b_sub(cY2, b_mul(cA2, cY2p))
rhoIso = b_div(wY2, b_sub(wY2, wY1))
kap0Iso = b_add(cY2p, b_mul(rhoIso, b_sub(cY1p, cY2p)))
twoPi = b_mul(TWO, PI)
twoPiRho = b_mul(twoPi, rhoIso)
sqrtPiHalf = b_div(SQRT_PI, TWO)
twoSqrtPi = b_mul(TWO, SQRT_PI)
c3_1024 = ofRat(3, 1024)
c9_256 = ofRat(9, 256)
c41_256 = ofRat(41, 256)


def b_subball(a: B, b: B) -> bool:
    """True iff b.ok and (a.ok and a is enclosed in b)."""
    return a.ok and b.ok and (b.M + a.R <= a.M + b.R) and (a.M + a.R <= b.M + b.R)


def y_at_with_witness(p: B):
    """Compute (Y, Y', eLoM, eHiM) matching yAtWithWitness in Lean."""
    if b_exactEq(p, HALF):
        return ONE, ZERO, CO, CO
    T = b_mul(sqrtPiHalf, b_sub(ONE, b_mul(TWO, p)))
    tLo = T.lowerBall()
    tHi = T.upperBall()
    pad = 1 << 54
    narrow = not (1 << 50 < T.R)
    gLo = CO + newtonErfGuess96(tLo)
    gHi = gLo if narrow else (CO + newtonErfGuess96(tHi))
    eLoM = max(CO, nsub(gLo, pad))
    eHiM = min(CO + (CS << 1), gHi + pad)
    eLo = B(eLoM, 0, T.ok)
    eHi = B(eHiM, 0, T.ok)
    okB = (b_nonneg(eLo) and b_le(eLo, eHi) and b_le(eHi, TWO)
           and b_le(erfInt32(eLo), tLo) and b_le(tHi, erfInt32(eHi)))
    assert okB, f"Bracket failed at p={p}"
    e = b_hull(B(eLoM, 0, okB), B(eHiM, 0, okB))
    y = expNeg32(b_sq(e))
    yp = b_mul(twoSqrtPi, e)
    return y, yp, eLoM, eHiM


def y_d3_pt(y: B, d: B) -> B:
    return b_div(b_mul(twoPi, d), b_sq(y))


def build_cells():
    """Build 2,745 cells covering [127/32768, 1/2]:
      Tier 0: 1025 cells on [127/32768, 9/256], h = 2^-15
      Tier 1: 1024 cells on [9/256, 41/256],   h = 2^-13
      Tier 2:  696 cells on [41/256, 1/2],     h = 2^-11
    """
    specs = []
    pad96 = 4096
    half96 = CS >> 1
    # Tier 0: i in 0..1024, h = 2^-15 (step in 2^96 units is 2^81)
    for i in range(1025):
        lo96 = ((127 + i) << 81) - pad96
        hi96 = ((128 + i) << 81) + pad96
        m96 = (255 + 2 * i) << 80
        specs.append((0, i, B(CO + lo96, 0, True), B(CO + hi96, 0, True), B(CO + m96, 0, True)))
    # Tier 1: i in 0..1023, h = 2^-13 (step is 2^83)
    for i in range(1024):
        lo96 = ((288 + i) << 83) - pad96
        hi96 = ((289 + i) << 83) + pad96
        m96 = (577 + 2 * i) << 82
        specs.append((1, i, B(CO + lo96, 0, True), B(CO + hi96, 0, True), B(CO + m96, 0, True)))
    # Tier 2: i in 0..695, h = 2^-11 (step is 2^85)
    for i in range(696):
        lo96 = ((328 + i) << 85) - pad96
        hi96 = min(half96, ((329 + i) << 85) + pad96)
        m96 = (657 + 2 * i) << 84
        specs.append((2, i, B(CO + lo96, 0, True), B(CO + hi96, 0, True), B(CO + m96, 0, True)))

    knot_cache = {}
    def eval_pt(pt: B):
        if pt not in knot_cache:
            knot_cache[pt] = y_at_with_witness(pt)
        return knot_cache[pt]

    cells = []
    for tier, idx, pLo, pHi, pM in specs:
        ym, dm, eMLo, eMHi = eval_pt(pM)
        yLo, dLo, eLLo, eLHi = eval_pt(pLo)
        yHi, dHi, eHLo, eHHi = eval_pt(pHi)
        c2 = b_neg(b_div(PI, ym))
        d3Ref = b_hull(y_d3_pt(yHi, dHi), y_d3_pt(yLo, dLo))
        c3Iv = b_div(d3Ref, SIX)
        d2Iv = b_div(d3Ref, TWO)
        assert b_lt(c3_1024, pLo) and b_le(pLo, pM) and b_le(pM, pHi) and b_le(pHi, HALF)
        assert b_subball(ym, ym) and b_subball(dm, dm)
        assert b_subball(b_neg(b_div(PI, ym)), c2)
        assert b_subball(b_div(d3Ref, SIX), c3Iv)
        assert b_subball(b_div(d3Ref, TWO), d2Iv)
        cells.append({
            "tier": tier, "idx": idx,
            "pLo": pLo, "pHi": pHi, "pM": pM,
            "ym": ym, "dm": dm, "c2": c2, "c3Iv": c3Iv, "d2Iv": d2Iv,
            "wit": (eMLo, eMHi, eLLo, eLHi, eHLo, eHHi),
        })
    return cells


class YTabSim:
    def __init__(self, cells):
        self.t0 = [c for c in cells if c["tier"] == 0]
        self.t1 = [c for c in cells if c["tier"] == 1]
        self.t2 = [c for c in cells if c["tier"] == 2]
        assert len(self.t0) == 1025 and len(self.t1) == 1024 and len(self.t2) == 696

    def lookup(self, p: B):
        off96 = nsub(p.M, CO)
        if b_lt(p, c9_256):
            idx = min(1024, nsub(off96 >> 81, 127))
            return self.t0[idx]
        elif b_lt(p, c41_256):
            idx = min(1023, nsub(off96 >> 83, 288))
            return self.t1[idx]
        else:
            idx = min(695, nsub(off96 >> 85, 328))
            return self.t2[idx]

    def y_val_deriv_tab(self, p: B):
        if b_exactEq(p, HALF):
            return ONE, ZERO
        cell = self.lookup(p)
        okDom = b_le(cell["pLo"], p) and b_le(p, cell["pHi"])
        d = b_sub(p, cell["pM"])
        yRaw = b_add(cell["ym"], b_mul(d, b_add(cell["dm"], b_mul(d, b_add(cell["c2"], b_mul(d, cell["c3Iv"]))))))
        ypRaw = b_add(cell["dm"], b_mul(d, b_add(b_mul(TWO, cell["c2"]), b_mul(d, cell["d2Iv"]))))
        return B(yRaw.M, yRaw.R, okDom and yRaw.ok), B(ypRaw.M, ypRaw.R, okDom and ypRaw.ok)

    def y_val_left_tab(self, p: B) -> B:
        return self.y_val_deriv_tab(p)[0]

    def s_val_deriv_exact_pt_tab(self, p0: B):
        okPt = p0.ok and (p0.R == 0) and b_nonneg(p0) and b_le(p0, ONE)
        isRight = b_lt(HALF, p0)
        p = b_sub(ONE, p0) if isRight else p0
        if b_exactEq(p, ZERO):
            sv, sdv0 = ZERO, kap0Iso
        elif b_exactEq(p, HALF):
            sv, sdv0 = ONE, ZERO
        elif b_le(p, cA1):
            sv, sdv0 = b_mul(kap0Iso, p), kap0Iso
        else:
            yv, ydv = self.y_val_deriv_tab(p)
            if b_le(cA2, p):
                sv, sdv0 = yv, ydv
            else:
                sv = b_sub(b_mul(kap0Iso, p), b_mul(rhoIso, b_sub(b_add(cY1, b_mul(cY1p, b_sub(p, cA1))), yv)))
                sdv0 = b_sub(kap0Iso, b_mul(rhoIso, b_sub(cY1p, ydv)))
        sdv = b_neg(sdv0) if isRight else sdv0
        return B(sv.M, sv.R, okPt and sv.ok), B(sdv.M, sdv.R, okPt and sdv.ok)

    def s_direct_left_tab(self, isRight: bool, p: B):
        """Direct single-call enclosure when p is certified inside [0, a1], [a1, a2], or [a2, 1/2]."""
        if b_le(p, cA1):
            sv, sdv0 = b_mul(kap0Iso, p), kap0Iso
        else:
            yv, ydv = self.y_val_deriv_tab(p)
            if b_le(cA2, p):
                sv, sdv0 = yv, ydv
            else:
                sv = b_sub(b_mul(kap0Iso, p), b_mul(rhoIso, b_sub(b_add(cY1, b_mul(cY1p, b_sub(p, cA1))), yv)))
                sdv0 = b_sub(kap0Iso, b_mul(rhoIso, b_sub(cY1p, ydv)))
        sdv = b_neg(sdv0) if isRight else sdv0
        return sv, sdv

    def s_val_deriv_pt_tab(self, c: B):
        # Fast interior single-call path when c lies inside one smooth piece!
        if b_nonneg(c) and b_le(c, HALF):
            if b_le(c, cA1) or (b_le(cA1, c) and b_le(c, cA2)) or (b_le(cA2, c) and b_le(c, HALF)):
                return self.s_direct_left_tab(False, c)
        if b_le(HALF, c) and b_le(c, ONE):
            p = b_sub(ONE, c)
            if b_nonneg(p) and (b_le(p, cA1) or (b_le(cA1, p) and b_le(p, cA2)) or (b_le(cA2, p) and b_le(p, HALF))):
                return self.s_direct_left_tab(True, p)
        cl = c.lower01()
        ch = c.upper01()
        if b_exactEq(cl, ch):
            return self.s_val_deriv_exact_pt_tab(cl)
        pl = self.s_val_deriv_exact_pt_tab(cl)
        ph = self.s_val_deriv_exact_pt_tab(ch)
        lo = b_min(pl[0], ph[0])
        hi = ONE if (b_lt(cl, HALF) and b_lt(HALF, ch)) else b_max(pl[0], ph[0])
        return b_hull(lo, hi), b_hull(ph[1], pl[1])

    def sd2_encl_tab(self, uLo: B, uHi: B) -> B:
        ul = uLo.lower01()
        uh = uHi.upper01()
        okOrd = b_le(ul, uh)
        if b_le(uh, HALF):
            wLo, wHi = ul, uh
        elif b_le(HALF, ul):
            wLo, wHi = b_sub(ONE, uh).lower01(), b_sub(ONE, ul).upper01()
        else:
            wLo, wHi = b_min(ul, b_sub(ONE, uh).lower01()).lower01(), HALF
        isPt = b_exactEq(wLo, wHi)
        hasCur = False
        cur = B(0, 0, False)

        def merge_init(nxt: B):
            nonlocal hasCur, cur
            cur = b_hull(cur, nxt) if hasCur else nxt
            hasCur = True

        if b_lt(wLo, cA1) or (isPt and b_exactEq(wLo, cA1)):
            merge_init(ZERO)
        if (b_lt(wLo, cA2) and b_lt(cA1, wHi)) or (isPt and (b_exactEq(wLo, cA1) or b_exactEq(wLo, cA2))):
            pLo = b_max(wLo, cA1).lower01()
            pHi = b_min(wHi, cA2).upper01()
            yLo = self.y_val_left_tab(pLo)
            yHi = yLo if b_exactEq(pLo, pHi) else self.y_val_left_tab(pHi)
            merge_init(b_hull(b_neg(b_div(twoPiRho, yLo)), b_neg(b_div(twoPiRho, yHi))))
        if b_lt(cA2, wHi) or (isPt and b_exactEq(wHi, cA2)):
            pLo = b_max(wLo, cA2).lower01()
            pHi = wHi.upper01()
            yLo = self.y_val_left_tab(pLo)
            yHi = ONE if b_exactEq(pHi, HALF) else (yLo if b_exactEq(pLo, pHi) else self.y_val_left_tab(pHi))
            merge_init(b_hull(b_neg(b_div(twoPi, yLo)), b_neg(b_div(twoPi, yHi))))
        return B(cur.M, cur.R, hasCur and okOrd and cur.ok)


def quad_min_sym(h0: B, h1: B, l2: B, h: B) -> B:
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


def eval_hline_pair_pos(sim: YTabSim, cA: B, cB: B, cM: B, hC: B, scM: B, sdcM: B, d2C: B,
                        alphaX: B, betaX: B, aLo: B, bLo: B, aHi: B, bHi: B, c0: B) -> bool:
    xM = b_add(b_mul(alphaX, cM), betaX)
    halfXM = b_div(xM, TWO)
    supM, sdupM = sim.s_val_deriv_pt_tab(b_add(cM, halfXM))
    sumM, sdumM = sim.s_val_deriv_pt_tab(b_sub(cM, halfXM))
    c0xM = b_mul(c0, xM)
    hMLo = b_sub(b_add(b_add(b_mul(aLo, supM), b_mul(bLo, sumM)), c0xM), scM)
    hMHi = b_sub(b_add(b_add(b_mul(aHi, supM), b_mul(bHi, sumM)), c0xM), scM)
    if not (b_pos(hMLo) and b_pos(hMHi)):
        return False
    xCA = b_div(b_add(b_mul(alphaX, cA), betaX), TWO)
    xCB = b_div(b_add(b_mul(alphaX, cB), betaX), TWO)
    umLo = b_sub(cA, xCA)
    umHi = b_sub(cB, xCB)
    sp = b_add(ONE, b_div(alphaX, TWO))
    sm = b_sub(ONE, b_div(alphaX, TWO))
    spSdup = b_mul(sp, sdupM)
    smSdum = b_mul(sm, sdumM)
    c0Al = b_mul(c0, alphaX)
    hpMLo = b_sub(b_add(b_add(b_mul(aLo, spSdup), b_mul(bLo, smSdum)), c0Al), sdcM)
    hpMHi = b_sub(b_add(b_add(b_mul(aHi, spSdup), b_mul(bHi, smSdum)), c0Al), sdcM)
    d2P = sim.sd2_encl_tab(b_add(cA, xCA), b_add(cB, xCB))
    d2M = sim.sd2_encl_tab(b_min(umLo, umHi), b_max(umLo, umHi))
    sp2D2P = b_mul(b_sq(sp), d2P)
    sm2D2M = b_mul(b_sq(sm), d2M)
    l2Lo = b_sub(b_add(b_mul(aLo, sp2D2P), b_mul(bLo, sm2D2M)), d2C).lowerBall()
    l2Hi = b_sub(b_add(b_mul(aHi, sp2D2P), b_mul(bHi, sm2D2M)), d2C).lowerBall()
    return b_pos(quad_min_sym(hMLo, hpMLo, l2Lo, hC)) and b_pos(quad_min_sym(hMHi, hpMHi, l2Hi, hC))


def check_c4_leaf(sim: YTabSim, sLo: B, sHi: B, al: B, mu: B, lam: B,
                  atSlope: B, btInt: B, xBot: B, cA: B, cB: B, thA: B, thB: B,
                  u1N: int, u2N: int) -> bool:
    u1 = B(CO + (u1N << 64), 0, True)
    u2 = B(CO + (u2N << 64), 0, True)
    if not (b_pos(u1) and b_lt(u1, ONE) and b_pos(u2) and b_lt(u2, ONE)):
        return False
    t1 = b_sqrt(b_sub(ONE, b_sq(u1)))
    t2 = b_sqrt(b_sub(ONE, b_sq(u2)))
    rml = b_sqrt(b_div(mu, lam))
    c01 = b_mul(rml, u1)
    c02 = b_mul(rml, u2)
    shLo = b_div(sLo, fourL)
    shHi = b_div(sHi, fourL)
    twoLam = b_mul(TWO, lam)
    omAl = b_sub(ONE, al)
    d1 = b_div(b_sub(ONE, t1), twoLam)
    d2 = b_div(b_sub(ONE, t2), twoLam)
    c1Hi1 = b_sub(b_sub(HALF, b_mul(al, d1)), b_mul(shHi, c01))
    c1Hi2 = b_sub(b_sub(HALF, b_mul(al, d2)), b_mul(shHi, c02))
    c2Lo1 = b_add(b_sub(HALF, b_mul(omAl, d1)), b_mul(shLo, c01))
    c2Lo2 = b_add(b_sub(HALF, b_mul(omAl, d2)), b_mul(shLo, c02))
    if not (b_pos(c1Hi1) and b_pos(c1Hi2) and b_pos(c2Lo1) and b_pos(c2Lo2)):
        return False
    c1Lo1 = b_sub(b_sub(HALF, b_mul(al, d1)), b_mul(shLo, c01))
    c1Lo2 = b_sub(b_sub(HALF, b_mul(al, d2)), b_mul(shLo, c02))
    c2Hi1 = b_add(b_sub(HALF, b_mul(omAl, d1)), b_mul(shHi, c01))
    c2Hi2 = b_add(b_sub(HALF, b_mul(omAl, d2)), b_mul(shHi, c02))
    aLo = b_sqrt(b_mul(c1Lo1, c2Lo2))
    bLo = b_sqrt(b_mul(c2Lo1, c1Lo2))
    aHi = b_sqrt(b_mul(c1Hi1, c2Hi2))
    bHi = b_sqrt(b_mul(c2Hi1, c1Hi2))
    c0 = b_sqrt(b_mul(c01, c02))
    cM = b_midPt(cA, cB)
    hC = b_max(b_sub(cB, cM), b_sub(cM, cA))
    scM, sdcM = sim.s_val_deriv_pt_tab(cM)
    d2C = sim.sd2_encl_tab(cA, cB)
    alA = b_mul(thA, atSlope)
    beA = b_add(b_mul(xBot, b_sub(ONE, thA)), b_mul(thA, btInt))
    if not eval_hline_pair_pos(sim, cA, cB, cM, hC, scM, sdcM, d2C, alA, beA, aLo, bLo, aHi, bHi, c0):
        return False
    alB = b_mul(thB, atSlope)
    beB = b_add(b_mul(xBot, b_sub(ONE, thB)), b_mul(thB, btInt))
    return eval_hline_pair_pos(sim, cA, cB, cM, hC, scM, sdcM, d2C, alB, beB, aLo, bLo, aHi, bHi, c0)


def parse_tree_tokens(s: str):
    toks = re.findall(r"\.spC|\.spT|\.lf|\d+|\(|\)", s)
    pos = 0
    def parse():
        nonlocal pos
        if toks[pos] == "(":
            pos += 1
            res = parse()
            assert toks[pos] == ")"
            pos += 1
            return res
        op = toks[pos]
        pos += 1
        if op == ".lf":
            u1 = int(toks[pos]); u2 = int(toks[pos + 1]); pos += 2
            return ("lf", u1, u2)
        elif op in (".spC", ".spT"):
            l = parse(); r = parse()
            return (op[1:], l, r)
        raise ValueError(f"Unexpected {op}")
    return parse()


def eval_tree(tree, fn, cA: B, cB: B, thA: B, thB: B) -> bool:
    kind = tree[0]
    if kind == "lf":
        return fn(cA, cB, thA, thB, tree[1], tree[2])
    elif kind == "spC":
        cM = b_midPt(cA, cB)
        return eval_tree(tree[1], fn, cA, cM, thA, thB) and eval_tree(tree[2], fn, cM, cB, thA, thB)
    else:
        thM = b_midPt(thA, thB)
        return eval_tree(tree[1], fn, cA, cB, thA, thM) and eval_tree(tree[2], fn, cA, cB, thM, thB)


def verify_all_shards(sim: YTabSim, repo_root: str):
    from eval_sim import ALL_BANDS
    band_map = {b[0]: b for b in ALL_BANDS}
    seg_strips = {
        0: (TWO, ZERO, [ofRat(1, 512), ofRat(1, 256), ofRat(1, 128), ofRat(1, 64), ofRat(1, 32)]),
        1: (ONE, ofRat(1, 16), [ofRat(1, 16), ofRat(1, 8), ofRat(3, 16), ofRat(1, 4)]),
        2: (ZERO, ofRat(3, 8), [ofRat(5, 16), ofRat(3, 8)]),
    }
    fn_cache = {}
    def get_fn(bname, seg_idx, strip_idx):
        key = (bname, seg_idx, strip_idx)
        if key not in fn_cache:
            _, dLo, dHi, al, mu, lam = band_map[bname]
            sLo = sArb(ofRat(*dLo))
            sHi = sArb(ofRat(*dHi))
            alB, muB, lamB = ofRat(*al), ofRat(*mu), ofRat(*lam)
            atSlope, btInt, cLos = seg_strips[seg_idx]
            cLo = cLos[strip_idx]
            xBot = b_mul(SValPt(cLo).lowerBall(), xSmallRatio).lowerBall()
            fn_cache[key] = lambda cA, cB, thA, thB, u1, u2: check_c4_leaf(
                sim, sLo, sHi, alB, muB, lamB, atSlope, btInt, xBot, cA, cB, thA, thB, u1, u2
            )
        return fn_cache[key]

    files = sorted(glob.glob(os.path.join(repo_root, "YuHalf/Cert/Data/C4_*_P*.lean")))
    total_trees = 0
    failed = 0
    pat = re.compile(
        r"theorem\s+(c4_\w+)\s*:\s*evalC4Tree\s+fn4_(\w+)_s(\d)_(\d)\s+"
        r"⟨(\d+),\s*(\d+),\s*true⟩\s+⟨(\d+),\s*(\d+),\s*true⟩\s+"
        r"⟨(\d+),\s*(\d+),\s*true⟩\s+⟨(\d+),\s*(\d+),\s*true⟩\s+"
        r"(\([^\n]+\))\s*=\s*true"
    )
    t0 = time.time()
    for fp in files:
        with open(fp) as f:
            txt = f.read()
        for m in pat.finditer(txt):
            tname, bname, s_i, st_i = m.group(1), m.group(2), int(m.group(3)), int(m.group(4))
            cA = B(int(m.group(5)), int(m.group(6)), True)
            cB = B(int(m.group(7)), int(m.group(8)), True)
            thA = B(int(m.group(9)), int(m.group(10)), True)
            thB = B(int(m.group(11)), int(m.group(12)), True)
            tree = parse_tree_tokens(m.group(13))
            fn = get_fn(bname, s_i, st_i)
            total_trees += 1
            if not eval_tree(tree, fn, cA, cB, thA, thB):
                print("FAILED:", fp, tname)
                failed += 1
    print(f"Verified {total_trees} trees across {len(files)} shards in {time.time() - t0:.1f}s: failed={failed}")
    assert total_trees == 2615 and failed == 0


def fmt_b(b: B) -> str:
    return f"⟨{b.M}, {b.R}, {'true' if b.ok else 'false'}⟩"


def emit_ytable_lean(cells, repo_root: str):
    out = []
    out.append("import YuHalf.Cert.ProfileEval")
    out.append("")
    out.append("/-!")
    out.append("# `YuHalf.Cert.YTable`: Pre-Verified Dyadic Degree-3 ODE Taylor Table for `Y_iso`")
    out.append("")
    out.append("Pure Lean 4 core (`YuHalf.Cert.ProfileEval` only — zero Mathlib imports).")
    out.append("Provides 2,745 pre-computed cubic ODE Taylor cells covering `[127/32768, 1/2]`")
    out.append("together with a kernel-checked certificate validator `YCellValidWit` and fast")
    out.append("profile evaluators `YValDerivTab`, `SValDerivPtTab`, and `SD2EnclTab`.")
    out.append("-/")
    out.append("")
    out.append("namespace YuHalf.Cert.YTable")
    out.append("")
    out.append("open YuHalf.Cert")
    out.append("open YuHalf.Cert.ProfileEval")
    out.append("")
    out.append("structure YCell where")
    out.append("  pLo  : B")
    out.append("  pHi  : B")
    out.append("  pM   : B")
    out.append("  ym   : B")
    out.append("  dm   : B")
    out.append("  c2   : B")
    out.append("  c3Iv : B")
    out.append("  d2Iv : B")
    out.append("")
    out.append("def c3_1024 : B := B.ofRat 3 1024")
    out.append("def c9_256  : B := B.ofRat 9 256")
    out.append("def c41_256 : B := B.ofRat 41 256")
    out.append("")
    out.append("/-- Ball inclusion `a ⊆ b` with both `a.ok = true` and `b.ok = true`. -/")
    out.append("def bSubball (a b : B) : Bool :=")
    out.append("  band (band a.ok b.ok)")
    out.append("    (band (Nat.blt (Nat.add b.M a.R) (Nat.add (Nat.add a.M b.R) 1))")
    out.append("          (Nat.blt (Nat.add a.M a.R) (Nat.add (Nat.add b.M b.R) 1)))")
    out.append("")
    out.append("/-- Certified `(Y(p), Y'(p))` at exact `p ∈ (3/1024, 1/2]` from untrusted bracket `(eLoM, eHiM)`. -/")
    out.append("def yAtWithWitness (p : B) (eLoM eHiM : Nat) : B × B :=")
    out.append("  bsel (B.exactEq p B.half) (B.one, B.zero)")
    out.append("    (let T := B.mul (B.div B.fastSqrtPi B.two) (B.sub B.one (B.mul B.two p))")
    out.append("     let tLo := T.lowerBall")
    out.append("     let tHi := T.upperBall")
    out.append("     let eLo : B := ⟨eLoM, 0, T.ok⟩")
    out.append("     let eHi : B := ⟨eHiM, 0, T.ok⟩")
    out.append("     let okB := band (band (B.nonneg eLo) (B.le eLo eHi))")
    out.append("                  (band (B.le eHi B.two)")
    out.append("                    (band (B.le (erfInt32 eLo) tLo) (B.le tHi (erfInt32 eHi))))")
    out.append("     let e := B.hull ⟨eLoM, 0, okB⟩ ⟨eHiM, 0, okB⟩")
    out.append("     (expNeg32 (B.sq e), B.mul (B.mul B.two B.fastSqrtPi) e))")
    out.append("")
    out.append("def yD3Pt (y d : B) : B :=")
    out.append("  B.div (B.mul (B.mul B.two B.fastPi) d) (B.sq y)")
    out.append("")
    out.append("/-- Kernel-checkable validity predicate for a `YCell` given untrusted `(eLoM, eHiM)` brackets. -/")
    out.append("def YCellValidWit (cell : YCell) (eMLo eMHi eLLo eLHi eHLo eHHi : Nat) : Bool :=")
    out.append("  band (band cell.pLo.ok (Nat.beq cell.pLo.R 0))")
    out.append("    (band (band cell.pHi.ok (Nat.beq cell.pHi.R 0))")
    out.append("      (band (band cell.pM.ok (Nat.beq cell.pM.R 0))")
    out.append("        (band (B.lt c3_1024 cell.pLo)")
    out.append("          (band (B.le cell.pLo cell.pM)")
    out.append("            (band (B.le cell.pM cell.pHi)")
    out.append("              (band (B.le cell.pHi B.half)")
    out.append("                (let mPair := yAtWithWitness cell.pM eMLo eMHi")
    out.append("                 let lPair := yAtWithWitness cell.pLo eLLo eLHi")
    out.append("                 let hPair := yAtWithWitness cell.pHi eHLo eHHi")
    out.append("                 let d3Ref := B.hull (yD3Pt hPair.1 hPair.2) (yD3Pt lPair.1 lPair.2)")
    out.append("                 band (bSubball mPair.1 cell.ym)")
    out.append("                   (band (bSubball mPair.2 cell.dm)")
    out.append("                     (band (bSubball (B.neg (B.div B.fastPi mPair.1)) cell.c2)")
    out.append("                       (band (bSubball (B.div d3Ref B.six) cell.c3Iv)")
    out.append("                             (bSubball (B.div d3Ref B.two) cell.d2Iv)))))))))))")
    out.append("")
    out.append("def YCellValid (cell : YCell) : Prop :=")
    out.append("  ∃ eMLo eMHi eLLo eLHi eHLo eHHi : Nat,")
    out.append("    YCellValidWit cell eMLo eMHi eLLo eLHi eHLo eHHi = true")
    out.append("")

    # Emit all cell constants and lazy BSTs per tier
    for tier_id, tier_len in [(0, 1025), (1, 1024), (2, 696)]:
        tcells = [c for c in cells if c["tier"] == tier_id]
        assert len(tcells) == tier_len
        for c in tcells:
            i = c["idx"]
            out.append(
                f"def yc{tier_id}_{i} : YCell := ⟨{fmt_b(c['pLo'])}, {fmt_b(c['pHi'])}, {fmt_b(c['pM'])}, "
                f"{fmt_b(c['ym'])}, {fmt_b(c['dm'])}, {fmt_b(c['c2'])}, {fmt_b(c['c3Iv'])}, {fmt_b(c['d2Iv'])}⟩"
            )
        def emit_bst(lo, hi):
            if hi - lo == 1:
                return f"yc{tier_id}_{lo}", False
            mid = (lo + hi) // 2
            ln, l_idx = emit_bst(lo, mid)
            rn, r_idx = emit_bst(mid, hi)
            l_call = f"({ln} idx)" if l_idx else ln
            r_call = f"({rn} idx)" if r_idx else rn
            nm = f"yt{tier_id}_{lo}_{hi}"
            out.append(f"def {nm} (idx : Nat) : YCell := bsel (Nat.blt idx {mid}) {l_call} {r_call}")
            return nm, True
        root_nm, _ = emit_bst(0, tier_len)
        out.append(f"def lookupTier{tier_id} (idx : Nat) : YCell := {root_nm} idx")
        out.append("")

    out.append("def lookupYCell (p : B) : YCell :=")
    out.append("  let off96 := Nat.sub p.M B.cO")
    out.append("  bsel (B.lt p c9_256)")
    out.append("    (lookupTier0 (B.natMin 1024 (Nat.sub (Nat.shiftRight off96 81) 127)))")
    out.append("    (bsel (B.lt p c41_256)")
    out.append("      (lookupTier1 (B.natMin 1023 (Nat.sub (Nat.shiftRight off96 83) 288)))")
    out.append("      (lookupTier2 (B.natMin 695 (Nat.sub (Nat.shiftRight off96 85) 328))))")
    out.append("")
    out.append("def evalYCell (p : B) (cell : YCell) : B × B :=")
    out.append("  let okDom := band (B.le cell.pLo p) (B.le p cell.pHi)")
    out.append("  let d := B.sub p cell.pM")
    out.append("  let yRaw := B.add cell.ym (B.mul d (B.add cell.dm (B.mul d (B.add cell.c2 (B.mul d cell.c3Iv)))))")
    out.append("  let ypRaw := B.add cell.dm (B.mul d (B.add (B.mul B.two cell.c2) (B.mul d cell.d2Iv)))")
    out.append("  (⟨yRaw.M, yRaw.R, band okDom yRaw.ok⟩, ⟨ypRaw.M, ypRaw.R, band okDom ypRaw.ok⟩)")
    out.append("")
    out.append("def YValDerivTab (p : B) : B × B :=")
    out.append("  bsel (B.exactEq p B.half) (B.one, B.zero) (evalYCell p (lookupYCell p))")
    out.append("")
    out.append("def YValLeftTab (p : B) : B :=")
    out.append("  (YValDerivTab p).1")
    out.append("")
    out.append("def SValDerivExactPtTab (p0 : B) : B × B :=")
    out.append("  let okPt := band p0.ok (band (Nat.beq p0.R 0) (band (B.nonneg p0) (B.le p0 B.one)))")
    out.append("  let isRight := B.lt B.half p0")
    out.append("  let p := bsel isRight (B.sub B.one p0) p0")
    out.append("  let resLeft : B × B :=")
    out.append("    bsel (B.exactEq p B.zero) (B.zero, fastKap0Iso)")
    out.append("      (bsel (B.exactEq p B.half) (B.one, B.zero)")
    out.append("        (bsel (B.le p cA1) (B.mul fastKap0Iso p, fastKap0Iso)")
    out.append("          (let yp := YValDerivTab p")
    out.append("           bsel (B.le cA2 p) yp")
    out.append("             (B.sub (B.mul fastKap0Iso p)")
    out.append("                (B.mul fastRhoIso (B.sub (B.add fastCY1 (B.mul fastCY1p (B.sub p cA1))) yp.1)),")
    out.append("              B.sub fastKap0Iso (B.mul fastRhoIso (B.sub fastCY1p yp.2))))))")
    out.append("  let sv := resLeft.1")
    out.append("  let sdv := bsel isRight (B.neg resLeft.2) resLeft.2")
    out.append("  (⟨sv.M, sv.R, band okPt sv.ok⟩, ⟨sdv.M, sdv.R, band okPt sdv.ok⟩)")
    out.append("")
    out.append("def sDirectLeftTab (isRight : Bool) (p : B) : B × B :=")
    out.append("  let resLeft : B × B :=")
    out.append("    bsel (B.le p cA1) (B.mul fastKap0Iso p, fastKap0Iso)")
    out.append("      (let yp := YValDerivTab p")
    out.append("       bsel (B.le cA2 p) yp")
    out.append("         (B.sub (B.mul fastKap0Iso p)")
    out.append("            (B.mul fastRhoIso (B.sub (B.add fastCY1 (B.mul fastCY1p (B.sub p cA1))) yp.1)),")
    out.append("          B.sub fastKap0Iso (B.mul fastRhoIso (B.sub fastCY1p yp.2))))")
    out.append("  (resLeft.1, bsel isRight (B.neg resLeft.2) resLeft.2)")
    out.append("")
    out.append("def SValDerivPtTab (c : B) : B × B :=")
    out.append("  bsel (band (B.nonneg c) (B.le c B.half))")
    out.append("    (bsel (bor (B.le c cA1) (bor (band (B.le cA1 c) (B.le c cA2)) (band (B.le cA2 c) (B.le c B.half))))")
    out.append("      (sDirectLeftTab false c)")
    out.append("      (let cl := c.lower01")
    out.append("       let ch := c.upper01")
    out.append("       bsel (B.exactEq cl ch) (SValDerivExactPtTab cl)")
    out.append("         (let pl := SValDerivExactPtTab cl")
    out.append("          let ph := SValDerivExactPtTab ch")
    out.append("          let lo := B.min pl.1 ph.1")
    out.append("          let hi := bsel (band (B.lt cl B.half) (B.lt B.half ch)) B.one (B.max pl.1 ph.1)")
    out.append("          (B.hull lo hi, B.hull ph.2 pl.2))))")
    out.append("    (bsel (band (B.le B.half c) (B.le c B.one))")
    out.append("      (let p := B.sub B.one c")
    out.append("       bsel (band (B.nonneg p) (bor (B.le p cA1) (bor (band (B.le cA1 p) (B.le p cA2)) (band (B.le cA2 p) (B.le p B.half)))))")
    out.append("         (sDirectLeftTab true p)")
    out.append("         (let cl := c.lower01")
    out.append("          let ch := c.upper01")
    out.append("          bsel (B.exactEq cl ch) (SValDerivExactPtTab cl)")
    out.append("            (let pl := SValDerivExactPtTab cl")
    out.append("             let ph := SValDerivExactPtTab ch")
    out.append("             let lo := B.min pl.1 ph.1")
    out.append("             let hi := bsel (band (B.lt cl B.half) (B.lt B.half ch)) B.one (B.max pl.1 ph.1)")
    out.append("             (B.hull lo hi, B.hull ph.2 pl.2))))")
    out.append("      (let cl := c.lower01")
    out.append("       let ch := c.upper01")
    out.append("       bsel (B.exactEq cl ch) (SValDerivExactPtTab cl)")
    out.append("         (let pl := SValDerivExactPtTab cl")
    out.append("          let ph := SValDerivExactPtTab ch")
    out.append("          let lo := B.min pl.1 ph.1")
    out.append("          let hi := bsel (band (B.lt cl B.half) (B.lt B.half ch)) B.one (B.max pl.1 ph.1)")
    out.append("          (B.hull lo hi, B.hull ph.2 pl.2))))")
    out.append("")
    out.append("def mergeInit (acc : Bool × B) (nxt : B) : Bool × B :=")
    out.append("  (true, bsel acc.1 (B.hull acc.2 nxt) nxt)")
    out.append("")
    out.append("def SD2EnclTab (uLo uHi : B) : B :=")
    out.append("  let ul := uLo.lower01")
    out.append("  let uh := uHi.upper01")
    out.append("  let okOrd := B.le ul uh")
    out.append("  let wPair : B × B :=")
    out.append("    bsel (B.le uh B.half) (ul, uh)")
    out.append("      (bsel (B.le B.half ul) ((B.sub B.one uh).lower01, (B.sub B.one ul).upper01)")
    out.append("        ((B.min ul (B.sub B.one uh).lower01).lower01, B.half))")
    out.append("  let wLo := wPair.1")
    out.append("  let wHi := wPair.2")
    out.append("  let isPt := B.exactEq wLo wHi")
    out.append("  let acc0 : Bool × B := (false, ⟨0, 0, false⟩)")
    out.append("  let acc1 : Bool × B :=")
    out.append("    bsel (bor (B.lt wLo cA1) (band isPt (B.exactEq wLo cA1)))")
    out.append("      (mergeInit acc0 B.zero) acc0")
    out.append("  let acc2 : Bool × B :=")
    out.append("    bsel (bor (band (B.lt wLo cA2) (B.lt cA1 wHi))")
    out.append("              (band isPt (bor (B.exactEq wLo cA1) (B.exactEq wLo cA2))))")
    out.append("      (let pLo := (B.max wLo cA1).lower01")
    out.append("       let pHi := (B.min wHi cA2).upper01")
    out.append("       let yLo := YValLeftTab pLo")
    out.append("       let yHi := bsel (B.exactEq pLo pHi) yLo (YValLeftTab pHi)")
    out.append("       let twoPiRho := B.mul (B.mul B.two B.fastPi) fastRhoIso")
    out.append("       mergeInit acc1 (B.hull (B.neg (B.div twoPiRho yLo)) (B.neg (B.div twoPiRho yHi))))")
    out.append("      acc1")
    out.append("  let acc3 : Bool × B :=")
    out.append("    bsel (bor (B.lt cA2 wHi) (band isPt (B.exactEq wHi cA2)))")
    out.append("      (let pLo := (B.max wLo cA2).lower01")
    out.append("       let pHi := wHi.upper01")
    out.append("       let yLo := YValLeftTab pLo")
    out.append("       let yHi := bsel (B.exactEq pHi B.half) B.one")
    out.append("                    (bsel (B.exactEq pLo pHi) yLo (YValLeftTab pHi))")
    out.append("       let twoPi := B.mul B.two B.fastPi")
    out.append("       mergeInit acc2 (B.hull (B.neg (B.div twoPi yLo)) (B.neg (B.div twoPi yHi))))")
    out.append("      acc2")
    out.append("  ⟨acc3.2.M, acc3.2.R, band acc3.1 (band okOrd acc3.2.ok)⟩")
    out.append("")
    out.append("end YuHalf.Cert.YTable")
    out.append("")

    ytable_path = os.path.join(repo_root, "YuHalf/Cert/YTable.lean")
    with open(ytable_path, "w") as f:
        f.write("\n".join(out))
    print(f"Wrote {ytable_path} ({len(out)} lines)")

    # Emit 6 parallel validator files YuHalf/Cert/Data/YTabValid0..5.lean + aggregator YuHalf/Cert/YTableValid.lean
    # Partition each BST subtree cleanly:
    # Shard 0: Tier 0 [0..512), Shard 1: Tier 0 [512..1025)
    # Shard 2: Tier 1 [0..512), Shard 3: Tier 1 [512..1024)
    # Shard 4: Tier 2 [0..348), Shard 5: Tier 2 [348..696)
    shard_specs = [
        (0, 0, 0, 512),
        (1, 0, 512, 1025),
        (2, 1, 0, 512),
        (3, 1, 512, 1024),
        (4, 2, 0, 348),
        (5, 2, 348, 696),
    ]
    cell_by_ti = {(c["tier"], c["idx"]): c for c in cells}

    for sh_id, tier_id, lo, hi in shard_specs:
        vout = []
        vout.append("import YuHalf.Cert.YTable")
        vout.append("")
        vout.append("namespace YuHalf.Cert.YTable")
        vout.append("")
        # Batch chunks of 32 cells per decide +kernel theorem for fast, low-memory kernel reduction!
        chunk_sz = 32
        chunk_thms = []
        for c_start in range(lo, hi, chunk_sz):
            c_end = min(hi, c_start + chunk_sz)
            expr = "true"
            for idx in range(c_end - 1, c_start - 1, -1):
                c = cell_by_ti[(tier_id, idx)]
                eMLo, eMHi, eLLo, eLHi, eHLo, eHHi = c["wit"]
                call = f"(YCellValidWit yc{tier_id}_{idx} {eMLo} {eMHi} {eLLo} {eLHi} {eHLo} {eHHi})"
                expr = call if expr == "true" else f"(band {call} {expr})"
            tnm = f"yt{tier_id}_chunk_{c_start}_{c_end}"
            vout.append(f"theorem {tnm} : {expr} = true := by decide +kernel")
            chunk_thms.append((c_start, c_end, tnm))
        vout.append("")
        # Extract individual cell validity theorems from chunk theorems!
        vout.append("private theorem band_left {a b : Bool} (h : band a b = true) : a = true := by")
        vout.append("  cases a <;> cases b <;> first | rfl | cases h")
        vout.append("private theorem band_right {a b : Bool} (h : band a b = true) : b = true := by")
        vout.append("  cases a <;> cases b <;> first | rfl | cases h")
        vout.append("")
        for c_start, c_end, tnm in chunk_thms:
            for k, idx in enumerate(range(c_start, c_end)):
                c = cell_by_ti[(tier_id, idx)]
                eMLo, eMHi, eLLo, eLHi, eHLo, eHHi = c["wit"]
                pf = tnm
                for _ in range(k):
                    pf = f"(band_right {pf})"
                if idx < c_end - 1:
                    pf = f"(band_left {pf})"
                vout.append(
                    f"theorem yc{tier_id}_{idx}_valid : YCellValid yc{tier_id}_{idx} := "
                    f"⟨{eMLo}, {eMHi}, {eLLo}, {eLHi}, {eHLo}, {eHHi}, {pf}⟩"
                )
        vout.append("")
        # Also prove subtree validity for [lo, hi)!
        def emit_valid_bst(a, b):
            if b - a == 1:
                return f"yc{tier_id}_{a}_valid", False
            mid = (a + b) // 2
            ln, l_fn = emit_valid_bst(a, mid)
            rn, r_fn = emit_valid_bst(mid, b)
            l_pf = f"({ln} idx)" if l_fn else ln
            r_pf = f"({rn} idx)" if r_fn else rn
            vnm = f"yt{tier_id}_{a}_{b}_valid"
            vout.append(
                f"theorem {vnm} (idx : Nat) : YCellValid (yt{tier_id}_{a}_{b} idx) := by "
                f"unfold yt{tier_id}_{a}_{b}; cases Nat.blt idx {mid} with | false => exact {r_pf} | true => exact {l_pf}"
            )
            return vnm, True
        emit_valid_bst(lo, hi)
        vout.append("")
        vout.append("end YuHalf.Cert.YTable")
        vout.append("")
        sh_path = os.path.join(repo_root, f"YuHalf/Cert/Data/YTabValid{sh_id}.lean")
        with open(sh_path, "w") as f:
            f.write("\n".join(vout))
        print(f"Wrote {sh_path} ({len(vout)} lines)")

    # Emit YuHalf/Cert/YTableValid.lean combining the 6 shards into lookupYCell_valid!
    aout = [
        "import YuHalf.Cert.Data.YTabValid0",
        "import YuHalf.Cert.Data.YTabValid1",
        "import YuHalf.Cert.Data.YTabValid2",
        "import YuHalf.Cert.Data.YTabValid3",
        "import YuHalf.Cert.Data.YTabValid4",
        "import YuHalf.Cert.Data.YTabValid5",
        "",
        "namespace YuHalf.Cert.YTable",
        "",
        "theorem lookupTier0_valid (idx : Nat) : YCellValid (lookupTier0 idx) := by",
        "  unfold lookupTier0 yt0_0_1025",
        "  cases Nat.blt idx 512 with | false => exact yt0_512_1025_valid idx | true => exact yt0_0_512_valid idx",
        "",
        "theorem lookupTier1_valid (idx : Nat) : YCellValid (lookupTier1 idx) := by",
        "  unfold lookupTier1 yt1_0_1024",
        "  cases Nat.blt idx 512 with | false => exact yt1_512_1024_valid idx | true => exact yt1_0_512_valid idx",
        "",
        "theorem lookupTier2_valid (idx : Nat) : YCellValid (lookupTier2 idx) := by",
        "  unfold lookupTier2 yt2_0_696",
        "  cases Nat.blt idx 348 with | false => exact yt2_348_696_valid idx | true => exact yt2_0_348_valid idx",
        "",
        "private theorem bsel_valid (b : Bool) {x y : YCell} (hx : YCellValid x) (hy : YCellValid y) : YCellValid (bsel b x y) := by",
        "  cases b with | false => exact hy | true => exact hx",
        "",
        "private theorem of_eq_valid {a b : YCell} (h : a = b) (hb : YCellValid b) : YCellValid a := h ▸ hb",
        "",
        "private theorem lookupYCell_def (p : B) :",
        "    lookupYCell p =",
        "      (let off96 := Nat.sub p.M B.cO",
        "       bsel (B.lt p c9_256)",
        "         (lookupTier0 (B.natMin 1024 (Nat.sub (Nat.shiftRight off96 81) 127)))",
        "         (bsel (B.lt p c41_256)",
        "           (lookupTier1 (B.natMin 1023 (Nat.sub (Nat.shiftRight off96 83) 288)))",
        "           (lookupTier2 (B.natMin 695 (Nat.sub (Nat.shiftRight off96 85) 328))))) := rfl",
        "",
        "theorem lookupYCell_valid (p : B) : YCellValid (lookupYCell p) :=",
        "  of_eq_valid (lookupYCell_def p)",
        "    (bsel_valid (B.lt p c9_256)",
        "      (lookupTier0_valid _)",
        "      (bsel_valid (B.lt p c41_256) (lookupTier1_valid _) (lookupTier2_valid _)))",
        "",
        "end YuHalf.Cert.YTable",
        "",
    ]
    agg_path = os.path.join(repo_root, "YuHalf/Cert/YTableValid.lean")
    with open(agg_path, "w") as f:
        f.write("\n".join(aout))
    print(f"Wrote {agg_path}")


if __name__ == "__main__":
    repo_root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
    t0 = time.time()
    cells = build_cells()
    print(f"Built {len(cells)} cells in {time.time() - t0:.2f}s")
    sim = YTabSim(cells)
    emit_ytable_lean(cells, repo_root)
    if "--skip-verify" not in sys.argv:
        verify_all_shards(sim, repo_root)
