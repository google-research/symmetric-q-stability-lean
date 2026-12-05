#!/usr/bin/env python3
# Copyright 2026 Google LLC
# Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
"""Pre-export deterministic preorder witness shards for Check 2 and Check 4.

Every exported leaf and witness string is verified bit-for-bit against `c24_sim`
(exact mirror of `YuHalf/Cert/{Ball96,Jet,KernelEval,ProfileEval,Check2Eval,Check4Eval}.lean`)
before writing `YuHalf/Cert/Data/C2_<Band>.lean` and `YuHalf/Cert/Data/C4_<Band>.lean`.
"""

import multiprocessing as mp
import os
import sys
import time

SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))
ROOT_DIR = os.path.dirname(SCRIPT_DIR)
REF_DIR = os.path.join(ROOT_DIR, "refs", "adel_090_1_gm")
sys.path.insert(0, SCRIPT_DIR)
sys.path.insert(0, REF_DIR)

from flint import arb, ctx
import cert_yu_gm_arb as ref

from ball96_sim import (
    B, CS, CO, ZERO, ONE, TWO, FOUR, EIGHT, HALF,
    ofRat, ofInt, b_add, b_sub, b_mul, b_div, b_sq, b_sqrt, b_midPt, b_exactEq, b_pos, b_lt, b_le,
)
from eval_sim import ALL_BANDS, fourL, xSmallRatio, sArb, GArb, SValPt
from c24_sim import (
    delta0, t1Corner, delta1, pQuad, tQuad, pMid,
    checkReg1, checkReg2Leaf, checkReg3aSmoothLeaf, checkReg3aQuadLeaf,
    checkReg3bQuadLeaf, checkReg3cLeaf, checkReg4aLeaf, checkReg4bLeaf,
    evalC2Str, checkC4Leaf, evalC4Str, segSpec,
)


def b_to_float(x: B) -> float:
    return (x.M - CO) / float(CS)


def b_to_arb_pt(x: B) -> arb:
    ctx.prec = ref.PREC
    return arb(x.M - CO) / (arb(2) ** 96)


# ===========================================================================
# Check 2 Tree Builders (exact b_midPt coordinates + exact Ball96 leaf checks)
# ===========================================================================

def build_reg2(al: B, mu: B, lam: B, c11Amgm: B, dLo0: B, dHi0: B, isZero: bool) -> str:
    ops: list[str] = []

    def rec(r0: B, r1: B, t0a: B, t0b: B, dlS: B, dhS: B, d_depth: int, depth: int = 0):
        assert depth < 55, f"Reg2 depth exceeded at r=[{b_to_float(r0)},{b_to_float(r1)}], t0=[{b_to_float(t0a)},{b_to_float(t0b)}]"
        # Initial d-quartering for dLo > 0 matching cert_yu_gm_arb.py
        if (not isZero) and d_depth < 2:
            dm = b_midPt(dlS, dhS)
            ops.append('Z')
            rec(r0, r1, t0a, t0b, dlS, dm, d_depth + 1, depth + 1)
            rec(r0, r1, t0a, t0b, dm, dhS, d_depth + 1, depth + 1)
            return
        # Initial dyadic shells on t0 in [0, 1/8]: split at 1/16, 1/32, 1/64 if straddling 0
        if b_exactEq(t0a, ZERO) and b_lt(ofRat(1, 64), t0b):
            tm = b_midPt(t0a, t0b)
            ops.append('Y')
            rec(r0, r1, t0a, tm, dlS, dhS, d_depth, depth + 1)
            rec(r0, r1, tm, t0b, dlS, dhS, d_depth, depth + 1)
            return
        # Try tags 0, 1 (when t0b <= 1/64) or tag 2 (when t0a > 0)
        if b_le(t0b, ofRat(1, 64)):
            if checkReg2Leaf(al, mu, lam, c11Amgm, r0, r1, t0a, t0b, dlS, dhS, 0):
                ops.append('0')
                return
            if checkReg2Leaf(al, mu, lam, c11Amgm, r0, r1, t0a, t0b, dlS, dhS, 1):
                ops.append('1')
                return
        else:
            if checkReg2Leaf(al, mu, lam, c11Amgm, r0, r1, t0a, t0b, dlS, dhS, 2):
                ops.append('2')
                return
        # Bisect r vs t0 matching cert_yu_gm_arb.py: (r1 - r0) >= (t0b - t0a) * 8
        if b_to_float(r1) - b_to_float(r0) >= (b_to_float(t0b) - b_to_float(t0a)) * 8.0:
            rm = b_midPt(r0, r1)
            ops.append('X')
            rec(r0, rm, t0a, t0b, dlS, dhS, d_depth, depth + 1)
            rec(rm, r1, t0a, t0b, dlS, dhS, d_depth, depth + 1)
        else:
            tm = b_midPt(t0a, t0b)
            ops.append('Y')
            rec(r0, r1, t0a, tm, dlS, dhS, d_depth, depth + 1)
            rec(r0, r1, tm, t0b, dlS, dhS, d_depth, depth + 1)

    rec(ZERO, ONE, ZERO, tQuad, dLo0, dHi0, 0, 0)
    return "".join(ops)


def build_reg3a_smooth(al: B, mu: B, lam: B, dLo0: B, dHi0: B, spec) -> str:
    ctx.prec = ref.PREC
    _, _, _, al_p, mu_p, lam_p = spec
    al_a, mu_a, lam_a = ref.rat(al_p), ref.rat(mu_p), ref.rat(lam_p)
    L_a = ref.L
    FOUR_a, TWO_a, ONE_a = ref.FOUR, ref.TWO, ref.ONE
    ops: list[str] = []

    def rec(s0a: B, s0b: B, sva: B, svb: B, da: B, db: B, depth: int = 0):
        assert depth < 55, f"Reg3a smooth depth exceeded at s0=[{b_to_float(s0a)},{b_to_float(s0b)}], sv=[{b_to_float(sva)},{b_to_float(svb)}]"
        if checkReg3aSmoothLeaf(al, mu, lam, s0a, s0b, sva, svb, da, db, 0):
            ops.append('0')
            return
        # Compute fast arb gradient sensitivity to choose best split axis (X=s0, Y=sv, Z=d)
        s0_lo, s0_hi = b_to_arb_pt(s0a), b_to_arb_pt(s0b)
        sv_lo, sv_hi = b_to_arb_pt(sva), b_to_arb_pt(svb)
        da_lo, db_hi = b_to_arb_pt(da), b_to_arb_pt(db)
        hs0 = (s0_hi - s0_lo) / TWO_a
        hsv = (sv_hi - sv_lo) / TWO_a
        hd  = (db_hi - da_lo) / TWO_a
        p0a_a, p0b_a = arb((s0_lo * s0_lo).lower()), arb((s0_hi * s0_hi).upper())
        va_a, vb_a = arb((sv_lo * sv_lo).lower()), arb((sv_hi * sv_hi).upper())
        p1a_a, p1b_a = arb((ONE_a - vb_a).lower()), arb((ONE_a - va_a).upper())
        z_lo_pt = p1a_a - p0b_a
        z_hi_pt = p1b_a - p0a_a
        D_lo = arb(((ref.G_arb(p0b_a + da_lo * z_lo_pt) + ref.G_arb(p1a_a - da_lo * z_lo_pt) - ref.G_arb(p0b_a) - ref.G_arb(p1a_a)) / TWO_a).lower())
        s0m_a, svm_a, dm_a = (s0_lo + s0_hi) / TWO_a, (sv_lo + sv_hi) / TWO_a, (da_lo + db_hi) / TWO_a
        p0m_a, p1m_a = s0m_a * s0m_a, ONE_a - svm_a * svm_a
        zm_a = p1m_a - p0m_a
        g0m_a, g1m_a = ref.G_arb(p0m_a), ref.G_arb(p1m_a)
        Dm_a = (ref.G_arb(p0m_a + dm_a * zm_a) + ref.G_arb(p1m_a - dm_a * zm_a) - g0m_a - g1m_a) / TWO_a
        Spm_a = al_a * g1m_a + (ONE_a - al_a) * g0m_a
        shm_a = (p1m_a - g1m_a / (FOUR_a * L_a)) - (p0m_a - g0m_a / (FOUR_a * L_a))
        sm_a = ref.s_arb(dm_a)
        Pm_a = Dm_a * (Spm_a + lam_a * Dm_a) - mu_a * sm_a * sm_a * shm_a * shm_a
        split_axis = None
        if bool(Pm_a > ref.ZERO) and bool(D_lo > ref.ZERO):
            D_hi = arb(((ref.G_arb(p0a_a + db_hi * z_hi_pt) + ref.G_arb(p1b_a - db_hi * z_hi_pt) - ref.G_arb(p0a_a) - ref.G_arb(p1b_a)) / TWO_a).upper())
            s0_iv, sv_iv, d_iv = s0_lo.union(s0_hi), sv_lo.union(sv_hi), da_lo.union(db_hi)
            D_iv = D_lo.union(D_hi)
            pd_lo = arb(((ONE_a - da_lo) * p0a_a + da_lo * p1a_a).lower())
            pd_hi = arb(((ONE_a - db_hi) * p0b_a + db_hi * p1b_a).upper())
            p1d_lo = arb((db_hi * p0a_a + (ONE_a - db_hi) * p1a_a).lower())
            p1d_hi = arb((da_lo * p0b_a + (ONE_a - da_lo) * p1b_a).upper())
            if bool(pd_lo > ref.ZERO) and bool(p1d_hi < ONE_a):
                gp_pd = ref.G_deriv_safe(pd_lo, pd_hi)
                gp_p1d = ref.G_deriv_safe(p1d_lo, p1d_hi)
                gp0 = ref.G_deriv_safe(p0a_a, p0b_a)
                gpv = ref.G_deriv_safe(va_a, vb_a)
                dg0_ds0 = TWO_a * s0_iv * gp0
                dg1_dsv = FOUR_a * (ONE_a - sv_iv / (ONE_a - sv_iv * sv_iv).sqrt()) - TWO_a * sv_iv * gpv
                dD_ds0 = s0_iv * ((ONE_a - d_iv) * gp_pd + d_iv * gp_p1d - gp0)
                dD_dsv = -sv_iv * (d_iv * gp_pd + (ONE_a - d_iv) * gp_p1d) - dg1_dsv / TWO_a
                z_iv = z_lo_pt.union(z_hi_pt)
                dD_dd = z_iv * (gp_pd - gp_p1d) / TWO_a
                dSp_ds0 = (ONE_a - al_a) * dg0_ds0
                dSp_dsv = al_a * dg1_dsv
                dsh_ds0 = -TWO_a * s0_iv * (ONE_a - gp0 / (FOUR_a * L_a))
                dsh_dsv = -TWO_a * sv_iv - dg1_dsv / (FOUR_a * L_a)
                Sp_iv = al_a * ref.G_val_encl(p1a_a, p1b_a) + (ONE_a - al_a) * ref.G_val_encl(p0a_a, p0b_a)
                sh_iv = ref.sh_encl_nonneg(p0a_a, p0b_a, p1a_a, p1b_a)
                s_iv = arb(ref.s_arb(da_lo).lower()).union(arb(ref.s_arb(db_hi).upper()))
                sp_iv = ONE_a / d_iv.sqrt() - ONE_a / (ONE_a - d_iv).sqrt()
                DT_fac = Sp_iv + TWO_a * lam_a * D_iv
                dP_ds0 = DT_fac * dD_ds0 + D_iv * dSp_ds0 - TWO_a * mu_a * s_iv * s_iv * sh_iv * dsh_ds0
                dP_dsv = DT_fac * dD_dsv + D_iv * dSp_dsv - TWO_a * mu_a * s_iv * s_iv * sh_iv * dsh_dsv
                dP_dd = DT_fac * dD_dd - TWO_a * mu_a * s_iv * sp_iv * sh_iv * sh_iv
                c_s0 = arb(abs(dP_ds0).upper()) * hs0
                c_sv = arb(abs(dP_dsv).upper()) * hsv
                c_d = arb(abs(dP_dd).upper()) * hd
                if c_s0.is_finite() and c_sv.is_finite() and c_d.is_finite():
                    if bool(c_s0 >= c_sv) and bool(c_s0 >= c_d):
                        split_axis = 'X'
                    elif bool(c_sv >= c_d):
                        split_axis = 'Y'
                    else:
                        split_axis = 'Z'
        if split_axis is None:
            w0 = b_to_float(s0b) - b_to_float(s0a)
            wv = (b_to_float(svb) - b_to_float(sva)) * 12.0
            wd = (b_to_float(db) - b_to_float(da)) * 100.0
            if w0 >= wv and w0 >= wd:
                split_axis = 'X'
            elif wv >= wd:
                split_axis = 'Y'
            else:
                split_axis = 'Z'
        ops.append(split_axis)
        if split_axis == 'X':
            m = b_midPt(s0a, s0b)
            rec(s0a, m, sva, svb, da, db, depth + 1)
            rec(m, s0b, sva, svb, da, db, depth + 1)
        elif split_axis == 'Y':
            m = b_midPt(sva, svb)
            rec(s0a, s0b, sva, m, da, db, depth + 1)
            rec(s0a, s0b, m, svb, da, db, depth + 1)
        else:
            m = b_midPt(da, db)
            rec(s0a, s0b, sva, svb, da, m, depth + 1)
            rec(s0a, s0b, sva, svb, m, db, depth + 1)

    rec(ZERO, ofRat(3, 4), ZERO, t1Corner, dLo0, dHi0, 0)
    return "".join(ops)


def build_reg3a_quad(al: B, mu: B, lam: B, dLo0: B, dHi0: B, isZero: bool) -> str:
    ops: list[str] = []

    def rec(p0a: B, p0b: B, ta: B, tb: B, dlS: B, dhS: B, d_split_done: bool, depth: int = 0):
        assert depth < 55, f"Reg3a quad depth exceeded at p0=[{b_to_float(p0a)},{b_to_float(p0b)}], t=[{b_to_float(ta)},{b_to_float(tb)}]"
        if (not isZero) and (not d_split_done):
            dm = b_midPt(dlS, dhS)
            ops.append('Z')
            rec(p0a, p0b, ta, tb, dlS, dm, True, depth + 1)
            rec(p0a, p0b, ta, tb, dm, dhS, True, depth + 1)
            return
        if checkReg3aQuadLeaf(al, mu, lam, p0a, p0b, ta, tb, dlS, dhS, 0):
            ops.append('0')
            return
        # Dyadic t-grid peel when ta == 0 and tb > 1/4
        if b_exactEq(ta, ZERO) and b_to_float(tb) > 0.25:
            tm = b_midPt(ta, tb)
            ops.append('Y')
            rec(p0a, p0b, ta, tm, dlS, dhS, d_split_done, depth + 1)
            rec(p0a, p0b, tm, tb, dlS, dhS, d_split_done, depth + 1)
            return
        # Dyadic p0-grid peel near 0 when p0a == 0 and p0b > 1/8192
        if b_exactEq(p0a, ZERO) and b_to_float(p0b) > (1.0 / 8192.0):
            if checkReg3aQuadLeaf(al, mu, lam, p0a, p0b, ta, tb, dlS, dhS, 1):
                ops.append('1')
                return
            pm = b_midPt(p0a, p0b)
            ops.append('X')
            rec(p0a, pm, ta, tb, dlS, dhS, d_split_done, depth + 1)
            rec(pm, p0b, ta, tb, dlS, dhS, d_split_done, depth + 1)
            return
        if checkReg3aQuadLeaf(al, mu, lam, p0a, p0b, ta, tb, dlS, dhS, 1):
            ops.append('1')
            return
        if (b_to_float(p0b) - b_to_float(p0a)) >= (b_to_float(tb) - b_to_float(ta)) / (1.0 + b_to_float(ta)):
            pm = b_midPt(p0a, p0b)
            ops.append('X')
            rec(p0a, pm, ta, tb, dlS, dhS, d_split_done, depth + 1)
            rec(pm, p0b, ta, tb, dlS, dhS, d_split_done, depth + 1)
        else:
            tm = b_midPt(ta, tb)
            ops.append('Y')
            rec(p0a, p0b, ta, tm, dlS, dhS, d_split_done, depth + 1)
            rec(p0a, p0b, tm, tb, dlS, dhS, d_split_done, depth + 1)

    rec(ZERO, pMid, ZERO, ofInt(1024), dLo0, dHi0, False, 0)
    return "".join(ops)


def build_reg3b_quad(al: B, mu: B, dLo0: B, dHi0: B) -> str:
    ops: list[str] = []

    def rec(p0a: B, p0b: B, va: B, vb: B, depth: int = 0):
        assert depth < 55, f"Reg3b quad depth exceeded at p0=[{b_to_float(p0a)},{b_to_float(p0b)}], v=[{b_to_float(va)},{b_to_float(vb)}]"
        if checkReg3bQuadLeaf(al, mu, p0a, p0b, va, vb, dLo0, dHi0, 0):
            ops.append('0')
            return
        if checkReg3bQuadLeaf(al, mu, p0a, p0b, va, vb, dLo0, dHi0, 1):
            ops.append('1')
            return
        if b_exactEq(p0a, ZERO) and b_to_float(p0b) > (1.0 / 8192.0):
            pm = b_midPt(p0a, p0b)
            ops.append('X')
            rec(p0a, pm, va, vb, depth + 1)
            rec(pm, p0b, va, vb, depth + 1)
            return
        if (b_to_float(p0b) - b_to_float(p0a)) >= (b_to_float(vb) - b_to_float(va)) * 16.0:
            pm = b_midPt(p0a, p0b)
            ops.append('X')
            rec(p0a, pm, va, vb, depth + 1)
            rec(pm, p0b, va, vb, depth + 1)
        else:
            vm = b_midPt(va, vb)
            ops.append('Y')
            rec(p0a, p0b, va, vm, depth + 1)
            rec(p0a, p0b, vm, vb, depth + 1)

    rec(ZERO, pMid, ZERO, delta1, 0)
    return "".join(ops)


def build_reg3c(al: B, mu: B, lam: B, dLo0: B, dHi0: B, isSmooth: bool) -> str:
    ops: list[str] = []

    def rec(p0a: B, p0b: B, p1a: B, p1b: B, dlB: B, dhB: B, depth: int = 0):
        assert depth < 55, f"Reg3c depth exceeded at p0=[{b_to_float(p0a)},{b_to_float(p0b)}], p1=[{b_to_float(p1a)},{b_to_float(p1b)}]"
        if checkReg3cLeaf(al, mu, lam, p0a, p0b, p1a, p1b, dlB, dhB, 0):
            ops.append('0')
            return
        if checkReg3cLeaf(al, mu, lam, p0a, p0b, p1a, p1b, dlB, dhB, 1):
            ops.append('1')
            return
        w_p0 = b_to_float(p0b) - b_to_float(p0a)
        w_p1 = (b_to_float(p1b) - b_to_float(p1a)) * 8.0
        w_d = 0.0 if (not isSmooth) else ((b_to_float(dhB) ** 0.5) - (b_to_float(dlB) ** 0.5)) / 4.0
        if isSmooth and w_d >= w_p0 and w_d >= w_p1:
            dm = b_midPt(dlB, dhB)
            ops.append('Z')
            rec(p0a, p0b, p1a, p1b, dlB, dm, depth + 1)
            rec(p0a, p0b, p1a, p1b, dm, dhB, depth + 1)
        elif w_p0 >= w_p1:
            pm = b_midPt(p0a, p0b)
            ops.append('X')
            rec(p0a, pm, p1a, p1b, dlB, dhB, depth + 1)
            rec(pm, p0b, p1a, p1b, dlB, dhB, depth + 1)
        else:
            pm = b_midPt(p1a, p1b)
            ops.append('Y')
            rec(p0a, p0b, p1a, pm, dlB, dhB, depth + 1)
            rec(p0a, p0b, pm, p1b, dlB, dhB, depth + 1)

    rec(pMid, pQuad, b_sub(ONE, delta1), ONE, dLo0, dHi0, 0)
    return "".join(ops)


def build_reg4a_root(al: B, mu: B, ma0: B, mb0: B, za0: B, zb0: B, dLo0: B, dHi0: B, spec) -> str:
    ctx.prec = ref.PREC
    _, _, _, al_p, mu_p, _ = spec
    al_a, mu_a = ref.rat(al_p), ref.rat(mu_p)
    L_a, FOUR_a, TWO_a, ONE_a, SIX_a = ref.L, ref.FOUR, ref.TWO, ref.ONE, ref.SIX
    ops: list[str] = []

    def rec(ma: B, mb: B, za: B, zb: B, dlB: B, dhB: B, depth: int = 0):
        assert depth < 55, f"Reg4a depth exceeded at m=[{b_to_float(ma)},{b_to_float(mb)}], z=[{b_to_float(za)},{b_to_float(zb)}]"
        if checkReg4aLeaf(al, mu, ma, mb, za, zb, dlB, dhB, 0):
            ops.append('0')
            return
        if checkReg4aLeaf(al, mu, ma, mb, za, zb, dlB, dhB, 1):
            ops.append('1')
            return
        # Mirror cert_yu_gm_arb.py split rule via fast arb
        ma_a, mb_a = b_to_arb_pt(ma), b_to_arb_pt(mb)
        za_a, zb_a = b_to_arb_pt(za), b_to_arb_pt(zb)
        dl_a, dh_a = b_to_arb_pt(dlB), b_to_arb_pt(dhB)
        mm_a, zm_a = (ma_a + mb_a) / TWO_a, (za_a + zb_a) / TWO_a
        hm_a, hz_a = (mb_a - ma_a) / TWO_a, (zb_a - za_a) / TWO_a
        p0_lo, p0_hi = ma_a - zb_a / TWO_a, mb_a - za_a / TWO_a
        p1_lo, p1_hi = ma_a + za_a / TWO_a, mb_a + zb_a / TWO_a
        ds2_lo_b = ref.d_over_s2_arb(dl_a)
        p0m, p1m = mm_a - zm_a / TWO_a, mm_a + zm_a / TWO_a
        g0m, g1m = ref.G_arb(p0m), ref.G_arb(p1m)
        Fzm = (ref.G_arb(p0m + dh_a * zm_a) + ref.G_arb(p1m - dh_a * zm_a) - g0m - g1m) / (TWO_a * dh_a * zm_a * zm_a)
        Spm = al_a * g1m + (ONE_a - al_a) * g0m
        Shzm = ((p1m - g1m / (FOUR_a * L_a)) - (p0m - g0m / (FOUR_a * L_a))) / zm_a
        Qm = ds2_lo_b * Fzm * Spm - mu_a * Shzm * Shzm
        have_grad_d = False
        cm_d, cz_d = ref.ZERO, ref.ZERO
        if bool(Qm > ref.ZERO) and bool(p0_lo > ref.ZERO) and bool(p1_hi < ONE_a):
            tw = ref.G_taylor(p0_lo.union(p1_hi), order=4)
            gpp_iv = TWO_a * tw[2]
            g3_iv = SIX_a * tw[3]
            g4_abs = arb(abs(arb(24) * tw[4]).upper())
            g3_abs = arb(abs(g3_iv).upper())
            Fz_iv = ((ONE_a - dh_a) * (-gpp_iv) / TWO_a).union((-gpp_iv) / TWO_a)
            gp_w = ref.G_deriv_safe(p0_lo, p1_hi)
            Shz_iv = ONE_a - gp_w / (FOUR_a * L_a)
            Sp_iv = al_a * ref.G_val_encl(p1_lo, p1_hi) + (ONE_a - al_a) * ref.G_val_encl(p0_lo, p0_hi)
            dFz_dm = (-(ONE_a - dh_a) * g3_iv / TWO_a).union(-g3_iv / TWO_a)
            dFz_dz_rad = (zb_a / arb(24)) * g4_abs
            dFz_dz = (-dFz_dz_rad).union(dFz_dz_rad)
            dShz_dm = -gpp_iv / (FOUR_a * L_a)
            dShz_dz_rad = (zb_a / (arb(48) * L_a)) * g3_abs
            dShz_dz = (-dShz_dz_rad).union(dShz_dz_rad)
            gp_0 = ref.G_deriv_safe(p0_lo, p0_hi)
            gp_1 = ref.G_deriv_safe(p1_lo, p1_hi)
            dSp_dm = al_a * gp_1 + (ONE_a - al_a) * gp_0
            dSp_dz = (al_a * gp_1 - (ONE_a - al_a) * gp_0) / TWO_a
            dQ_dm = ds2_lo_b * (dFz_dm * Sp_iv + Fz_iv * dSp_dm) - TWO_a * mu_a * Shz_iv * dShz_dm
            dQ_dz = ds2_lo_b * (dFz_dz * Sp_iv + Fz_iv * dSp_dz) - TWO_a * mu_a * Shz_iv * dShz_dz
            cm_d = arb(abs(dQ_dm).upper()) * hm_a
            cz_d = arb(abs(dQ_dz).upper()) * hz_a
            have_grad_d = cm_d.is_finite() and cz_d.is_finite()
        need_d = (not b_exactEq(dlB, ZERO)) and (
            (not bool(Qm > ref.ZERO)) or bool((dh_a - dl_a) * Shzm * Shzm * TWO_a > Qm)
        )
        if need_d:
            dm = b_midPt(dlB, dhB)
            ops.append('Z')
            rec(ma, mb, za, zb, dlB, dm, depth + 1)
            rec(ma, mb, za, zb, dm, dhB, depth + 1)
        elif (have_grad_d and bool(cm_d >= cz_d)) or ((not have_grad_d) and (b_to_float(mb) - b_to_float(ma) >= b_to_float(zb) - b_to_float(za))):
            mm = b_midPt(ma, mb)
            ops.append('X')
            rec(ma, mm, za, zb, dlB, dhB, depth + 1)
            rec(mm, mb, za, zb, dlB, dhB, depth + 1)
        else:
            zm = b_midPt(za, zb)
            ops.append('Y')
            rec(ma, mb, za, zm, dlB, dhB, depth + 1)
            rec(ma, mb, zm, zb, dlB, dhB, depth + 1)

    rec(ma0, mb0, za0, zb0, dLo0, dHi0, 0)
    return "".join(ops)


def build_reg4b_root(al: B, mu: B, lam: B, p0a0: B, p0b0: B, p1a0: B, p1b0: B, dLo0: B, dHi0: B, spec) -> str:
    ctx.prec = ref.PREC
    _, _, _, al_p, mu_p, lam_p = spec
    al_a, mu_a, lam_a = ref.rat(al_p), ref.rat(mu_p), ref.rat(lam_p)
    L_a, FOUR_a, TWO_a, ONE_a = ref.L, ref.FOUR, ref.TWO, ref.ONE
    ops: list[str] = []

    def rec(p0a: B, p0b: B, p1a: B, p1b: B, dlB: B, dhB: B, depth: int = 0):
        assert depth < 55, f"Reg4b depth exceeded at p0=[{b_to_float(p0a)},{b_to_float(p0b)}], p1=[{b_to_float(p1a)},{b_to_float(p1b)}]"
        for tg in (0, 1, 2, 3):
            if checkReg4bLeaf(al, mu, lam, p0a, p0b, p1a, p1b, dlB, dhB, tg):
                ops.append(chr(48 + tg))
                return
        p0a_a, p0b_a = b_to_arb_pt(p0a), b_to_arb_pt(p0b)
        p1a_a, p1b_a = b_to_arb_pt(p1a), b_to_arb_pt(p1b)
        dl_a, dh_a = b_to_arb_pt(dlB), b_to_arb_pt(dhB)
        is_z_b = b_exactEq(dlB, ZERO)
        have_Pm = False
        Pm_val = arb(-1)
        shm_val = ONE_a
        have_grad_4 = False
        c0_4, c1_4 = ref.ZERO, ref.ZERO
        if bool(p1a_a > p0b_a) and bool(p0a_a > ref.ZERO):
            ds2_lo_b = ref.d_over_s2_arb(dl_a)
            p0m, p1m = (p0a_a + p0b_a) / TWO_a, (p1a_a + p1b_a) / TWO_a
            h0, h1 = (p0b_a - p0a_a) / TWO_a, (p1b_a - p1a_a) / TWO_a
            zm = p1m - p0m
            g0m, g1m = ref.G_arb(p0m), ref.G_arb(p1m)
            Fm = (ref.G_arb(p0m + dh_a * zm) + ref.G_arb(p1m - dh_a * zm) - g0m - g1m) / (TWO_a * dh_a)
            c_lam = ref.ZERO if is_z_b else (lam_a * dl_a)
            Spm = al_a * g1m + (ONE_a - al_a) * g0m
            Tm = Spm + c_lam * Fm
            shm = (p1m - g1m / (FOUR_a * L_a)) - (p0m - g0m / (FOUR_a * L_a))
            Pm = ds2_lo_b * Fm * Tm - mu_a * shm * shm
            have_Pm, Pm_val, shm_val = True, Pm, shm
            if bool(Pm > ref.ZERO) and bool(p1b_a < ONE_a):
                z_pt = p1a_a - p0b_a
                D_hi_pt = (ref.G_arb(p0b_a + dh_a * z_pt) + ref.G_arb(p1a_a - dh_a * z_pt) - ref.G_arb(p0b_a) - ref.G_arb(p1a_a)) / TWO_a
                D_over_d = arb(D_hi_pt.lower()) / dh_a
                z_hi_b = p1b_a - p0a_a
                z_iv = z_pt.union(z_hi_b)
                F_hi = (ref.G_arb(p0a_a + dh_a * z_hi_b) + ref.G_arb(p1b_a - dh_a * z_hi_b) - ref.G_arb(p0a_a) - ref.G_arb(p1b_a)) / (TWO_a * dh_a)
                F_iv = D_over_d.union(arb(F_hi.upper()))
                Sp_iv = al_a * ref.G_val_encl(p1a_a, p1b_a) + (ONE_a - al_a) * ref.G_val_encl(p0a_a, p0b_a)
                sh_iv = ref.sh_encl_nonneg(p0a_a, p0b_a, p1a_a, p1b_a)
                pd_lo = arb(((ONE_a - dh_a) * p0a_a + dh_a * p1a_a).lower())
                pd_hi = arb(((ONE_a - dh_a) * p0b_a + dh_a * p1b_a).upper())
                p1d_lo = arb((dh_a * p0a_a + (ONE_a - dh_a) * p1a_a).lower())
                p1d_hi = arb((dh_a * p0b_a + (ONE_a - dh_a) * p1b_a).upper())
                gp_pd = ref.G_deriv_safe(pd_lo, pd_hi)
                gp_p1d = ref.G_deriv_safe(p1d_lo, p1d_hi)
                gp_0 = ref.G_deriv_safe(p0a_a, p0b_a)
                gp_1 = ref.G_deriv_safe(p1a_a, p1b_a)
                dF0 = ((ONE_a - dh_a) * gp_pd + dh_a * gp_p1d - gp_0) / (TWO_a * dh_a)
                dF1 = (dh_a * gp_pd + (ONE_a - dh_a) * gp_p1d - gp_1) / (TWO_a * dh_a)
                gpp_0 = ref.G_jet(p0a_a.union(pd_hi))[2]
                gpp_1 = ref.G_jet(p1d_lo.union(p1b_a))[2]
                dF0_mvt = (z_iv * gpp_0 + gp_p1d - gp_pd) / TWO_a
                dF1_mvt = (-z_iv * gpp_1 + gp_pd - gp_p1d) / TWO_a
                if dF0_mvt.is_finite() and bool(arb(abs(dF0_mvt).upper()) < arb(abs(dF0).upper())):
                    dF0 = dF0_mvt
                if dF1_mvt.is_finite() and bool(arb(abs(dF1_mvt).upper()) < arb(abs(dF1).upper())):
                    dF1 = dF1_mvt
                FT_fac = Sp_iv + TWO_a * c_lam * F_iv
                dP0 = ds2_lo_b * (dF0 * FT_fac + F_iv * (ONE_a - al_a) * gp_0) + TWO_a * mu_a * sh_iv * (ONE_a - gp_0 / (FOUR_a * L_a))
                dP1 = ds2_lo_b * (dF1 * FT_fac + F_iv * al_a * gp_1) - TWO_a * mu_a * sh_iv * (ONE_a - gp_1 / (FOUR_a * L_a))
                c0_4 = arb(abs(dP0).upper()) * h0
                c1_4 = arb(abs(dP1).upper()) * h1
                have_grad_4 = c0_4.is_finite() and c1_4.is_finite()
        w_p0 = b_to_float(p0b) - b_to_float(p0a)
        w_p1 = b_to_float(p1b) - b_to_float(p1a)
        need_d = (not is_z_b) and (
            (have_Pm and ((not bool(Pm_val > ref.ZERO)) or bool((dh_a - dl_a) * shm_val * shm_val * TWO_a > Pm_val)))
            or ((not have_Pm) and b_exactEq(p0a, ZERO) and b_lt(p0b, p1a) and w_p0 <= (1.0 / 128.0) and w_p1 <= (1.0 / 128.0) and (b_to_float(dhB) - b_to_float(dlB) >= w_p0))
        )
        if need_d:
            dm = b_midPt(dlB, dhB)
            ops.append('Z')
            rec(p0a, p0b, p1a, p1b, dlB, dm, depth + 1)
            rec(p0a, p0b, p1a, p1b, dm, dhB, depth + 1)
        elif (have_grad_4 and bool(c0_4 >= c1_4)) or ((not have_grad_4) and w_p0 >= w_p1):
            pm = b_midPt(p0a, p0b)
            ops.append('X')
            rec(p0a, pm, p1a, p1b, dlB, dhB, depth + 1)
            rec(pm, p0b, p1a, p1b, dlB, dhB, depth + 1)
        else:
            pm = b_midPt(p1a, p1b)
            ops.append('Y')
            rec(p0a, p0b, p1a, pm, dlB, dhB, depth + 1)
            rec(p0a, p0b, pm, p1b, dlB, dhB, depth + 1)

    rec(p0a0, p0b0, p1a0, p1b0, dLo0, dHi0, 0)
    return "".join(ops)


def export_c2_band(idx_spec):
    idx, spec = idx_spec
    t0 = time.perf_counter()
    name, dl_p, dh_p, al_p, mu_p, lam_p = spec
    dLo0 = ofRat(*dl_p).lowerBall()
    dHi0 = ofRat(*dh_p).upperBall()
    al, mu, lam = ofRat(*al_p), ofRat(*mu_p), ofRat(*lam_p)
    isZero = b_exactEq(dLo0, ZERO)
    isSmooth = dl_p[0] * 1000 >= 5 * dl_p[1]
    c11Amgm = b_add(ONE, b_mul(TWO, b_sqrt(b_mul(al, b_sub(ONE, al)))))

    assert checkReg1(al, mu), f"{name} Reg1 failed"
    reg2 = build_reg2(al, mu, lam, c11Amgm, dLo0, dHi0, isZero)
    assert evalC2Str(lambda *_args: True, ZERO, ONE, ZERO, tQuad, dLo0, dHi0, reg2), f"{name} reg2 stack failed"

    if isSmooth:
        reg3a = build_reg3a_smooth(al, mu, lam, dLo0, dHi0, spec)
        reg3b = ""
        assert evalC2Str(lambda *_args: True, ZERO, ofRat(3, 4), ZERO, t1Corner, dLo0, dHi0, reg3a), f"{name} reg3a smooth stack failed"
    else:
        reg3a = build_reg3a_quad(al, mu, lam, dLo0, dHi0, isZero)
        reg3b = build_reg3b_quad(al, mu, dLo0, dHi0)
        assert evalC2Str(lambda *_args: True, ZERO, pMid, ZERO, ofInt(1024), dLo0, dHi0, reg3a), f"{name} reg3a quad stack failed"
        assert evalC2Str(lambda *_args: True, ZERO, pMid, ZERO, delta1, dLo0, dHi0, reg3b), f"{name} reg3b quad stack failed"

    reg3c = build_reg3c(al, mu, lam, dLo0, dHi0, isSmooth)
    assert evalC2Str(lambda *_args: True, pMid, pQuad, b_sub(ONE, delta1), ONE, dLo0, dHi0, reg3c), f"{name} reg3c stack failed"

    roots4a = [
        (ofRat(3, 1024), ofRat(1, 32), ZERO, ofRat(1, 512)),
        (ofRat(1, 32), ofRat(1, 8), ZERO, ofRat(1, 128)),
        (ofRat(1, 8), ofRat(7, 8), ZERO, ofRat(1, 16)),
        (ofRat(7, 8), ofRat(31, 32), ZERO, ofRat(1, 128)),
        (ofRat(31, 32), ofRat(1009, 1024), ZERO, ofRat(1, 512)),
    ]
    reg4a = []
    for ma0, mb0, za0, zb0 in roots4a:
        s4a = build_reg4a_root(al, mu, ma0, mb0, za0, zb0, dLo0, dHi0, spec)
        assert evalC2Str(lambda *_args: True, ma0, mb0, za0, zb0, dLo0, dHi0, s4a), f"{name} reg4a stack failed"
        reg4a.append(s4a)

    pTop = b_sub(ONE, delta1)
    roots4b = [
        (ZERO, delta0, delta0, pTop),
        (delta0, pQuad, pQuad, pTop),
        (delta0, pQuad, delta0, pQuad),
    ]
    reg4b = []
    for p0a0, p0b0, p1a0, p1b0 in roots4b:
        s4b = build_reg4b_root(al, mu, lam, p0a0, p0b0, p1a0, p1b0, dLo0, dHi0, spec)
        assert evalC2Str(lambda *_args: True, p0a0, p0b0, p1a0, p1b0, dLo0, dHi0, s4b), f"{name} reg4b stack failed"
        reg4b.append(s4b)

    out_dir = os.path.join(ROOT_DIR, "scratch", "raw_certs")
    os.makedirs(out_dir, exist_ok=True)
    lean_path = os.path.join(out_dir, f"C2_{name}.lean")
    code = f"""import YuHalf.Cert.Check2Eval

/-!
# `YuHalf.Cert.Data.C2_{name}`: Check 2 Preorder Witness Certificate for Band `{name}`
-/

namespace YuHalf.Cert.Data

open YuHalf.Cert.KernelEval
open YuHalf.Cert.Check2Eval

def bandC2_{name} : BandSpec :=
  {{ name := "{name}"
    dLo  := ⟨{dl_p[0]}, {dl_p[1]}⟩
    dHi  := ⟨{dh_p[0]}, {dh_p[1]}⟩
    al   := ⟨{al_p[0]}, {al_p[1]}⟩
    mu   := ⟨{mu_p[0]}, {mu_p[1]}⟩
    lam  := ⟨{lam_p[0]}, {lam_p[1]}⟩ }}

def certC2_{name} : C2BandCert :=
  {{ reg2   := "{reg2}"
    reg3a  := "{reg3a}"
    reg3b  := "{reg3b}"
    reg3c  := "{reg3c}"
    reg4a0 := "{reg4a[0]}"
    reg4a1 := "{reg4a[1]}"
    reg4a2 := "{reg4a[2]}"
    reg4a3 := "{reg4a[3]}"
    reg4a4 := "{reg4a[4]}"
    reg4b0 := "{reg4b[0]}"
    reg4b1 := "{reg4b[1]}"
    reg4b2 := "{reg4b[2]}" }}

theorem checkC2_{name}_true : checkC2Band bandC2_{name} certC2_{name} = true := by
  decide +kernel

end YuHalf.Cert.Data
"""
    with open(lean_path, "w") as f:
        f.write(code)
    total_chars = len(reg2) + len(reg3a) + len(reg3b) + len(reg3c) + sum(len(x) for x in reg4a) + sum(len(x) for x in reg4b)
    dt = time.perf_counter() - t0
    return (name, total_chars, dt)


# ===========================================================================
# Check 4 Tree Builder (exact b_midPt coordinates + exact Ball96 leaf checks)
# ===========================================================================

def arb_to_u32(u: arb) -> int:
    val = float(u.mid())
    n = int(round(val * (1 << 32)))
    return max(1, min((1 << 32) - 1, n))


def export_c4_band(idx_spec):
    ctx.prec = ref.PREC
    idx, spec = idx_spec
    t0 = time.perf_counter()
    name, dl_p, dh_p, al_p, mu_p, lam_p = spec
    dLo, dHi = ofRat(*dl_p), ofRat(*dh_p)
    al, mu, lam = ofRat(*al_p), ofRat(*mu_p), ofRat(*lam_p)
    sLo, sHi = sArb(dLo), sArb(dHi)

    # Arb mirrors for fast u12 hint search
    d_lo_a, d_hi_a = ref.rat(dl_p), ref.rat(dh_p)
    al_a, mu_a, lam_a = ref.rat(al_p), ref.rat(mu_p), ref.rat(lam_p)
    s_lo_a, s_hi_a = ref.s_arb(d_lo_a), ref.s_arb(d_hi_a)

    seg_strs: list[list[str]] = [[], [], []]
    total_leaves = 0

    for seg_idx in (0, 1, 2):
        atSlope, btInt, strips = segSpec(seg_idx)
        at_f, bt_f = b_to_float(atSlope), b_to_float(btInt)
        for cLo, cHi in strips:
            xBot = b_mul(SValPt(cLo).lowerBall(), xSmallRatio).lowerBall()
            xBot_f = b_to_float(xBot)
            assert b_pos(xBot) and b_lt(xBot, b_add(b_mul(atSlope, cLo), btInt))
            ops: list[str] = []

            at_a, bt_a = b_to_arb_pt(atSlope), b_to_arb_pt(btInt)
            x_bot_a = b_to_arb_pt(xBot)

            def rec_c4(cA: B, cB: B, thA: B, thB: B, u_hint, depth: int = 0):
                nonlocal total_leaves
                assert depth < 50, f"{name} seg{seg_idx} C4 depth exceeded at c=[{b_to_float(cA)},{b_to_float(cB)}], th=[{b_to_float(thA)},{b_to_float(thB)}]"
                thA_f, thB_f = b_to_float(thA), b_to_float(thB)
                if b_exactEq(thA, ZERO) and thB_f > (1.0 / 128.0):
                    thM = b_midPt(thA, thB)
                    ops.append('T')
                    rec_c4(cA, cB, thA, thM, u_hint, depth + 1)
                    rec_c4(cA, cB, thM, thB, u_hint, depth + 1)
                    return

                cA_a, cB_a = b_to_arb_pt(cA), b_to_arb_pt(cB)
                thA_a, thB_a = b_to_arb_pt(thA), b_to_arb_pt(thB)
                cM_a = (cA_a + cB_a) / ref.TWO
                thM_a = (thA_a + thB_a) / ref.TWO
                x_top_m_a = at_a * cM_a + bt_a
                xM_a = x_bot_a + thM_a * (x_top_m_a - x_bot_a)

                candidates = []
                if u_hint is not None:
                    candidates.append(("hint", u_hint))
                if thB_f <= 0.125:
                    sc_m = ref.S_val_pt(cM_a)
                    u_sym = arb((ref.TWO * (lam_a * mu_a).sqrt() * xM_a / sc_m).mid())
                    if bool(u_sym > ref.ZERO) and bool(u_sym < ref.HALF):
                        candidates.append(("sym", (u_sym, u_sym)))
                candidates.append(("opt", None))

                u_used = u_hint
                for tag, cand in candidates:
                    if tag == "opt":
                        u_used = ref.opt_u12_arb(cM_a, xM_a, s_lo_a, s_hi_a, al_a, mu_a, lam_a, u_hint=u_hint)
                    else:
                        u_used = cand
                    u1N, u2N = arb_to_u32(u_used[0]), arb_to_u32(u_used[1])
                    u1_a, u2_a = arb(u1N) / arb(1 << 32), arb(u2N) / arb(1 << 32)
                    cc_a = ref.cs_coeffs(u1_a, u2_a, s_lo_a, s_hi_a, al_a, mu_a, lam_a)
                    if cc_a is None:
                        continue
                    A_lo_a, B_lo_a, A_hi_a, B_hi_a, C0_a = cc_a
                    arb_ok = True
                    for th_e in (thA_a, thB_a):
                        al_e = th_e * at_a
                        be_e = x_bot_a * (ref.ONE - th_e) + th_e * bt_a
                        if not bool(ref.eval_H_line_lb(cA_a, cB_a, al_e, be_e, A_lo_a, B_lo_a, C0_a) > ref.ZERO):
                            arb_ok = False
                            break
                        if not bool(ref.eval_H_line_lb(cA_a, cB_a, al_e, be_e, A_hi_a, B_hi_a, C0_a) > ref.ZERO):
                            arb_ok = False
                            break
                    if not arb_ok:
                        continue
                    if checkC4Leaf(sLo, sHi, al, mu, lam, atSlope, btInt, xBot, cA, cB, thA, thB, u1N, u2N):
                        ops.append(f"L{u1N:08x}{u2N:08x}")
                        total_leaves += 1
                        return

                cA_f, cB_f = b_to_float(cA), b_to_float(cB)
                cM_f = 0.5 * (cA_f + cB_f)
                dx_th = (thB_f - thA_f) * (at_f * cM_f + bt_f - xBot_f)
                if (cB_f - cA_f) >= dx_th:
                    cM = b_midPt(cA, cB)
                    ops.append('C')
                    rec_c4(cA, cM, thA, thB, u_used, depth + 1)
                    rec_c4(cM, cB, thA, thB, u_used, depth + 1)
                else:
                    thM = b_midPt(thA, thB)
                    ops.append('T')
                    rec_c4(cA, cB, thA, thM, u_used, depth + 1)
                    rec_c4(cA, cB, thM, thB, u_used, depth + 1)

            rec_c4(cLo, cHi, ZERO, ONE, None, 0)
            s_out = "".join(ops)
            # Structural sanity check (stack empties cleanly; every leaf was already Ball96-verified above!)
            assert evalC4Str(lambda *_args: True, cLo, cHi, s_out), f"{name} seg{seg_idx} C4 stack check failed"
            seg_strs[seg_idx].append(s_out)

    out_dir = os.path.join(ROOT_DIR, "scratch", "raw_certs")
    os.makedirs(out_dir, exist_ok=True)
    lean_path = os.path.join(out_dir, f"C4_{name}.lean")

    def fmt_list(lst: list[str]) -> str:
        inner = ",\n      ".join(f'"{s}"' for s in lst)
        return f"[\n      {inner}\n    ]"

    code = f"""import YuHalf.Cert.Check4Eval

/-!
# `YuHalf.Cert.Data.C4_{name}`: Check 4 Preorder Witness Certificate for Band `{name}`
-/

namespace YuHalf.Cert.Data

open YuHalf.Cert.KernelEval
open YuHalf.Cert.Check4Eval

def bandC4_{name} : BandSpec :=
  {{ name := "{name}"
    dLo  := ⟨{dl_p[0]}, {dl_p[1]}⟩
    dHi  := ⟨{dh_p[0]}, {dh_p[1]}⟩
    al   := ⟨{al_p[0]}, {al_p[1]}⟩
    mu   := ⟨{mu_p[0]}, {mu_p[1]}⟩
    lam  := ⟨{lam_p[0]}, {lam_p[1]}⟩ }}

def certC4_{name} : C4BandCert :=
  {{ seg0 := {fmt_list(seg_strs[0])}
    seg1 := {fmt_list(seg_strs[1])}
    seg2 := {fmt_list(seg_strs[2])} }}

theorem checkC4_{name}_true : checkC4Band bandC4_{name} certC4_{name} = true := by
  decide +kernel

end YuHalf.Cert.Data
"""
    with open(lean_path, "w") as f:
        f.write(code)
    dt = time.perf_counter() - t0
    return (name, total_leaves, dt)


def write_aggregators():
    names = [b[0] for b in ALL_BANDS]
    c2_imports = "\n".join(f"import YuHalf.Cert.Data.C2_{n}" for n in names)
    c4_imports = "\n".join(f"import YuHalf.Cert.Data.C4_{n}" for n in names)

    # Check2All.lean: also verifies `[bandC2_B0a, ...] = allBands` by `rfl`!
    c2_bands_list = ", ".join(f"Data.bandC2_{n}" for n in names)
    c2_thms = "\n".join(f"  | {i} => exact Data.checkC2_{n}_true" for i, n in enumerate(names))
    c2_all = f"""import YuHalf.Cert.Check2Eval
{c2_imports}

/-!
# `YuHalf.Cert.Check2All`: Aggregated Check 2 Certificates Across All 19 Bands
-/

namespace YuHalf.Cert

open YuHalf.Cert.KernelEval
open YuHalf.Cert.Check2Eval

def allC2Bands : List BandSpec := [{c2_bands_list}]

theorem allC2Bands_eq : allC2Bands = allBands := rfl

def allC2Certs : List C2BandCert :=
  [{", ".join(f"Data.certC2_{n}" for n in names)}]

theorem check2_band_idx (i : Fin 19) :
    checkC2Band (allBands.get (i.cast rfl)) (allC2Certs.get (i.cast rfl)) = true := by
  rcases i with ⟨i, hi⟩
  match i with
{c2_thms}
  | n + 19 => omega

end YuHalf.Cert
"""
    with open(os.path.join(ROOT_DIR, "YuHalf", "Cert", "Check2All.lean"), "w") as f:
        f.write(c2_all)

    c4_bands_list = ", ".join(f"Data.bandC4_{n}" for n in names)
    c4_thms = "\n".join(f"  | {i} => exact Data.checkC4_{n}_true" for i, n in enumerate(names))
    c4_all = f"""import YuHalf.Cert.Check4Eval
{c4_imports}

/-!
# `YuHalf.Cert.Check4All`: Aggregated Check 4 Certificates Across All 19 Bands
-/

namespace YuHalf.Cert

open YuHalf.Cert.KernelEval
open YuHalf.Cert.Check4Eval

def allC4Bands : List BandSpec := [{c4_bands_list}]

theorem allC4Bands_eq : allC4Bands = allBands := rfl

def allC4Certs : List C4BandCert :=
  [{", ".join(f"Data.certC4_{n}" for n in names)}]

theorem check4_band_idx (i : Fin 19) :
    checkC4Band (allBands.get (i.cast rfl)) (allC4Certs.get (i.cast rfl)) = true := by
  rcases i with ⟨i, hi⟩
  match i with
{c4_thms}
  | n + 19 => omega

end YuHalf.Cert
"""
    with open(os.path.join(ROOT_DIR, "YuHalf", "Cert", "Check4All.lean"), "w") as f:
        f.write(c4_all)


def main():
    t_start = time.perf_counter()
    tasks = list(enumerate(ALL_BANDS))
    print(f"Exporting Check 2 & Check 4 certificates across {len(tasks)} bands using mp.Pool(8)...")
    with mp.Pool(8) as pool:
        c2_res = pool.map(export_c2_band, tasks)
        c4_res = pool.map(export_c4_band, tasks)

    tot_c2_chars = 0
    for name, n_chars, dt in c2_res:
        tot_c2_chars += n_chars
        print(f"  [C2 {name:3s}] {n_chars:6d} op-chars  ({dt:.2f}s)")
    tot_c4_leaves = 0
    for name, n_leaves, dt in c4_res:
        tot_c4_leaves += n_leaves
        print(f"  [C4 {name:3s}] {n_leaves:6d} leaves    ({dt:.2f}s)")

    print(f"ALL 38 RAW SHARDS EXPORTED & BIT-EXACT VERIFIED in {time.perf_counter() - t_start:.2f}s!")
    print(f"  Total C2 op-chars = {tot_c2_chars}, Total C4 leaves = {tot_c4_leaves}")


if __name__ == "__main__":
    main()
