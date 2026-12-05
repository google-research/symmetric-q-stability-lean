/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/
import YuQ9.Ell.EllR0637Hess
import YuQ9.Ell.EllTwoPtSound
import YuQ9.Ell.EllR0637TwoPtSlab0
import YuQ9.Ell.EllR0637TwoPtSlab1
import YuQ9.Ell.EllR0637TwoPtCollar
import YuQ9.Ell.EllR0637TwoPt4DPilot0
import YuQ9.Ell.EllR0637TwoPt4DPilot1

/-!
# `YuQ9.Ell.EllR0637Pilot`: Live End-to-End 2D + 4D Two-Point Positivity Pilot on `r = 0.637`

Combines the live-verified 2D Global Hessian (`EllR0637Hess_globalHessPos`) with pure-`Init`
`decide +kernel` 2D & 4D two-point shards (`EllR0637TwoPtSlab{0,1}`, `EllR0637TwoPtCollar`, and
`EllR0637TwoPt4DPilot*`) covering ALL leaf rules (`sbFast`, `sbMono`, `sbMVT`, `collarCone`,
`coneCS`, `t2`, `lip`, `pruned`) to prove concrete `0 ≤ twoPtOp` theorems on `r0637`.
-/

namespace YuQ9.Ell
open Set

/-- Complete Slab 0 (`a ∈ [1/32768, 1/16384]`, BOTH `k = ±l`, ALL `b, h, l`):
discharged globally by pure-kernel 2D Sheppard–Borell certificate `EllR0637TwoPtSlab0`. -/
theorem EllR0637_slab0_twoPt_nonneg (signKNeg : Bool) {a b h l : ℝ}
    (ha1 : (1 : ℝ) / 32768 ≤ a) (ha2 : a ≤ 1 / 16384)
    (hab : a ≤ b) (hsum : a + b ≤ 1) (hh0 : 0 ≤ h) (hl0 : 0 ≤ l)
    (hap : a + h ∈ Icc (0 : ℝ) 1) (ham : a - h ∈ Icc (0 : ℝ) 1)
    (hbp : b + l ∈ Icc (0 : ℝ) 1) (hbm : b - l ∈ Icc (0 : ℝ) 1) :
    0 ≤ twoPtOp EllR0637Hess_specReal.r (ellPhiTilde EllR0637Hess_specReal) a b h (if signKNeg then -l else l) := by
  obtain ⟨hsp, hsin, hhess⟩ := EllR0637Hess_globalHessPos
  have hchk : checkEll2DShard EllR0637Hess_spec signKNeg EllR0637TwoPtSlab0_th0B EllR0637TwoPtSlab0_thSbB
      EllR0637TwoPtSlab0_nR0 EllR0637TwoPtSlab0_nSb EllR0637TwoPtSlab0_ppfTbl
      EllR0637TwoPtSlab0_hCap EllR0637TwoPtSlab0_lCap
      EllR0637TwoPtSlab0_aLo EllR0637TwoPtSlab0_aHi EllR0637TwoPtSlab0_bLo EllR0637TwoPtSlab0_bHi
      EllR0637TwoPtSlab0_tree = true := by
    cases signKNeg
    · exact EllR0637TwoPtSlab0_ok_otherSign
    · exact EllR0637TwoPtSlab0_ok
  exact checkEll2DShard_sound hsp hsin hhess (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by unfold EllR0637TwoPtSlab0_aLo qToReal; norm_num)
    (by unfold EllR0637TwoPtSlab0_aHi qToReal; norm_num)
    (by unfold EllR0637TwoPtSlab0_bLo qToReal; norm_num)
    (by unfold EllR0637TwoPtSlab0_bHi qToReal; norm_num)
    hchk
    (by unfold EllR0637TwoPtSlab0_aLo qToReal; norm_num; linarith)
    (by unfold EllR0637TwoPtSlab0_aHi qToReal; norm_num; linarith)
    (by unfold EllR0637TwoPtSlab0_bLo qToReal; norm_num; linarith)
    (by unfold EllR0637TwoPtSlab0_bHi qToReal; norm_num; linarith)
    hab hsum hh0 (by unfold EllR0637TwoPtSlab0_hCap qToReal; norm_num; linarith [hap.2, ham.1])
    hl0 (by unfold EllR0637TwoPtSlab0_lCap qToReal; norm_num; linarith [hbp.2, hbm.1])
    hap ham hbp hbm

/-- Complete Slab 1 (`a ∈ [1/16384, 1/8192]`, BOTH `k = ±l`, ALL `b, h, l`):
discharged globally by pure-kernel 2D Sheppard–Borell certificate `EllR0637TwoPtSlab1`. -/
theorem EllR0637_slab1_twoPt_nonneg (signKNeg : Bool) {a b h l : ℝ}
    (ha1 : (1 : ℝ) / 16384 ≤ a) (ha2 : a ≤ 1 / 8192)
    (hab : a ≤ b) (hsum : a + b ≤ 1) (hh0 : 0 ≤ h) (hl0 : 0 ≤ l)
    (hap : a + h ∈ Icc (0 : ℝ) 1) (ham : a - h ∈ Icc (0 : ℝ) 1)
    (hbp : b + l ∈ Icc (0 : ℝ) 1) (hbm : b - l ∈ Icc (0 : ℝ) 1) :
    0 ≤ twoPtOp EllR0637Hess_specReal.r (ellPhiTilde EllR0637Hess_specReal) a b h (if signKNeg then -l else l) := by
  obtain ⟨hsp, hsin, hhess⟩ := EllR0637Hess_globalHessPos
  have hchk : checkEll2DShard EllR0637Hess_spec signKNeg EllR0637TwoPtSlab1_th0B EllR0637TwoPtSlab1_thSbB
      EllR0637TwoPtSlab1_nR0 EllR0637TwoPtSlab1_nSb EllR0637TwoPtSlab1_ppfTbl
      EllR0637TwoPtSlab1_hCap EllR0637TwoPtSlab1_lCap
      EllR0637TwoPtSlab1_aLo EllR0637TwoPtSlab1_aHi EllR0637TwoPtSlab1_bLo EllR0637TwoPtSlab1_bHi
      EllR0637TwoPtSlab1_tree = true := by
    cases signKNeg
    · exact EllR0637TwoPtSlab1_ok_otherSign
    · exact EllR0637TwoPtSlab1_ok
  exact checkEll2DShard_sound hsp hsin hhess (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by unfold EllR0637TwoPtSlab1_aLo qToReal; norm_num)
    (by unfold EllR0637TwoPtSlab1_aHi qToReal; norm_num)
    (by unfold EllR0637TwoPtSlab1_bLo qToReal; norm_num)
    (by unfold EllR0637TwoPtSlab1_bHi qToReal; norm_num)
    hchk
    (by unfold EllR0637TwoPtSlab1_aLo qToReal; norm_num; linarith)
    (by unfold EllR0637TwoPtSlab1_aHi qToReal; norm_num; linarith)
    (by unfold EllR0637TwoPtSlab1_bLo qToReal; norm_num; linarith)
    (by unfold EllR0637TwoPtSlab1_bHi qToReal; norm_num; linarith)
    hab hsum hh0 (by unfold EllR0637TwoPtSlab1_hCap qToReal; norm_num; linarith [hap.2, ham.1])
    hl0 (by unfold EllR0637TwoPtSlab1_lCap qToReal; norm_num; linarith [hbp.2, hbm.1])
    hap ham hbp hbm

/-- Real 2D ray-cone collar on Slab 2 strip 0 (`signKNeg = true`):
discharged by pure-kernel `collarCone` certificate `EllR0637TwoPtCollar`. -/
theorem EllR0637_slab2_collar_twoPt_nonneg {a b h l : ℝ}
    (ha1 : qToReal EllR0637TwoPtCollar_aLo ≤ a) (ha2 : a ≤ qToReal EllR0637TwoPtCollar_aHi)
    (hb1 : qToReal EllR0637TwoPtCollar_bLo ≤ b) (hb2 : b ≤ qToReal EllR0637TwoPtCollar_bHi)
    (hab : a ≤ b) (hsum : a + b ≤ 1)
    (hh0 : 0 ≤ h) (hhCap : h ≤ qToReal EllR0637TwoPtCollar_hCap)
    (hl0 : 0 ≤ l) (hlCap : l ≤ qToReal EllR0637TwoPtCollar_lCap)
    (hap : a + h ∈ Icc (0 : ℝ) 1) (ham : a - h ∈ Icc (0 : ℝ) 1)
    (hbp : b + l ∈ Icc (0 : ℝ) 1) (hbm : b - l ∈ Icc (0 : ℝ) 1) :
    0 ≤ twoPtOp EllR0637Hess_specReal.r (ellPhiTilde EllR0637Hess_specReal) a b h (-l) := by
  obtain ⟨hsp, hsin, hhess⟩ := EllR0637Hess_globalHessPos
  simpa [EllR0637Hess_specReal] using checkEll2DShard_sound hsp hsin hhess (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by unfold EllR0637TwoPtCollar_aLo qToReal; norm_num)
    (by unfold EllR0637TwoPtCollar_aHi qToReal; norm_num)
    (by unfold EllR0637TwoPtCollar_bLo qToReal; norm_num)
    (by unfold EllR0637TwoPtCollar_bHi qToReal; norm_num)
    EllR0637TwoPtCollar_ok ha1 ha2 hb1 hb2 hab hsum hh0 hhCap hl0 hlCap hap ham hbp hbm

/-- Real 4D pilot shard #0 (`EllR0637TwoPt4DPilot0`, `30` leaves, `stats={'nodes': 59, 'lip': 20, 'sbMono': 3, 't2': 7}`):
discharged by pure-kernel `checkEll4DShard` (`decide +kernel`). -/
theorem EllR0637_4d_pilot0_twoPt_nonneg {a b h l : ℝ}
    (hslab : InSlab EllR0637TwoPt4DPilot0_sb a b h l)
    (hmem : InBox4Q EllR0637TwoPt4DPilot0_box (a + h) (a - h) (b + l) (b - l)) :
    0 ≤ twoPtOp EllR0637Hess_specReal.r (ellPhiTilde EllR0637Hess_specReal) a b h (-l) := by
  obtain ⟨hsp, hsin, hhess⟩ := EllR0637Hess_globalHessPos
  simpa [EllR0637Hess_specReal] using checkEll4DShard_sound hsp hsin hhess
    (by unfold SlabBoundsQ.denPos EllR0637TwoPt4DPilot0_sb; decide)
    (by unfold Box4Q.denPos EllR0637TwoPt4DPilot0_box; decide)
    (by unfold EllR0637TwoPt4DPilot0_box qToReal; norm_num)
    EllR0637TwoPt4DPilot0_ok hslab hmem

/-- Real 4D pilot shard #1 (`EllR0637TwoPt4DPilot1`, `9` leaves, `stats={'nodes': 17, 'sbMono': 4, 'coneCS': 4, 'lip': 1}`):
discharged by pure-kernel `checkEll4DShard` (`decide +kernel`). -/
theorem EllR0637_4d_pilot1_twoPt_nonneg {a b h l : ℝ}
    (hslab : InSlab EllR0637TwoPt4DPilot1_sb a b h l)
    (hmem : InBox4Q EllR0637TwoPt4DPilot1_box (a + h) (a - h) (b + l) (b - l)) :
    0 ≤ twoPtOp EllR0637Hess_specReal.r (ellPhiTilde EllR0637Hess_specReal) a b h (-l) := by
  obtain ⟨hsp, hsin, hhess⟩ := EllR0637Hess_globalHessPos
  simpa [EllR0637Hess_specReal] using checkEll4DShard_sound hsp hsin hhess
    (by unfold SlabBoundsQ.denPos EllR0637TwoPt4DPilot1_sb; decide)
    (by unfold Box4Q.denPos EllR0637TwoPt4DPilot1_box; decide)
    (by unfold EllR0637TwoPt4DPilot1_box qToReal; norm_num)
    EllR0637TwoPt4DPilot1_ok hslab hmem

end YuQ9.Ell
