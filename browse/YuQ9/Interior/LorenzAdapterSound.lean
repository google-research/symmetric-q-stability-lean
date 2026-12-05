/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/
import YuQ9.Interior.LorenzAdapterEval
import YuQ9.Interior.SmoothBridgeSound
import YuQ9.Ell.InteriorAnchorsEnds

/-!
# `YuQ9.Interior.LorenzAdapterSound`: Soundness of 1D SOS Channel Summaries & Lorenz Discharges

Proves complete soundness of `YuQ9.Interior.LorenzAdapterEval` against
`YuQ9.Ell.InteriorAnchorsEnds`, `YuQ9.Interior.SlabSoundCore`, and
`YuQ9.Interior.SmoothBridgeSound`:

1. **`u1dSummariesValid_of_endAnchor`**: lifts any pure-kernel `checkU1DList = true` shard for
   a certified `EndAnchorId` (`low_r0400..0480` or `hi_r0725..0820`) into `U1DSummaryValid`.
2. **`lorenzBoundValid_of_U1DSummary`**: unified 5-channel bridge (`b`, `1-b`, `u`, `v`, `f`)
   connecting `U1DSummaryValid` directly to `YuQ9.Interior.LorenzBoundValid`.
3. **`checkLeafLorenzPointwise_sound`** & **`checkShardLorenzPointwise_sound`**: discharges
   pointwise `LorenzCutValid` on standard shards.
4. **`checkSmoothShardsLorenzSum_sound`**: discharges leaf-sum `SmoothBridge.LorenzListValid`
   across all smooth shards of a slab (`Slab32`, `Slab33`) WITHOUT rebuilding `LowBeta`!
5. **`checkShardLorenzOrPatch_sound`**, **`shard_step_pointwise`**, **`shard_step_lorenz_or_patch`**:
   combines the pointwise fast-path with frozen-dual slack patching (`u.rhs := s.uBound`)
   against already-compiled `Poly3D` shards WITHOUT rebuilding `Poly3DCert` or `SlabXXDataB*`!

ZERO `sorry`, ZERO `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

namespace YuQ9.Interior.LorenzAdapter

open Set QStab
open YuQ9.Ell
open YuQ9.Ell.PolySOSEval (PolySOSCertKron)
open YuQ9.Ell.SqrtIdealSOSEval (SqrtSOSCertKron)
open YuQ9.Ell.SOSChannelEval (QVal qValid qNonneg qLe qEq U1DEnvCert ChannelKind channelMuHi checkU1DEnv)
open YuQ9.Ell.InteriorAnchorsEnds
open YuQ9.Cert (QInt qNorm qAdd qSub qMul qAddN qSubN qMulN)
open YuQ9.Cert.Base97Eval (RatPair)
open YuQ9.Cert.Base97Sound (ratReal)
open YuQ9.Cert.Poly3D (Poly3DSpec Poly3DCert checkPoly3D)
open YuQ9.Cert.LeafPolyBridge (LorenzChan LorenzCutUse CertLeafData FourierCutEntry
  FourierCutValid LorenzCutValid LeafCertified lorenzCutPolyReal
  rpToQ checkCertLeaf checkCertLeaf_sound checkShardAgainstPoly3D)
open YuQ9.Interior (lorenzChanHingeReal LorenzBoundValid lorenzCutValid_of_bound
  checkShardAgainstPoly3D_sound_lorenz)
open YuQ9.Interior.SmoothBridge (SmoothLeafData LorenzListValid)

/-! ## 1. Real Conversions Between `QVal`, `QInt`, and `RatPair` -/

private lemma evalQVal_qIntToQVal (q : QInt) : evalQVal (qIntToQVal q) = q.toReal := rfl

private lemma evalQVal_rpToQVal (q : RatPair) : evalQVal (rpToQVal q) = ratReal q := rfl

private lemma ratReal_qValToRP (q : QVal) : ratReal (qValToRP q) = evalQVal q := rfl

private lemma toReal_qValToQInt (q : QVal) : (qValToQInt q).toReal = evalQVal q := rfl

private lemma toReal_rpToQ (q : RatPair) : (rpToQ q).toReal = ratReal q := rfl

private lemma qInt_valid_of_qVal {q : QVal} (h : qValid q = true) : (qValToQInt q).valid = true := h

private lemma qInt_valid_of_rp {q : RatPair} (h : qValid (rpToQVal q) = true) : (rpToQ q).valid = true := h

private lemma qAddN_valid {x y : QInt} (hx : x.valid = true) (hy : y.valid = true) :
    (qAddN x y).valid = true :=
  YuQ9.Cert.qNorm_valid (YuQ9.Cert.qAdd_valid hx hy)

private lemma qAddN_toReal {x y : QInt} (hx : x.valid = true) (hy : y.valid = true) :
    (qAddN x y).toReal = x.toReal + y.toReal := by
  rw [show qAddN x y = qNorm (qAdd x y) from rfl,
      YuQ9.Cert.qNorm_toReal (YuQ9.Cert.qAdd_valid hx hy),
      YuQ9.Cert.qAdd_toReal hx hy]

private lemma qSubN_valid {x y : QInt} (hx : x.valid = true) (hy : y.valid = true) :
    (qSubN x y).valid = true :=
  YuQ9.Cert.qNorm_valid (YuQ9.Cert.qSub_valid hx hy)

private lemma qSubN_toReal {x y : QInt} (hx : x.valid = true) (hy : y.valid = true) :
    (qSubN x y).toReal = x.toReal - y.toReal := by
  rw [show qSubN x y = qNorm (qSub x y) from rfl,
      YuQ9.Cert.qNorm_toReal (YuQ9.Cert.qSub_valid hx hy),
      YuQ9.Cert.qSub_toReal hx hy]

private lemma qMulN_valid {x y : QInt} (hx : x.valid = true) (hy : y.valid = true) :
    (qMulN x y).valid = true :=
  YuQ9.Cert.qNorm_valid (YuQ9.Cert.qMul_valid hx hy)

private lemma qMulN_toReal {x y : QInt} (hx : x.valid = true) (hy : y.valid = true) :
    (qMulN x y).toReal = x.toReal * y.toReal := by
  rw [show qMulN x y = qNorm (qMul x y) from rfl,
      YuQ9.Cert.qNorm_toReal (YuQ9.Cert.qMul_valid hx hy),
      YuQ9.Cert.qMul_toReal]

/-! ## 2. `U1DSummaryValid` & Lifting from `YuQ9.Ell.InteriorAnchorsEnds` -/

/-- Semantic validity of a `U1DSummary`: `rAnc, mu ∈ [0, 1]`, `uBound` valid, and there exists
a `TwoPointValid` envelope `Φ` at `rAnc` with `U_Phi Φ tau mu ≤ uBound`. -/
def U1DSummaryValid (s : U1DSummary) : Prop :=
  0 ≤ evalQVal s.rAnc ∧ evalQVal s.rAnc ≤ 1 ∧
  0 ≤ evalQVal s.mu ∧ evalQVal s.mu ≤ 1 ∧
  qValid s.uBound = true ∧
  ∃ Φ : ℝ → ℝ → ℝ, TwoPointValid (evalQVal s.rAnc) Φ ∧
    U_Phi Φ (evalQVal s.tau) (evalQVal s.mu) ≤ evalQVal s.uBound

theorem u1dSummaryValid_of_checkU1DEnv
    {polyCerts : List PolySOSCertKron} {sqrtCerts : List SqrtSOSCertKron}
    {rAnc : QVal} {c : U1DEnvCert}
    (hr0 : 0 ≤ evalQVal rAnc) (hr1 : evalQVal rAnc ≤ 1)
    (hEnv : TwoPointValid (evalQVal rAnc) (envelopePhi polyCerts sqrtCerts))
    (hchk : checkU1DEnv polyCerts sqrtCerts c = true) :
    U1DSummaryValid (certToSummary rAnc c) := by
  have hU := U_Phi_le_of_checkU1DEnv hchk
  unfold checkU1DEnv at hchk
  obtain ⟨hokP, _⟩ := (YuQ9.Ell.band_eq_true_iff _ _).mp hchk
  obtain ⟨hmu0, hokP⟩ := (YuQ9.Ell.band_eq_true_iff _ _).mp hokP
  obtain ⟨hmu1, hokP⟩ := (YuQ9.Ell.band_eq_true_iff _ _).mp hokP
  obtain ⟨_, huV⟩ := (YuQ9.Ell.band_eq_true_iff _ _).mp hokP
  have h1 : evalQVal ⟨1, 1⟩ = 1 := by simp [evalQVal]
  refine ⟨hr0, hr1, (qNonneg_sound hmu0).2, by simpa [h1, certToSummary] using (qLe_sound hmu1).2.2, huV,
    envelopePhi polyCerts sqrtCerts, hEnv, hU⟩

theorem u1dSummariesValid_of_checkU1DList
    {polyCerts : List PolySOSCertKron} {sqrtCerts : List SqrtSOSCertKron}
    {rAnc : QVal} {cs : List U1DEnvCert}
    (hr0 : 0 ≤ evalQVal rAnc) (hr1 : evalQVal rAnc ≤ 1)
    (hEnv : TwoPointValid (evalQVal rAnc) (envelopePhi polyCerts sqrtCerts))
    (hchk : checkU1DList polyCerts sqrtCerts cs = true) :
    ∀ s ∈ cs.map (certToSummary rAnc), U1DSummaryValid s := by
  intro s hs
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hs
  exact u1dSummaryValid_of_checkU1DEnv hr0 hr1 hEnv (List.all_eq_true.mp hchk c hc)

lemma endAnchorR_mem_Icc (id : EndAnchorId) :
    0 ≤ evalQVal (endAnchorR id) ∧ evalQVal (endAnchorR id) ≤ 1 := by
  cases id <;>
    simp [endAnchorR, evalQVal,
      YuQ9.Ell.InteriorAnchorsLow.low_r0400_rAnc,
      YuQ9.Ell.InteriorAnchorsLow.low_r0430_rAnc,
      YuQ9.Ell.InteriorAnchorsLow.low_r0465_rAnc,
      YuQ9.Ell.InteriorAnchorsLow.low_r0480_rAnc,
      YuQ9.Ell.InteriorAnchorsHigh.hi_r0725_rAnc,
      YuQ9.Ell.InteriorAnchorsHigh.hi_r0735_rAnc,
      YuQ9.Ell.InteriorAnchorsHigh.hi_r0746_rAnc,
      YuQ9.Ell.InteriorAnchorsHigh.hi_r0756_rAnc,
      YuQ9.Ell.InteriorAnchorsHigh.hi_r0767_rAnc,
      YuQ9.Ell.InteriorAnchorsHigh.hi_r0778_rAnc,
      YuQ9.Ell.InteriorAnchorsHigh.hi_r0789_rAnc,
      YuQ9.Ell.InteriorAnchorsHigh.hi_r0795_rAnc,
      YuQ9.Ell.InteriorAnchorsHigh.hi_r0797_rAnc,
      YuQ9.Ell.InteriorAnchorsHigh.hi_r0800_rAnc,
      YuQ9.Ell.InteriorAnchorsHigh.hi_r0820_rAnc] <;>
    norm_num

/-- Lift any pure-kernel `checkU1DList` shard directly from a certified `EndAnchorId`! -/
theorem u1dSummariesValid_of_endAnchor (id : EndAnchorId) {cs : List U1DEnvCert}
    (hchk : checkU1DList (endAnchorPolyCerts id) (endAnchorSqrtCerts id) cs = true) :
    ∀ s ∈ cs.map (certToSummary (endAnchorR id)), U1DSummaryValid s := by
  obtain ⟨hr0, hr1⟩ := endAnchorR_mem_Icc id
  exact u1dSummariesValid_of_checkU1DList hr0 hr1 (endAnchor_twoPointValid id) hchk

/-! ## 3. Unified 5-Channel Soundness (`lorenzBoundValid_of_U1DSummary`) -/

private lemma boxDomOk_sound {rHi bLo bHi : QInt} (h : boxDomOk rHi bLo bHi = true) :
    0 ≤ rHi.toReal ∧ 0 ≤ bLo.toReal ∧ bLo.toReal ≤ bHi.toReal ∧ bHi.toReal ≤ 1 ∧
    qValid (qIntToQVal bLo) = true ∧ qValid (qIntToQVal bHi) = true := by
  unfold boxDomOk at h
  obtain ⟨hr, h⟩ := (YuQ9.Cert.band_eq_true _ _).mp h
  obtain ⟨hb0, h⟩ := (YuQ9.Cert.band_eq_true _ _).mp h
  obtain ⟨hble, hb1⟩ := (YuQ9.Cert.band_eq_true _ _).mp h
  have h0 : evalQVal ⟨0, 1⟩ = 0 := by simp [evalQVal]
  have h1 : evalQVal ⟨1, 1⟩ = 1 := by simp [evalQVal]
  refine ⟨(qNonneg_sound hr).2,
    by simpa [h0, evalQVal_qIntToQVal] using (qLe_sound hb0).2.2,
    by simpa [evalQVal_qIntToQVal] using (qLe_sound hble).2.2,
    by simpa [h1, evalQVal_qIntToQVal] using (qLe_sound hb1).2.2,
    (qLe_sound hb0).2.1, (qLe_sound hble).2.1⟩

private lemma sectionLaw_d_mem_Icc {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : YuQ9.Base97.SectionLaw ι) (z : ι → Bool) : S.d z ∈ Icc (0 : ℝ) 1 := by
  rcases S.hd_vals z with hd | hd <;> rw [hd] <;> norm_num

private lemma sectionLaw_abs_c_add_d {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : YuQ9.Base97.SectionLaw ι) (z : ι → Bool) : |S.c z| + S.d z ≤ 1 := by
  have hcd := S.hcd z
  rcases S.hc_vals z with hc | hc | hc <;> rw [hc] at hcd ⊢ <;> norm_num at hcd ⊢ <;> linarith

/-- **Unified 5-Channel Bridge (`b`, `1-b`, `u`, `v`, `f`) from `U1DSummaryValid` to `LorenzBoundValid`!** -/
theorem lorenzBoundValid_of_U1DSummary {rHi bLo bHi : QInt} {u : LorenzCutUse} {s : U1DSummary}
    (hs : U1DSummaryValid s)
    (hdom : boxDomOk rHi bLo bHi = true)
    (hcov : summaryCoversCut rHi bLo bHi u s = true) :
    0 ≤ ratReal u.w ∧ qValid (rpToQVal u.w) = true ∧ qValid (rpToQVal u.rhs) = true ∧
    LorenzBoundValid rHi.toReal bLo.toReal bHi.toReal u.ch (ratReal u.tau) (evalQVal s.uBound) := by
  obtain ⟨hrA0, hrA1, hmu0, hmu1, _, Φ, hΦ, hU⟩ := hs
  obtain ⟨_, hbLo0, hble, hbHi1, hbLoV, hbHiV⟩ := boxDomOk_sound hdom
  unfold summaryCoversCut at hcov
  obtain ⟨hrle, hcov⟩ := (YuQ9.Cert.band_eq_true _ _).mp hcov
  obtain ⟨hmule, hcov⟩ := (YuQ9.Cert.band_eq_true _ _).mp hcov
  obtain ⟨htaueq, hcov⟩ := (YuQ9.Cert.band_eq_true _ _).mp hcov
  obtain ⟨hwnn, hrhsV⟩ := (YuQ9.Cert.band_eq_true _ _).mp hcov
  have hrHi_le : rHi.toReal ≤ evalQVal s.rAnc := by
    simpa [evalQVal_qIntToQVal] using (qLe_sound hrle).2.2
  have hmu_le : evalQVal (channelMuQ u.ch bLo bHi) ≤ evalQVal s.mu := (qLe_sound hmule).2.2
  have htau_eq : ratReal u.tau = evalQVal s.tau := by
    simpa [evalQVal_rpToQVal] using (qEq_sound htaueq).2.2
  have hw0 : 0 ≤ ratReal u.w := by simpa [evalQVal_rpToQVal] using (qNonneg_sound hwnn).2
  have hwV : qValid (rpToQVal u.w) = true := (qNonneg_sound hwnn).1
  refine ⟨hw0, hwV, hrhsV, ?_⟩
  intro ι _ _ S r hr0 hrr0 hSβLo hSβHi
  have hrrA : r ≤ evalQVal s.rAnc := le_trans hrr0 hrHi_le
  have hdIcc : ∀ z, S.d z ∈ Icc (0 : ℝ) 1 := sectionLaw_d_mem_Icc S
  have hd0 : ∀ z, 0 ≤ S.d z := fun z => (hdIcc z).1
  have hcd : ∀ z, |S.c z| + S.d z ≤ 1 := sectionLaw_abs_c_add_d S
  have hbl_pos : (0 : ℝ) < (bLo.d : ℝ) := qValid_pos hbLoV
  have hbh_pos : (0 : ℝ) < (bHi.d : ℝ) := qValid_pos hbHiV
  rw [htau_eq]
  cases hch : u.ch with
  | b =>
    have hmuEq : evalQVal (channelMuQ .b bLo bHi) = bHi.toReal := rfl
    rw [hch, hmuEq] at hmu_le
    have hmono := monotoneOn_U_Phi hΦ (evalQVal s.tau) ⟨le_trans hbLo0 hble, hbHi1⟩ ⟨hmu0, hmu1⟩ hmu_le
    have hbase := lorenz_channel_b hr0 hrrA hrA1 hΦ hdIcc hSβHi hbHi1 (evalQVal s.tau)
    have hrew : (fun z => lorenzChanHingeReal rHi.toReal .b (evalQVal s.tau) (S.a r z) (S.b r z)) =
        fun z => max (T r S.d z - evalQVal s.tau) 0 :=
      funext fun z => by simp only [lorenzChanHingeReal, YuQ9.Base97.SectionLaw.b, max_comm]
    rw [hrew]; exact hbase.trans (hmono.trans hU)
  | oneSubB =>
    have hmuEq : evalQVal (channelMuQ .oneSubB bLo bHi) = 1 - bLo.toReal := by
      unfold channelMuQ lorenzChanToKind channelMuHi qIntToQVal evalQVal QInt.toReal
      simp only [Int.cast_sub, Int.ofNat_eq_natCast, Int.cast_natCast]
      field_simp [hbl_pos.ne']
    rw [hch, hmuEq] at hmu_le
    have hmono := monotoneOn_U_Phi hΦ (evalQVal s.tau) ⟨by linarith, by linarith⟩ ⟨hmu0, hmu1⟩ hmu_le
    have hbase := lorenz_channel_one_sub_b hr0 hrrA hrA1 hΦ hdIcc hbLo0 hSβLo (evalQVal s.tau)
    have hrew : (fun z => lorenzChanHingeReal rHi.toReal .oneSubB (evalQVal s.tau) (S.a r z) (S.b r z)) =
        fun z => max (1 - T r S.d z - evalQVal s.tau) 0 :=
      funext fun z => by simp only [lorenzChanHingeReal, YuQ9.Base97.SectionLaw.b, max_comm]
    rw [hrew]; exact hbase.trans (hmono.trans hU)
  | u =>
    have hmuEq : evalQVal (channelMuQ .u bLo bHi) = (1 - bLo.toReal) / 2 := by
      unfold channelMuQ lorenzChanToKind channelMuHi qIntToQVal evalQVal QInt.toReal
      simp only [Int.cast_sub, Int.ofNat_eq_natCast, Int.cast_natCast, Nat.cast_mul, Nat.cast_ofNat]
      field_simp [hbl_pos.ne']
    rw [hch, hmuEq] at hmu_le
    have hmono := monotoneOn_U_Phi hΦ (evalQVal s.tau) ⟨by linarith, by linarith⟩ ⟨hmu0, hmu1⟩ hmu_le
    have hbase := lorenz_channel_u hr0 hrrA hrA1 hΦ hcd hd0 S.hc_bal hbLo0 hSβLo (evalQVal s.tau)
    have hrew : (fun z => lorenzChanHingeReal rHi.toReal .u (evalQVal s.tau) (S.a r z) (S.b r z)) =
        fun z => (max ((1 - T r S.d z + T r S.c z) / 2 - evalQVal s.tau) 0 +
                  max ((1 - T r S.d z - T r S.c z) / 2 - evalQVal s.tau) 0) / 2 :=
      funext fun z => by
        simp only [lorenzChanHingeReal, YuQ9.Base97.SectionLaw.a, YuQ9.Base97.SectionLaw.b]
        rw [show (1 + T r S.c z - T r S.d z) / 2 = (1 - T r S.d z + T r S.c z) / 2 by ring,
            show (1 - T r S.c z - T r S.d z) / 2 = (1 - T r S.d z - T r S.c z) / 2 by ring,
            max_comm (0 : ℝ), max_comm (0 : ℝ)]
        ring
    rw [hrew]; exact hbase.trans (hmono.trans hU)
  | v =>
    have hmuEq : evalQVal (channelMuQ .v bLo bHi) = (1 + bHi.toReal) / 2 := by
      unfold channelMuQ lorenzChanToKind channelMuHi qIntToQVal evalQVal QInt.toReal
      simp only [Int.cast_add, Int.ofNat_eq_natCast, Int.cast_natCast, Nat.cast_mul, Nat.cast_ofNat]
      field_simp [hbh_pos.ne']
    rw [hch, hmuEq] at hmu_le
    have hmono := monotoneOn_U_Phi hΦ (evalQVal s.tau) ⟨by linarith, by linarith⟩ ⟨hmu0, hmu1⟩ hmu_le
    have hbase := lorenz_channel_v hr0 hrrA hrA1 hΦ hcd hd0 S.hc_bal hSβHi hbHi1 (evalQVal s.tau)
    have hrew : (fun z => lorenzChanHingeReal rHi.toReal .v (evalQVal s.tau) (S.a r z) (S.b r z)) =
        fun z => (max ((1 + T r S.d z + T r S.c z) / 2 - evalQVal s.tau) 0 +
                  max ((1 + T r S.d z - T r S.c z) / 2 - evalQVal s.tau) 0) / 2 :=
      funext fun z => by
        simp only [lorenzChanHingeReal, YuQ9.Base97.SectionLaw.a, YuQ9.Base97.SectionLaw.b]
        rw [show (1 + T r S.c z + T r S.d z) / 2 = (1 + T r S.d z + T r S.c z) / 2 by ring,
            show (1 - T r S.c z + T r S.d z) / 2 = (1 + T r S.d z - T r S.c z) / 2 by ring,
            max_comm (0 : ℝ), max_comm (0 : ℝ)]
        ring
    rw [hrew]; exact hbase.trans (hmono.trans hU)
  | f =>
    have hmuEq : evalQVal (channelMuQ .f bLo bHi) = 1 / 2 := by
      unfold channelMuQ lorenzChanToKind channelMuHi evalQVal; norm_num
    rw [hch, hmuEq] at hmu_le
    have hmono := monotoneOn_U_Phi hΦ (evalQVal s.tau) (by norm_num) ⟨hmu0, hmu1⟩ hmu_le
    have hbase := lorenz_f_channel_four_hinge hr0 hrr0 hrHi_le hrA1 hΦ hcd hd0 S.hc_bal (evalQVal s.tau)
    have hrew : (fun z => lorenzChanHingeReal rHi.toReal .f (evalQVal s.tau) (S.a r z) (S.b r z)) =
        fun z =>
          let f1 := (1 + T r S.c z + rHi.toReal * T r S.d z) / 2
          let f2 := (1 + T r S.c z - rHi.toReal * T r S.d z) / 2
          (max (f1 - evalQVal s.tau) 0 + max (1 - f1 - evalQVal s.tau) 0 +
           max (f2 - evalQVal s.tau) 0 + max (1 - f2 - evalQVal s.tau) 0) / 4 :=
      funext fun z => by
        simp only [lorenzChanHingeReal, YuQ9.Base97.SectionLaw.a, YuQ9.Base97.SectionLaw.b]
        rw [show (1 - T r S.c z - rHi.toReal * T r S.d z) / 2 =
                1 - (1 + T r S.c z + rHi.toReal * T r S.d z) / 2 by ring,
            show (1 - T r S.c z + rHi.toReal * T r S.d z) / 2 =
                1 - (1 + T r S.c z - rHi.toReal * T r S.d z) / 2 by ring,
            max_comm (0 : ℝ), max_comm (0 : ℝ), max_comm (0 : ℝ), max_comm (0 : ℝ)]
        ring
    rw [hrew]
    exact hbase.trans ((min_le_left _ _).trans (hmono.trans hU))

/-! ## 4. Soundness of `findBestSummary`, Pointwise, Leaf-Sum, and Patch Checkers -/

private lemma findBestSummaryAux_sound {rHi bLo bHi : QInt} {u : LorenzCutUse} :
    ∀ (ls : List U1DSummary) (best : Option U1DSummary) (s : U1DSummary),
      (∀ b, best = some b → summaryCoversCut rHi bLo bHi u b = true) →
      findBestSummaryAux rHi bLo bHi u ls best = some s →
      (s ∈ ls ∨ best = some s) ∧ summaryCoversCut rHi bLo bHi u s = true
  | [], best, s, hbest, h => by
    unfold findBestSummaryAux at h
    exact ⟨Or.inr h, hbest s h⟩
  | x :: rest, best, s, hbest, h => by
    unfold findBestSummaryAux at h
    split_ifs at h with hcov
    · cases best with
      | none =>
        obtain ⟨hmem, hc⟩ := findBestSummaryAux_sound rest (some x) s (fun _ hb => by cases hb; exact hcov) h
        rcases hmem with hr | heq
        · exact ⟨Or.inl (List.mem_cons_of_mem _ hr), hc⟩
        · cases heq; exact ⟨Or.inl (List.mem_cons_self ..), hc⟩
      | some b =>
        dsimp only at h
        split_ifs at h with hle
        · obtain ⟨hmem, hc⟩ := findBestSummaryAux_sound rest (some x) s (fun _ hb => by cases hb; exact hcov) h
          rcases hmem with hr | heq
          · exact ⟨Or.inl (List.mem_cons_of_mem _ hr), hc⟩
          · cases heq; exact ⟨Or.inl (List.mem_cons_self ..), hc⟩
        · obtain ⟨hmem, hc⟩ := findBestSummaryAux_sound rest (some b) s
            (fun _ hb => by cases hb; exact hbest b rfl) h
          rcases hmem with hr | heq
          · exact ⟨Or.inl (List.mem_cons_of_mem _ hr), hc⟩
          · cases heq; exact ⟨Or.inr rfl, hc⟩
    · obtain ⟨hmem, hc⟩ := findBestSummaryAux_sound rest best s hbest h
      rcases hmem with hr | heq
      · exact ⟨Or.inl (List.mem_cons_of_mem _ hr), hc⟩
      · exact ⟨Or.inr heq, hc⟩

theorem findBestSummary_sound {rHi bLo bHi : QInt} {u : LorenzCutUse}
    {summaries : List U1DSummary} {s : U1DSummary}
    (h : findBestSummary rHi bLo bHi u summaries = some s) :
    s ∈ summaries ∧ summaryCoversCut rHi bLo bHi u s = true := by
  obtain ⟨hm, hc⟩ := findBestSummaryAux_sound summaries none s (fun _ hb => by cases hb) h
  rcases hm with hm | hnone
  · exact ⟨hm, hc⟩
  · cases hnone

/-- Pointwise single-leaf Lorenz discharge from `checkLeafLorenzPointwise = true`. -/
theorem checkLeafLorenzPointwise_sound {summaries : List U1DSummary}
    (hS : ∀ s ∈ summaries, U1DSummaryValid s) {lf : CertLeafData}
    (hchk : checkLeafLorenzPointwise summaries lf = true) :
    ∀ u ∈ lf.lorenz, LorenzCutValid lf.box.rHi.toReal lf.box.bLo.toReal lf.box.bHi.toReal u := by
  unfold checkLeafLorenzPointwise at hchk
  cases hlor : lf.lorenz with
  | nil => intro _ hu; cases hu
  | cons u0 rest =>
    rw [hlor] at hchk
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at hchk
    obtain ⟨hdom, hall⟩ := (YuQ9.Cert.band_eq_true _ _).mp hchk
    intro u hu
    have hu_ok := List.all_eq_true.mp hall u hu
    cases hf : findBestSummary lf.box.rHi lf.box.bLo lf.box.bHi u summaries with
    | none => rw [hf] at hu_ok; cases hu_ok
    | some s =>
      rw [hf] at hu_ok
      obtain ⟨hsmem, hcov⟩ := findBestSummary_sound hf
      obtain ⟨hw0, _, _, hbd⟩ := lorenzBoundValid_of_U1DSummary (hS s hsmem) hdom hcov
      have hle : evalQVal s.uBound ≤ ratReal u.rhs := by
        simpa [evalQVal_rpToQVal] using (qLe_sound hu_ok).2.2
      intro ι _ _
      exact lorenzCutValid_of_bound hw0
        (by intro ι' _ _ S r hr0 hrr0 hbLo hbHi; exact (hbd S r hr0 hrr0 hbLo hbHi).trans hle) (ι := ι)

/-- Pointwise shard Lorenz discharge from `checkShardLorenzPointwise = true`. -/
theorem checkShardLorenzPointwise_sound {summaries : List U1DSummary}
    (hS : ∀ s ∈ summaries, U1DSummaryValid s) {lfs : List CertLeafData}
    (hchk : checkShardLorenzPointwise summaries lfs = true) :
    ∀ lf ∈ lfs, ∀ u ∈ lf.lorenz,
      LorenzCutValid lf.box.rHi.toReal lf.box.bLo.toReal lf.box.bHi.toReal u :=
  fun lf hlf => checkLeafLorenzPointwise_sound hS (List.all_eq_true.mp hchk lf hlf)

private lemma foldLorenzDelta_sound {summaries : List U1DSummary}
    (hS : ∀ s ∈ summaries, U1DSummaryValid s)
    {rHi bLo bHi : QInt} (hdom : boxDomOk rHi bLo bHi = true) :
    ∀ (ls : List LorenzCutUse) (acc out : QInt),
      acc.valid = true →
      foldLorenzDelta summaries rHi bLo bHi ls acc = some out →
      out.valid = true ∧
      ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (S : YuQ9.Base97.SectionLaw ι) (r : ℝ),
        0 ≤ r → r ≤ rHi.toReal → bLo.toReal ≤ S.β → S.β ≤ bHi.toReal →
        E (fun z => (ls.map fun u => lorenzCutPolyReal rHi.toReal u (S.a r z) (S.b r z)).sum) ≤
          (ls.map fun u => ratReal u.w * ratReal u.rhs).sum + (out.toReal - acc.toReal)
  | [], acc, out, haccV, h => by
    unfold foldLorenzDelta at h; cases h
    refine ⟨haccV, fun _ _ _ _ _ _ => ?_⟩
    simp [E_const]
  | u :: rest, acc, out, haccV, h => by
    unfold foldLorenzDelta at h
    cases hf : findBestSummary rHi bLo bHi u summaries with
    | none => rw [hf] at h; cases h
    | some s =>
      rw [hf] at h; dsimp only at h
      obtain ⟨hsmem, hcov⟩ := findBestSummary_sound hf
      have hsV := hS s hsmem
      obtain ⟨hw0, hwV, hrhsV, hbd⟩ := lorenzBoundValid_of_U1DSummary hsV hdom hcov
      have huBV : (qValToQInt s.uBound).valid = true := qInt_valid_of_qVal hsV.2.2.2.2.1
      have hrhsQ : (rpToQ u.rhs).valid = true := qInt_valid_of_rp hrhsV
      have hwQ : (rpToQ u.w).valid = true := qInt_valid_of_rp hwV
      set diff := qSubN (qValToQInt s.uBound) (rpToQ u.rhs)
      set term := qMulN (rpToQ u.w) diff
      set acc1 := qAddN acc term
      have hdiffV : diff.valid = true := qSubN_valid huBV hrhsQ
      have htermV : term.valid = true := qMulN_valid hwQ hdiffV
      have hacc1V : acc1.valid = true := qAddN_valid haccV htermV
      have hacc1R : acc1.toReal = acc.toReal + ratReal u.w * (evalQVal s.uBound - ratReal u.rhs) := by
        dsimp only [acc1, term, diff]
        rw [qAddN_toReal haccV htermV, qMulN_toReal hwQ hdiffV, qSubN_toReal huBV hrhsQ,
            toReal_rpToQ, toReal_qValToQInt, toReal_rpToQ]
      obtain ⟨houtV, hrest⟩ := foldLorenzDelta_sound hS hdom rest acc1 out hacc1V h
      refine ⟨houtV, fun S r hr0 hrr0 hbLo hbHi => ?_⟩
      have hEu : E (fun z => lorenzCutPolyReal rHi.toReal u (S.a r z) (S.b r z)) ≤
          ratReal u.w * evalQVal s.uBound := by
        have h1 : LorenzCutValid rHi.toReal bLo.toReal bHi.toReal { u with rhs := qValToRP s.uBound } :=
          lorenzCutValid_of_bound (u := { u with rhs := qValToRP s.uBound }) hw0
            (by intro ι' _ _ S' r' hr0' hrr0' hbLo' hbHi'; dsimp only; rw [ratReal_qValToRP]; exact hbd S' r' hr0' hrr0' hbLo' hbHi')
        simpa [lorenzCutPolyReal, ratReal_qValToRP] using h1 S r hr0 hrr0 hbLo hbHi
      have hEr := hrest S r hr0 hrr0 hbLo hbHi
      have hrew : (fun z => ((u :: rest).map fun u => lorenzCutPolyReal rHi.toReal u (S.a r z) (S.b r z)).sum) =
          fun z => lorenzCutPolyReal rHi.toReal u (S.a r z) (S.b r z) +
            (rest.map fun u => lorenzCutPolyReal rHi.toReal u (S.a r z) (S.b r z)).sum :=
        funext fun _ => by simp only [List.map_cons, List.sum_cons]
      rw [hrew, E_add]; simp only [List.map_cons, List.sum_cons]
      linarith

/-- Leaf-sum Lorenz discharge from `checkLeafLorenzSum = true` (zero smooth panel rebuilds!). -/
theorem checkLeafLorenzSum_sound {summaries : List U1DSummary}
    (hS : ∀ s ∈ summaries, U1DSummaryValid s) {lf : CertLeafData}
    (hchk : checkLeafLorenzSum summaries lf = true) :
    LorenzListValid lf.box.rHi.toReal lf.box.bLo.toReal lf.box.bHi.toReal lf.lorenz := by
  unfold checkLeafLorenzSum at hchk
  cases hlor : lf.lorenz with
  | nil => intro ι _ _ S r _ _ _ _; simp [E_const]
  | cons u0 rest =>
    rw [hlor] at hchk
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at hchk
    cases hdom : boxDomOk lf.box.rHi lf.box.bLo lf.box.bHi
    · rw [hdom] at hchk; simp at hchk
    · rw [hdom] at hchk; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
      cases hfd : foldLorenzDelta summaries lf.box.rHi lf.box.bLo lf.box.bHi (u0 :: rest) QInt.zero with
      | none => rw [hfd] at hchk; cases hchk
      | some delta =>
        rw [hfd] at hchk
        have hle0 : delta.toReal ≤ 0 := by
          have := (YuQ9.Cert.qLe_sound hchk).2.2
          simpa [QInt.toReal, QInt.zero] using this
        obtain ⟨_, hres⟩ := foldLorenzDelta_sound hS hdom (u0 :: rest) QInt.zero delta QInt.zero_valid hfd
        intro ι _ _ S r hr0 hrr0 hbLo hbHi
        have h1 := hres S r hr0 hrr0 hbLo hbHi
        have h0 : QInt.zero.toReal = 0 := by simp [QInt.toReal, QInt.zero]
        linarith

/-- Discharges leaf-sum Lorenz validity across ALL smooth shards of a slab (`Slab32`, `Slab33`)! -/
theorem checkSmoothShardsLorenzSum_sound {summaries : List U1DSummary}
    (hS : ∀ s ∈ summaries, U1DSummaryValid s) {shs : List (List SmoothLeafData)}
    (hchk : checkSmoothShardsLorenzSum summaries shs = true) :
    ∀ sh ∈ shs, ∀ lf ∈ sh,
      LorenzListValid lf.base.box.rHi.toReal lf.base.box.bLo.toReal lf.base.box.bHi.toReal lf.base.lorenz := by
  intro sh hsh lf hlf
  have h1 := List.all_eq_true.mp hchk sh hsh
  have h2 := List.all_eq_true.mp h1 lf hlf
  intro ι _ _
  exact checkLeafLorenzSum_sound hS h2 (ι := ι)

private lemma patchLorenzList_sound {summaries : List U1DSummary}
    (hS : ∀ s ∈ summaries, U1DSummaryValid s)
    {rHi bLo bHi : QInt} (hdom : boxDomOk rHi bLo bHi = true) :
    ∀ (ls lor' : List LorenzCutUse),
      patchLorenzList summaries rHi bLo bHi ls = some lor' →
      ∀ u ∈ lor', LorenzCutValid rHi.toReal bLo.toReal bHi.toReal u
  | [], lor', h => by
    unfold patchLorenzList at h; cases h; intro _ hu; cases hu
  | u :: rest, lor', h => by
    unfold patchLorenzList at h
    cases hf : findBestSummary rHi bLo bHi u summaries with
    | none => rw [hf] at h; cases h
    | some s =>
      rw [hf] at h
      cases hp : patchLorenzList summaries rHi bLo bHi rest with
      | none => rw [hp] at h; cases h
      | some rest' =>
        rw [hp] at h; cases h
        obtain ⟨hsmem, hcov⟩ := findBestSummary_sound hf
        obtain ⟨hw0, _, _, hbd⟩ := lorenzBoundValid_of_U1DSummary (hS s hsmem) hdom hcov
        intro v hv
        rcases List.mem_cons.mp hv with rfl | hv'
        · intro ι _ _
          exact lorenzCutValid_of_bound (u := { u with rhs := qValToRP s.uBound }) hw0
            (by intro ι' _ _ S' r' hr0' hrr0' hbLo' hbHi'; dsimp only; rw [ratReal_qValToRP]; exact hbd S' r' hr0' hrr0' hbLo' hbHi') (ι := ι)
        · exact patchLorenzList_sound hS hdom rest rest' hp v hv'

/-- Soundness of `checkLeafLorenzOrPatch`: either pointwise valid (uses already-compiled
`hleaf_orig`) or frozen-dual slack patched (`checkCertLeaf` on `{ lf with lorenz := lor' }`)! -/
theorem checkLeafLorenzOrPatch_sound {summaries : List U1DSummary}
    {fTable : List FourierCutEntry} {allow1 allow2 : Bool}
    (hS : ∀ s ∈ summaries, U1DSummaryValid s)
    (hfTable : ∀ e ∈ fTable, FourierCutValid e)
    {lf : CertLeafData} {sM1 s0 sP1 : Poly3DSpec} {cM1 c0 cP1 : Poly3DCert}
    (hleaf_orig : checkCertLeaf fTable allow1 allow2 lf sM1 s0 sP1 = true)
    (hpatch : checkLeafLorenzOrPatch summaries fTable allow1 allow2 lf sM1 s0 sP1 = true)
    (hpM1 : checkPoly3D sM1 cM1 = true) (hp0 : checkPoly3D s0 c0 = true)
    (hpP1 : checkPoly3D sP1 cP1 = true) :
    LeafCertified allow1 allow2 lf := by
  unfold checkLeafLorenzOrPatch at hpatch
  cases hpw : checkLeafLorenzPointwise summaries lf
  · rw [hpw] at hpatch; simp only [Bool.false_eq_true, ↓reduceIte] at hpatch
    cases hdom : boxDomOk lf.box.rHi lf.box.bLo lf.box.bHi
    · rw [hdom] at hpatch; simp at hpatch
    · rw [hdom] at hpatch; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpatch
      cases hpl : patchLorenzList summaries lf.box.rHi lf.box.bLo lf.box.bHi lf.lorenz with
      | none => rw [hpl] at hpatch; cases hpatch
      | some lor' =>
        rw [hpl] at hpatch
        have hlor' := patchLorenzList_sound hS hdom lf.lorenz lor' hpl
        intro N g i₀ r
        exact checkCertLeaf_sound (lf := { lf with lorenz := lor' }) hfTable hlor' hpatch hpM1 hp0 hpP1
  · exact checkCertLeaf_sound hfTable (checkLeafLorenzPointwise_sound hS hpw) hleaf_orig hpM1 hp0 hpP1

/-- Master lockstep shard soundness combining already-compiled `checkShardAgainstPoly3D = true`,
already-compiled `Poly3D` shard `entries_ok`, and `checkShardLorenzOrPatch = true`! -/
theorem checkShardLorenzOrPatch_sound {summaries : List U1DSummary}
    {fTable : List FourierCutEntry} {allow1 allow2 : Bool}
    (hS : ∀ s ∈ summaries, U1DSummaryValid s)
    (hfTable : ∀ e ∈ fTable, FourierCutValid e) :
    ∀ {lfs : List CertLeafData} {entries : List (ℕ × ℤ × Poly3DSpec × Poly3DCert)},
      checkShardAgainstPoly3D fTable allow1 allow2 lfs entries = true →
      checkShardLorenzOrPatch summaries fTable allow1 allow2 lfs entries = true →
      entries.all (fun e => checkPoly3D e.2.2.1 e.2.2.2) = true →
      ∀ lf ∈ lfs, LeafCertified allow1 allow2 lf
  | [], _, _, _, _, _, h => nomatch h
  | lf :: lfs, (id1, c1, s1, cert1) :: (id2, c2, s2, cert2) :: (id3, c3, s3, cert3) :: es,
      hbr, hpat, hpoly, x, hx => by
    unfold checkShardAgainstPoly3D at hbr
    obtain ⟨_, h1⟩ := (YuQ9.Cert.band_eq_true _ _).mp hbr
    obtain ⟨_, h2⟩ := (YuQ9.Cert.band_eq_true _ _).mp h1
    obtain ⟨_, h3⟩ := (YuQ9.Cert.band_eq_true _ _).mp h2
    obtain ⟨_, h4⟩ := (YuQ9.Cert.band_eq_true _ _).mp h3
    obtain ⟨_, h5⟩ := (YuQ9.Cert.band_eq_true _ _).mp h4
    obtain ⟨_, h6⟩ := (YuQ9.Cert.band_eq_true _ _).mp h5
    obtain ⟨hleaf_orig, hbr_rest⟩ := (YuQ9.Cert.band_eq_true _ _).mp h6
    unfold checkShardLorenzOrPatch at hpat
    obtain ⟨_, p1⟩ := (YuQ9.Cert.band_eq_true _ _).mp hpat
    obtain ⟨_, p2⟩ := (YuQ9.Cert.band_eq_true _ _).mp p1
    obtain ⟨_, p3⟩ := (YuQ9.Cert.band_eq_true _ _).mp p2
    obtain ⟨_, p4⟩ := (YuQ9.Cert.band_eq_true _ _).mp p3
    obtain ⟨_, p5⟩ := (YuQ9.Cert.band_eq_true _ _).mp p4
    obtain ⟨_, p6⟩ := (YuQ9.Cert.band_eq_true _ _).mp p5
    obtain ⟨hleaf_pat, hpat_rest⟩ := (YuQ9.Cert.band_eq_true _ _).mp p6
    simp only [List.all_cons, Bool.and_eq_true] at hpoly
    obtain ⟨hp1, hp2, hp3, hprest⟩ := hpoly
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact checkLeafLorenzOrPatch_sound hS hfTable hleaf_orig hleaf_pat hp1 hp2 hp3
    · exact checkShardLorenzOrPatch_sound hS hfTable hbr_rest hpat_rest hprest x hx'
  | _ :: _, [], hbr, _, _, _, _ => by simp [checkShardAgainstPoly3D] at hbr
  | _ :: _, [_], hbr, _, _, _, _ => by simp [checkShardAgainstPoly3D] at hbr
  | _ :: _, [_, _], hbr, _, _, _, _ => by simp [checkShardAgainstPoly3D] at hbr

/-- Step combinator for a pointwise-Lorenz standard shard (no patch check needed!). -/
theorem shard_step_pointwise {summaries : List U1DSummary} {fTable : List FourierCutEntry}
    (hS : ∀ s ∈ summaries, U1DSummaryValid s)
    (hfTable : ∀ e ∈ fTable, FourierCutValid e)
    {sh : List CertLeafData} {rest : List (List CertLeafData)}
    {entries : List (ℕ × ℤ × Poly3DSpec × Poly3DCert)}
    (hpw : checkShardLorenzPointwise summaries sh = true)
    (hbr : checkShardAgainstPoly3D fTable true true sh entries = true)
    (hpo : entries.all (fun e => checkPoly3D e.2.2.1 e.2.2.2) = true)
    (htail : ∀ s ∈ rest, ∀ lf ∈ s, LeafCertified true true lf) :
    ∀ s ∈ sh :: rest, ∀ lf ∈ s, LeafCertified true true lf := by
  intro s hs
  rcases List.mem_cons.mp hs with rfl | hs'
  · exact checkShardAgainstPoly3D_sound_lorenz hfTable (checkShardLorenzPointwise_sound hS hpw) hbr hpo
  · exact htail s hs'

/-- Step combinator for a hybrid pointwise+patched standard shard. -/
theorem shard_step_lorenz_or_patch {summaries : List U1DSummary} {fTable : List FourierCutEntry}
    (hS : ∀ s ∈ summaries, U1DSummaryValid s)
    (hfTable : ∀ e ∈ fTable, FourierCutValid e)
    {sh : List CertLeafData} {rest : List (List CertLeafData)}
    {entries : List (ℕ × ℤ × Poly3DSpec × Poly3DCert)}
    (hpat : checkShardLorenzOrPatch summaries fTable true true sh entries = true)
    (hbr : checkShardAgainstPoly3D fTable true true sh entries = true)
    (hpo : entries.all (fun e => checkPoly3D e.2.2.1 e.2.2.2) = true)
    (htail : ∀ s ∈ rest, ∀ lf ∈ s, LeafCertified true true lf) :
    ∀ s ∈ sh :: rest, ∀ lf ∈ s, LeafCertified true true lf := by
  intro s hs
  rcases List.mem_cons.mp hs with rfl | hs'
  · exact checkShardLorenzOrPatch_sound hS hfTable hbr hpat hpo
  · exact htail s hs'

end YuQ9.Interior.LorenzAdapter
