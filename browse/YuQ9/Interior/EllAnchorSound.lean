/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/
import YuQ9.Interior.EllAnchorEval
import YuQ9.Interior.LorenzAdapterSound
import YuQ9.Ell.EllTwoPtFastGL3
import YuQ9.Ell.LorenzSolver
import YuQ9.Ell.Tensor

/-!
# `YuQ9.Interior.EllAnchorSound`: Complete Soundness of 48-Bit + GL3 Elliptic-Cone Lorenz Verification

Connects `YuQ9.Interior.EllAnchorEval` directly to `YuQ9.Ell.EllTwoPtFastGL3`,
`YuQ9.Ell.Hessian`, `YuQ9.Ell.Borell2DAux`, `YuQ9.Ell.LorenzSolver`, `YuQ9.Ell.Tensor`,
and `YuQ9.Interior.LorenzAdapterSound`:

1. **Exact one-sided partial derivatives** of `ellPhiHat sp - sp.eps` and `gaussLambda (-sp.r_sb)`
   on `(0, 1)²` (`partialRight{A,B}_*`, `partialLeft{A,B}_*`).
2. **48-bit evaluator soundness** (`evalEllPt1D48_sound`, `evalEllCorner48_sound`).
3. **1D `U_Phi` soundness** (`u1dSummaryValid_of_checkEllU1DCert`, `u1dSummariesValid_of_checkEllU1DShard`):
   parameterized strictly on `EllSpecValid sp`, `EllGlobalHessPos sp`, and `TwoPointValid sp.r (ellPhiTilde sp)`.
4. **2D `U_{b,1}` soundness** (`ub1SummaryValid_of_checkEllUb1Cert`, `ub1SummariesValid_of_checkEllUb1Shard`,
   `lorenzBoundValid_of_Ub1Summary` via `lorenz_f_channel_four_hinge`).
5. **O(log N) binary-search cut soundness** (`checkShardsLorenzFull_sound`, `checkSmoothShardsLorenzFull_sound`)
   discharging BOTH `StdLorenzHyp` and `SmoothLorenzHyp` with zero slack.

ZERO `sorry`, ZERO `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

namespace YuQ9.Interior.EllAnchor

open Set Filter QStab
open scoped Topology
open YuQ9.Ell
open YuQ9.Ell.SOSChannelEval (QVal qValid qNonneg qLe qEq)
open YuQ9.Cert (QInt)
open YuQ9.Cert.Base97Sound (ratReal)
open YuQ9.Cert.LeafPolyBridge (LorenzChan LorenzCutUse CertLeafData LorenzCutValid)
open YuQ9.Interior (lorenzChanHingeReal LorenzBoundValid lorenzCutValid_of_bound)
open YuQ9.Interior.SmoothBridge (SmoothLeafData)
open YuQ9.Interior.LorenzAdapter (U1DSummary U1DSummaryValid qIntToQVal rpToQVal boxDomOk
  lorenzBoundValid_of_U1DSummary)

/-! ## 1. Basic `QPair` / `QVal` and `B48` Helpers -/

private lemma qPair_den_pos_of_qLe_left {a b : QPair} (h : YuQ9.Ell.qLe a b = true) : 0 < a.2 := by
  unfold YuQ9.Ell.qLe at h; dsimp only at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1.1

private lemma qPair_den_pos_of_qLe_right {a b : QPair} (h : YuQ9.Ell.qLe a b = true) : 0 < b.2 := by
  unfold YuQ9.Ell.qLe at h; dsimp only at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1.2

private lemma qPair_den_pos_of_qLt_left {a b : QPair} (h : YuQ9.Ell.qLt a b = true) : 0 < a.2 := by
  unfold YuQ9.Ell.qLt at h; dsimp only at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1.1

private lemma qPair_den_pos_of_qLt_right {a b : QPair} (h : YuQ9.Ell.qLt a b = true) : 0 < b.2 := by
  unfold YuQ9.Ell.qLt at h; dsimp only at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1.2

private lemma qPairInOpen01_sound {q : QPair} (h : qPairInOpen01 q = true) :
    0 < q.2 ∧ 0 < qToReal q ∧ qToReal q < 1 := by
  unfold qPairInOpen01 at h; simp only [Bool.and_eq_true] at h
  refine ⟨qPair_den_pos_of_qLt_right h.1, ?_, ?_⟩
  · have := qLt_sound h.1; rwa [show qToReal (0, 1) = 0 by unfold qToReal; norm_num] at this
  · have := qLt_sound h.2; rwa [show qToReal (1, 1) = 1 by unfold qToReal; norm_num] at this

private lemma qPairInClosed01_sound {q : QPair} (h : qPairInClosed01 q = true) :
    0 < q.2 ∧ qToReal q ∈ Icc (0 : ℝ) 1 := by
  unfold qPairInClosed01 at h; simp only [Bool.and_eq_true] at h
  refine ⟨qPair_den_pos_of_qLe_right h.1, ?_, ?_⟩
  · have := qPairLe_sound h.1; rwa [show qToReal (0, 1) = 0 by unfold qToReal; norm_num] at this
  · have := qPairLe_sound h.2; rwa [show qToReal (1, 1) = 1 by unfold qToReal; norm_num] at this

private lemma evalQVal_qPairToQVal (q : QPair) : evalQVal (qPairToQVal q) = qToReal q := rfl

private lemma qValid_qPairToQVal {q : QPair} (h : 0 < q.2) : qValid (qPairToQVal q) = true := by
  unfold qValid qPairToQVal
  exact (YuQ9.Ell.blt_eq_true_iff 0 q.2).mpr h

private lemma qLe_one_of_le {q : QPair} (hd : 0 < q.2) (hr : 1 ≤ qToReal q) :
    YuQ9.Ell.qLe (1, 1) q = true := by
  unfold YuQ9.Ell.qLe; simp only [Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨by omega, hd⟩, ?_⟩
  have h1 : (1 : ℝ) * (q.2 : ℝ) ≤ (q.1 : ℝ) * 1 := by
    have hpos : (0 : ℝ) < (q.2 : ℝ) := by exact_mod_cast hd
    unfold qToReal at hr
    have := (le_div_iff₀ hpos).mp hr; linarith
  exact_mod_cast h1

private lemma qLt_one_of_lt {q : QPair} (hd : 0 < q.2) (hr : 1 < qToReal q) :
    YuQ9.Ell.qLt (1, 1) q = true := by
  unfold YuQ9.Ell.qLt; simp only [Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨by omega, hd⟩, ?_⟩
  have h1 : (1 : ℝ) * (q.2 : ℝ) < (q.1 : ℝ) * 1 := by
    have hpos : (0 : ℝ) < (q.2 : ℝ) := by exact_mod_cast hd
    unfold qToReal at hr
    have := (lt_div_iff₀ hpos).mp hr; linarith
  exact_mod_cast h1

private lemma B48_lbOf_le {a : B48} {x : ℝ} (ha : Bmem48 a x) (hok : a.ok = true) : a.lbOf ≤ x :=
  ((Bin48_iff_Icc a x).mp (ha hok)).1

private lemma B48_le_ubOf {a : B48} {x : ℝ} (ha : Bmem48 a x) (hok : a.ok = true) : x ≤ a.ubOf :=
  ((Bin48_iff_Icc a x).mp (ha hok)).2

/-! ## 2. Exact One-Sided Partial Derivatives of `ellPhiHat - eps` and `gaussLambda (-r_sb)` -/

/-- For a convex `1`-Lipschitz function on `[0, 1]` with `HasDerivAt f d x` at `x ∈ (0, 1)`,
both `rightDeriv01 f x` and `leftDeriv01 f x` equal `d`. -/
private lemma rightDeriv01_eq_of_hasDerivAt {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Icc (0 : ℝ) 1) f)
    (hlip : ∀ x y, x ∈ Icc (0 : ℝ) 1 → y ∈ Icc (0 : ℝ) 1 → x ≤ y → 0 ≤ f y - f x ∧ f y - f x ≤ y - x)
    {x d : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (hd : HasDerivAt f d x) :
    rightDeriv01 f x = d := by
  have h1 := tendsto_secSlope_rightDeriv01 hf hlip hx0.le hx1
  have h2 : Tendsto (fun y => secSlope f x y) (𝓝[>] x) (𝓝 d) := by
    have hslope := hd.tendsto_slope_zero_right
    have hrew : (fun y => secSlope f x y) = (fun y => (y - x)⁻¹ • (f (x + (y - x)) - f x)) := by
      ext y; unfold secSlope; simp only [add_sub_cancel, smul_eq_mul, div_eq_inv_mul]
    rw [hrew]
    have hshift : Tendsto (fun y => y - x) (𝓝[>] x) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      have hc : Tendsto (fun y : ℝ => y - x) (𝓝[>] x) (𝓝 (x - x)) :=
        ((continuous_id.sub continuous_const).tendsto x).mono_left nhdsWithin_le_nhds
      rw [sub_self] at hc
      exact ⟨hc, eventually_nhdsWithin_of_forall fun y hy => Set.mem_Ioi.mpr (sub_pos.mpr (Set.mem_Ioi.mp hy))⟩
    exact hslope.comp hshift
  exact tendsto_nhds_unique h1 h2

private lemma leftDeriv01_eq_of_hasDerivAt {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Icc (0 : ℝ) 1) f)
    (hlip : ∀ x y, x ∈ Icc (0 : ℝ) 1 → y ∈ Icc (0 : ℝ) 1 → x ≤ y → 0 ≤ f y - f x ∧ f y - f x ≤ y - x)
    {x d : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (hd : HasDerivAt f d x) :
    leftDeriv01 f x = d := by
  have h1 := tendsto_secSlope_leftDeriv01 hf hlip hx0 hx1.le
  have h2 : Tendsto (fun y => secSlope f y x) (𝓝[<] x) (𝓝 d) := by
    have hslope := hd.tendsto_slope_zero_left
    have hrew : (fun y => secSlope f y x) = (fun y => (y - x)⁻¹ • (f (x + (y - x)) - f x)) := by
      ext y; unfold secSlope
      simp only [add_sub_cancel, smul_eq_mul]
      rw [← neg_sub x y, ← neg_sub (f x) (f y), inv_neg, neg_mul_neg, div_eq_inv_mul]
    rw [hrew]
    have hshift : Tendsto (fun y => y - x) (𝓝[<] x) (𝓝[<] 0) := by
      rw [tendsto_nhdsWithin_iff]
      have hc : Tendsto (fun y : ℝ => y - x) (𝓝[<] x) (𝓝 (x - x)) :=
        ((continuous_id.sub continuous_const).tendsto x).mono_left nhdsWithin_le_nhds
      rw [sub_self] at hc
      exact ⟨hc, eventually_nhdsWithin_of_forall fun y hy => Set.mem_Iio.mpr (sub_neg.mpr (Set.mem_Iio.mp hy))⟩
    exact hslope.comp hshift
  exact tendsto_nhds_unique h1 h2

/-- Right-hand secant slope limit of `t ↦ max 0 (t + k - 1)` at `x ∈ (0, 1)`. -/
private lemma tendsto_secSlope_max_right (x k : ℝ) :
    Tendsto (fun y => secSlope (fun t => max (0 : ℝ) (t + k - 1)) x y) (𝓝[>] x)
      (𝓝 (if 1 ≤ x + k then (1 : ℝ) else 0)) := by
  by_cases h : 1 ≤ x + k
  · rw [if_pos h]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hlt : x < y := hy
    have hne : y - x ≠ 0 := (sub_pos.mpr hlt).ne'
    unfold secSlope; dsimp only
    rw [max_eq_right (by linarith), max_eq_right (by linarith)]
    field_simp [hne]; ring
  · push Not at h
    rw [if_neg (not_le.mpr h)]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (show x < 1 - k by linarith)] with y hy
    unfold secSlope; dsimp only
    rw [max_eq_left (by linarith [hy.2]), max_eq_left (by linarith)]
    simp

/-- Left-hand secant slope limit of `t ↦ max 0 (t + k - 1)` at `x ∈ (0, 1)`. -/
private lemma tendsto_secSlope_max_left (x k : ℝ) :
    Tendsto (fun y => secSlope (fun t => max (0 : ℝ) (t + k - 1)) y x) (𝓝[<] x)
      (𝓝 (if 1 < x + k then (1 : ℝ) else 0)) := by
  by_cases h : 1 < x + k
  · rw [if_pos h]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (show 1 - k < x by linarith)] with y hy
    have hne : x - y ≠ 0 := (sub_pos.mpr hy.2).ne'
    unfold secSlope; dsimp only
    rw [max_eq_right (by linarith), max_eq_right (by linarith [hy.1])]
    field_simp [hne]; ring
  · push Not at h
    rw [if_neg (not_lt.mpr h)]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hlt : y < x := hy
    unfold secSlope; dsimp only
    rw [max_eq_left (by linarith), max_eq_left (by linarith)]
    simp

private lemma partialRightA_ellPhiHat_sub_eps {sp : EllSpec} (hsp : EllSpecValid sp)
    (hh : EllGlobalHessPos sp) {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1) :
    partialRightA (fun u v => ellPhiHat sp u v - sp.eps) a b =
      sp.c_ell * ellFa sp a b + (if 1 ≤ a + b then 1 - sp.c_ell else 0) := by
  obtain ⟨hconv, _, hlip⟩ := ellPhiHat_sub_eps_lorenz_hyps hsp hh
  have h1 := tendsto_secSlope_rightDeriv01 (hconv.1 b ⟨hb0.le, hb1.le⟩)
    (fun x y hx hy hxy => hlip.1 x y b hx hy hxy ⟨hb0.le, hb1.le⟩) ha0.le ha1
  have hF : Tendsto (fun y => secSlope (fun t => ellF sp t b) a y) (𝓝[>] a) (𝓝 (ellFa sp a b)) := by
    have hconvF := separatelyConvexOn01_ellF hsp hh
    have hlipF := coordOneLipschitzOn01_ellF hsp hh
    rw [← rightDeriv01_eq_of_hasDerivAt (hconvF.1 b ⟨hb0.le, hb1.le⟩)
      (fun x y hx hy hxy => hlipF.1 x y b hx hy hxy ⟨hb0.le, hb1.le⟩) ha0 ha1
      (hasDerivAt_ellF_a hsp ha0 ha1 hb0 hb1)]
    exact tendsto_secSlope_rightDeriv01 (hconvF.1 b ⟨hb0.le, hb1.le⟩)
      (fun x y hx hy hxy => hlipF.1 x y b hx hy hxy ⟨hb0.le, hb1.le⟩) ha0.le ha1
  have hM := tendsto_secSlope_max_right a b
  have hcomb := (hF.const_mul sp.c_ell).add (hM.const_mul (1 - sp.c_ell))
  have hrew : (fun y => sp.c_ell * secSlope (fun t => ellF sp t b) a y +
      (1 - sp.c_ell) * secSlope (fun t => max 0 (t + b - 1)) a y) =
      fun y => secSlope (fun t => ellPhiHat sp t b - sp.eps) a y := by
    ext y; unfold secSlope ellPhiHat; ring
  rw [hrew] at hcomb
  have heq := tendsto_nhds_unique h1 hcomb
  unfold partialRightA; rw [heq]; split_ifs <;> ring

private lemma partialRightB_ellPhiHat_sub_eps {sp : EllSpec} (hsp : EllSpecValid sp)
    (hh : EllGlobalHessPos sp) {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1) :
    partialRightB (fun u v => ellPhiHat sp u v - sp.eps) a b =
      sp.c_ell * ellFb sp a b + (if 1 ≤ a + b then 1 - sp.c_ell else 0) := by
  obtain ⟨hconv, _, hlip⟩ := ellPhiHat_sub_eps_lorenz_hyps hsp hh
  have h1 := tendsto_secSlope_rightDeriv01 (hconv.2 a ⟨ha0.le, ha1.le⟩)
    (fun x y hx hy hxy => hlip.2 a x y ⟨ha0.le, ha1.le⟩ hx hy hxy) hb0.le hb1
  have hF : Tendsto (fun y => secSlope (fun t => ellF sp a t) b y) (𝓝[>] b) (𝓝 (ellFb sp a b)) := by
    have hconvF := separatelyConvexOn01_ellF hsp hh
    have hlipF := coordOneLipschitzOn01_ellF hsp hh
    rw [← rightDeriv01_eq_of_hasDerivAt (hconvF.2 a ⟨ha0.le, ha1.le⟩)
      (fun x y hx hy hxy => hlipF.2 a x y ⟨ha0.le, ha1.le⟩ hx hy hxy) hb0 hb1
      (hasDerivAt_ellF_b hsp ha0 ha1 hb0 hb1)]
    exact tendsto_secSlope_rightDeriv01 (hconvF.2 a ⟨ha0.le, ha1.le⟩)
      (fun x y hx hy hxy => hlipF.2 a x y ⟨ha0.le, ha1.le⟩ hx hy hxy) hb0.le hb1
  have hM := tendsto_secSlope_max_right b a
  have hcomb := (hF.const_mul sp.c_ell).add (hM.const_mul (1 - sp.c_ell))
  have hrew : (fun y => sp.c_ell * secSlope (fun t => ellF sp a t) b y +
      (1 - sp.c_ell) * secSlope (fun t => max 0 (t + a - 1)) b y) =
      fun y => secSlope (fun t => ellPhiHat sp a t - sp.eps) b y := by
    ext y; unfold secSlope ellPhiHat; dsimp only; rw [add_comm y a, add_comm b a]; ring
  rw [hrew] at hcomb
  have heq := tendsto_nhds_unique h1 hcomb
  unfold partialRightB; rw [heq, add_comm b a]; split_ifs <;> ring

private lemma partialLeftA_ellPhiHat_sub_eps {sp : EllSpec} (hsp : EllSpecValid sp)
    (hh : EllGlobalHessPos sp) {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1) :
    partialLeftA (fun u v => ellPhiHat sp u v - sp.eps) a b =
      sp.c_ell * ellFa sp a b + (if 1 < a + b then 1 - sp.c_ell else 0) := by
  obtain ⟨hconv, _, hlip⟩ := ellPhiHat_sub_eps_lorenz_hyps hsp hh
  have h1 := tendsto_secSlope_leftDeriv01 (hconv.1 b ⟨hb0.le, hb1.le⟩)
    (fun x y hx hy hxy => hlip.1 x y b hx hy hxy ⟨hb0.le, hb1.le⟩) ha0 ha1.le
  have hF : Tendsto (fun y => secSlope (fun t => ellF sp t b) y a) (𝓝[<] a) (𝓝 (ellFa sp a b)) := by
    have hconvF := separatelyConvexOn01_ellF hsp hh
    have hlipF := coordOneLipschitzOn01_ellF hsp hh
    rw [← leftDeriv01_eq_of_hasDerivAt (hconvF.1 b ⟨hb0.le, hb1.le⟩)
      (fun x y hx hy hxy => hlipF.1 x y b hx hy hxy ⟨hb0.le, hb1.le⟩) ha0 ha1
      (hasDerivAt_ellF_a hsp ha0 ha1 hb0 hb1)]
    exact tendsto_secSlope_leftDeriv01 (hconvF.1 b ⟨hb0.le, hb1.le⟩)
      (fun x y hx hy hxy => hlipF.1 x y b hx hy hxy ⟨hb0.le, hb1.le⟩) ha0 ha1.le
  have hM := tendsto_secSlope_max_left a b
  have hcomb := (hF.const_mul sp.c_ell).add (hM.const_mul (1 - sp.c_ell))
  have hrew : (fun y => sp.c_ell * secSlope (fun t => ellF sp t b) y a +
      (1 - sp.c_ell) * secSlope (fun t => max 0 (t + b - 1)) y a) =
      fun y => secSlope (fun t => ellPhiHat sp t b - sp.eps) y a := by
    ext y; unfold secSlope ellPhiHat; ring
  rw [hrew] at hcomb
  have heq := tendsto_nhds_unique h1 hcomb
  unfold partialLeftA; rw [heq]; split_ifs <;> ring

private lemma partialLeftB_ellPhiHat_sub_eps {sp : EllSpec} (hsp : EllSpecValid sp)
    (hh : EllGlobalHessPos sp) {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1) :
    partialLeftB (fun u v => ellPhiHat sp u v - sp.eps) a b =
      sp.c_ell * ellFb sp a b + (if 1 < a + b then 1 - sp.c_ell else 0) := by
  obtain ⟨hconv, _, hlip⟩ := ellPhiHat_sub_eps_lorenz_hyps hsp hh
  have h1 := tendsto_secSlope_leftDeriv01 (hconv.2 a ⟨ha0.le, ha1.le⟩)
    (fun x y hx hy hxy => hlip.2 a x y ⟨ha0.le, ha1.le⟩ hx hy hxy) hb0 hb1.le
  have hF : Tendsto (fun y => secSlope (fun t => ellF sp a t) y b) (𝓝[<] b) (𝓝 (ellFb sp a b)) := by
    have hconvF := separatelyConvexOn01_ellF hsp hh
    have hlipF := coordOneLipschitzOn01_ellF hsp hh
    rw [← leftDeriv01_eq_of_hasDerivAt (hconvF.2 a ⟨ha0.le, ha1.le⟩)
      (fun x y hx hy hxy => hlipF.2 a x y ⟨ha0.le, ha1.le⟩ hx hy hxy) hb0 hb1
      (hasDerivAt_ellF_b hsp ha0 ha1 hb0 hb1)]
    exact tendsto_secSlope_leftDeriv01 (hconvF.2 a ⟨ha0.le, ha1.le⟩)
      (fun x y hx hy hxy => hlipF.2 a x y ⟨ha0.le, ha1.le⟩ hx hy hxy) hb0 hb1.le
  have hM := tendsto_secSlope_max_left b a
  have hcomb := (hF.const_mul sp.c_ell).add (hM.const_mul (1 - sp.c_ell))
  have hrew : (fun y => sp.c_ell * secSlope (fun t => ellF sp a t) y b +
      (1 - sp.c_ell) * secSlope (fun t => max 0 (t + a - 1)) y b) =
      fun y => secSlope (fun t => ellPhiHat sp a t - sp.eps) y b := by
    ext y; unfold secSlope ellPhiHat; dsimp only; rw [add_comm y a, add_comm b a]; ring
  rw [hrew] at hcomb
  have heq := tendsto_nhds_unique h1 hcomb
  unfold partialLeftB; rw [heq, add_comm b a]; split_ifs <;> ring

private lemma gaussLambda_neg_lorenz_hyps {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    SeparatelyConvexOn01 (gaussLambda (-γ)) ∧
    SupermodularOn01 (gaussLambda (-γ)) ∧
    CoordOneLipschitzOn01 (gaussLambda (-γ)) := by
  have habs : |-γ| < 1 := by rwa [abs_neg, abs_of_pos hγ0]
  exact ⟨separatelyConvexOn01_gaussLambda_neg hγ0.le hγ1,
    supermodularOn01_gaussLambda habs, coordOneLipschitzOn01_gaussLambda habs⟩

private lemma partialRightA_gaussLambda_neg {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1) :
    partialRightA (gaussLambda (-γ)) a b =
      gaussCdf ((gaussInv b + γ * gaussInv a) / Real.sqrt (1 - γ ^ 2)) := by
  obtain ⟨hconv, _, hlip⟩ := gaussLambda_neg_lorenz_hyps hγ0 hγ1
  have hd := hasDerivAt_gaussLambda_a (-γ) ha0 ha1 hb0 hb1
  rw [neg_mul, sub_neg_eq_add, neg_sq] at hd
  exact rightDeriv01_eq_of_hasDerivAt (hconv.1 b ⟨hb0.le, hb1.le⟩)
    (fun x y hx hy hxy => hlip.1 x y b hx hy hxy ⟨hb0.le, hb1.le⟩) ha0 ha1 hd

private lemma partialRightB_gaussLambda_neg {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1) :
    partialRightB (gaussLambda (-γ)) a b =
      gaussCdf ((gaussInv a + γ * gaussInv b) / Real.sqrt (1 - γ ^ 2)) := by
  obtain ⟨hconv, _, hlip⟩ := gaussLambda_neg_lorenz_hyps hγ0 hγ1
  have habs : |-γ| < 1 := by rwa [abs_neg, abs_of_pos hγ0]
  have hd := hasDerivAt_gaussLambda_b habs ha0 ha1 hb0 hb1
  rw [neg_mul, sub_neg_eq_add, neg_sq] at hd
  exact rightDeriv01_eq_of_hasDerivAt (hconv.2 a ⟨ha0.le, ha1.le⟩)
    (fun x y hx hy hxy => hlip.2 a x y ⟨ha0.le, ha1.le⟩ hx hy hxy) hb0 hb1 hd

private lemma partialLeftA_gaussLambda_neg {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1) :
    partialLeftA (gaussLambda (-γ)) a b =
      gaussCdf ((gaussInv b + γ * gaussInv a) / Real.sqrt (1 - γ ^ 2)) := by
  obtain ⟨hconv, _, hlip⟩ := gaussLambda_neg_lorenz_hyps hγ0 hγ1
  have hd := hasDerivAt_gaussLambda_a (-γ) ha0 ha1 hb0 hb1
  rw [neg_mul, sub_neg_eq_add, neg_sq] at hd
  exact leftDeriv01_eq_of_hasDerivAt (hconv.1 b ⟨hb0.le, hb1.le⟩)
    (fun x y hx hy hxy => hlip.1 x y b hx hy hxy ⟨hb0.le, hb1.le⟩) ha0 ha1 hd

private lemma partialLeftB_gaussLambda_neg {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1) :
    partialLeftB (gaussLambda (-γ)) a b =
      gaussCdf ((gaussInv a + γ * gaussInv b) / Real.sqrt (1 - γ ^ 2)) := by
  obtain ⟨hconv, _, hlip⟩ := gaussLambda_neg_lorenz_hyps hγ0 hγ1
  have habs : |-γ| < 1 := by rwa [abs_neg, abs_of_pos hγ0]
  have hd := hasDerivAt_gaussLambda_b habs ha0 ha1 hb0 hb1
  rw [neg_mul, sub_neg_eq_add, neg_sq] at hd
  exact leftDeriv01_eq_of_hasDerivAt (hconv.2 a ⟨ha0.le, ha1.le⟩)
    (fun x y hx hy hxy => hlip.2 a x y ⟨ha0.le, ha1.le⟩ hx hy hxy) hb0 hb1 hd

/-! ## 3. `EllLorCtx48Valid` & 48-Bit Gradient / Point Evaluator Soundness -/

structure EllLorCtx48Valid (ctx : EllLorCtx48) (sp : EllSpec) : Prop where
  hsp    : EllSpecValid sp
  hhess  : EllGlobalHessPos sp
  hsb    : EllSpec48Mem ctx.sb sp
  hssb   : Bmem48 ctx.ssb (Real.sqrt (1 - sp.r_sb ^ 2))
  hwP    : Bmem48 ctx.wP ((1 + sp.r) / 4)
  hwM    : Bmem48 ctx.wM ((1 - sp.r) / 4)
  htblR0 : ∃ th0B nR0, ctx.tblR0 = mkPlackettGL3Table48 th0B nR0 ∧ Bmem48 th0B (Real.arcsin sp.r_ell0)
  htblSb : ∃ thSbB nSb, ctx.tblSb = mkPlackettGL3Table48 thSbB nSb ∧ Bmem48 thSbB (Real.arcsin sp.r_sb)
  hppf   : checkPpfTable48 ctx.ppfTbl = true

theorem mkEllLorCtx48_valid {spQ : EllSpecQ} {th0B thSbB : B48} {nR0 nSb : Nat}
    {ppfTbl : Array (QPair × B48)}
    (hsp : EllSpecValid (ellSpecQToReal spQ))
    (hhess : EllGlobalHessPos (ellSpecQToReal spQ))
    (hhdr : checkEllLorCtx48Header spQ th0B thSbB ppfTbl = true) :
    EllLorCtx48Valid (mkEllLorCtx48 spQ th0B thSbB nR0 nSb ppfTbl) (ellSpecQToReal spQ) := by
  unfold checkEllLorCtx48Header at hhdr; simp only [Bool.and_eq_true] at hhdr
  have hsb := mkEllSpec48_sound spQ
  have hth0 := (checkArcsinBracket48_sound hsb.r0 hhdr.1.1).1
  have hthSb := (checkArcsinBracket48_sound hsb.rsb hhdr.1.2).1
  exact
    { hsp := hsp
      hhess := hhess
      hsb := hsb
      hssb := Bmem48_sqrt (Bmem48_sub Bmem48_one (Bmem48_sq hsb.rsb))
      hwP := by
        have h := Bmem48_scalePow2 (Bmem48_add Bmem48_one hsb.r) (-2)
        rwa [show (1 + (ellSpecQToReal spQ).r) * (2 : ℝ) ^ (-2 : ℤ) = (1 + (ellSpecQToReal spQ).r) / 4 by
          norm_num; ring] at h
      hwM := by
        have h := Bmem48_scalePow2 (Bmem48_sub Bmem48_one hsb.r) (-2)
        rwa [show (1 - (ellSpecQToReal spQ).r) * (2 : ℝ) ^ (-2 : ℤ) = (1 - (ellSpecQToReal spQ).r) / 4 by
          norm_num; ring] at h
      htblR0 := ⟨th0B, nR0, rfl, hth0⟩
      htblSb := ⟨thSbB, nSb, rfl, hthSb⟩
      hppf := hhdr.2 }

private lemma Bmem48_evalEllGrad_pair {sb : EllSpec48} {sp : EllSpec} (hsp : EllSpecValid sp)
    (hsb : EllSpec48Mem sb sp) {a b : ℝ} {xB yB : B48}
    (hx : Bmem48 xB (gaussInv a)) (hy : Bmem48 yB (gaussInv b)) :
    Bmem48 (evalEllGradInt48 sb xB yB).1 (ellFa sp a b) ∧
    Bmem48 (evalEllGradInt48 sb xB yB).2 (ellFb sp a b) ∧
    Bmem48 (evalEllFbInt48 sb xB yB) (ellFb sp a b) := by
  set x := gaussInv a; set y := gaussInv b
  set ρ := ellRho sp x y; set sr := Real.sqrt (1 - ρ ^ 2)
  have hρ_lt : |ρ| < 1 := hsp.abs_ellRho_lt_one x y
  have hsr_pos : 0 < sr := Real.sqrt_pos.mpr (one_sub_sq_pos hρ_lt)
  have hpx_pos : 0 < gaussPdf x := gaussPdf_pos x
  have hpy_pos : 0 < gaussPdf y := gaussPdf_pos y
  have huB := Bmem48_add hx hy
  have hvB := Bmem48_sub hx hy
  have hRB : Bmem48 (B48.sqrt (B48.add (B48.add (B48.mul sb.au (B48.sq (B48.add xB yB)))
      (B48.mul sb.av (B48.sq (B48.sub xB yB)))) sb.d2)) (ellR sp x y) := by
    unfold ellR
    exact Bmem48_sqrt (Bmem48_add (B48.mul sb.au (B48.sq (B48.add xB yB)) |> fun _ =>
      Bmem48_add (Bmem48_mul hsb.au (Bmem48_sq huB)) (Bmem48_mul hsb.av (Bmem48_sq hvB))) hsb.d2)
  have hdexB : Bmem48 _ (ellDex sp x y) := Bmem48_mul hsb.delta (Bmem48_exp (Bmem48_neg (Bmem48_sub hRB hsb.d)))
  have hrhoB : Bmem48 _ ρ := Bmem48_add hsb.r0 hdexB
  have hsrB : Bmem48 _ sr := Bmem48_sqrt (Bmem48_sub Bmem48_one (Bmem48_sq hrhoB))
  have hinvRB := Bmem48_inv hRB
  have hsxB := Bmem48_mul (Bmem48_add (Bmem48_mul hsb.au huB) (Bmem48_mul hsb.av hvB)) hinvRB
  rw [← div_eq_mul_inv] at hsxB
  change Bmem48 _ (ellSx sp x y) at hsxB
  have hsyB := Bmem48_mul (Bmem48_sub (Bmem48_mul hsb.au huB) (Bmem48_mul hsb.av hvB)) hinvRB
  rw [← div_eq_mul_inv] at hsyB
  change Bmem48 _ (ellSy sp x y) at hsyB
  have hzaB := Bmem48_div (Bmem48_add hy (Bmem48_mul hrhoB hx)) hsrB
  have hzbB := Bmem48_div (Bmem48_add hx (Bmem48_mul hrhoB hy)) hsrB
  have hfa_eq : ellFa sp a b = gaussCdf ((y + ρ * x) / sr) +
      (ellDex sp x y * ellSx sp x y / sr) * gaussPdf ((y + ρ * x) / sr) := by
    unfold ellFa
    have hcond := gaussPdf2_eq_cond_x (hsp.abs_neg_ellRho_lt_one x y) x y
    rw [neg_sq, show y - -ellRho sp x y * x = y + ρ * x by ring] at hcond
    change gaussCdf ((y + ρ * x) / sr) +
      (ellDex sp x y * ellSx sp x y / gaussPdf x) * gaussPdf2 (-ρ) x y = _
    rw [hcond]; dsimp only [ρ, sr]; field_simp [hpx_pos.ne', hsr_pos.ne']
  have hfb_eq : ellFb sp a b = gaussCdf ((x + ρ * y) / sr) +
      (ellDex sp x y * ellSy sp x y / sr) * gaussPdf ((x + ρ * y) / sr) := by
    unfold ellFb
    have hcond := gaussPdf2_eq_cond_y (hsp.abs_neg_ellRho_lt_one x y) x y
    rw [neg_sq, show x - -ellRho sp x y * y = x + ρ * y by ring] at hcond
    change gaussCdf ((x + ρ * y) / sr) +
      (ellDex sp x y * ellSy sp x y / gaussPdf y) * gaussPdf2 (-ρ) x y = _
    rw [hcond]; dsimp only [ρ, sr]; field_simp [hpy_pos.ne', hsr_pos.ne']
  have hfb_mem := Bmem48_add (Bmem48_Phi hzbB) (Bmem48_mul (Bmem48_div (Bmem48_mul hdexB hsyB) hsrB) (Bmem48_gaussPdf hzbB))
  rw [← hfb_eq] at hfb_mem
  have hfa_mem := Bmem48_add (Bmem48_Phi hzaB) (Bmem48_mul (Bmem48_div (Bmem48_mul hdexB hsxB) hsrB) (Bmem48_gaussPdf hzaB))
  rw [← hfa_eq] at hfa_mem
  exact ⟨hfa_mem, hfb_mem, hfb_mem⟩

/-- Piece selector: `false` ⇒ `ellPhiHat sp - sp.eps`, `true` ⇒ `gaussLambda (-sp.r_sb)`. -/
private noncomputable def ellPiece (sp : EllSpec) (useSb : Bool) : ℝ → ℝ → ℝ :=
  if useSb then gaussLambda (-sp.r_sb) else fun a b => ellPhiHat sp a b - sp.eps

private lemma ellPiece_le_ellPhiTilde (sp : EllSpec) (useSb : Bool) (a b : ℝ) :
    ellPiece sp useSb a b ≤ ellPhiTilde sp a b := by
  unfold ellPiece ellPhiTilde
  cases useSb
  · exact le_max_left _ _
  · exact le_max_right _ _

private lemma ellPiece_lorenz_hyps {sp : EllSpec} (hsp : EllSpecValid sp)
    (hh : EllGlobalHessPos sp) (useSb : Bool) :
    SeparatelyConvexOn01 (ellPiece sp useSb) ∧
    SupermodularOn01 (ellPiece sp useSb) ∧
    CoordOneLipschitzOn01 (ellPiece sp useSb) := by
  unfold ellPiece
  cases useSb
  · simpa using ellPhiHat_sub_eps_lorenz_hyps hsp hh
  · have hrsb0 : 0 < sp.r_sb := lt_trans (lt_trans hsp.r0_pos hsp.r0_lt_r1) hsp.r1_lt_rsb
    simpa using gaussLambda_neg_lorenz_hyps hrsb0 hsp.rsb_lt_one

private lemma evalEllPt1D48_sound {ctx : EllLorCtx48} {sp : EllSpec}
    (hctx : EllLorCtx48Valid ctx sp) {a : QPair} {ia : Nat} {w : EllPt1DWit} {pt : EllPt1DVal}
    (ha_den : 0 < a.2) (hal_den : 0 < w.alpha.2)
    (hev : evalEllPt1D48 ctx a ia w = some pt) :
    ∃ pLo sR sL : ℝ,
      pLo ≤ ellPiece sp w.useSb (qToReal a) (qToReal w.alpha) ∧
      sR ≤ partialRightB (ellPiece sp w.useSb) (qToReal a) (qToReal w.alpha) ∧
      partialLeftB (ellPiece sp w.useSb) (qToReal a) (qToReal w.alpha) ≤ sL ∧
      Bmem48 pt.pLo pLo ∧ Bmem48 pt.sR sR ∧ Bmem48 pt.sL sL := by
  unfold evalEllPt1D48 at hev
  cases hlu : lookupPpf48 ctx.ppfTbl ia a with
  | none => simp [hlu] at hev
  | some xB =>
    cases hlv : lookupPpf48 ctx.ppfTbl w.iAl w.alpha with
    | none => simp [hlu, hlv] at hev
    | some yB =>
      rw [hlu, hlv] at hev; dsimp only at hev
      obtain ⟨ha0, ha1, hx⟩ := lookupPpf48_sound hctx.hppf hlu
      obtain ⟨hb0, hb1, hy⟩ := lookupPpf48_sound hctx.hppf hlv
      have hrsb0 : 0 < sp.r_sb := lt_trans (lt_trans hctx.hsp.r0_pos hctx.hsp.r0_lt_r1) hctx.hsp.r1_lt_rsb
      cases hsb : w.useSb
      · rw [hsb] at hev; simp only [Bool.false_eq_true, ↓reduceIte] at hev
        cases hok : ((B48.sub (B48.add (B48.mul ctx.sb.c (evalEllFInt48 ctx.sb ctx.tblR0 (qToB48 a) (qToB48 w.alpha) xB yB w.th1B w.nEx))
              (B48.mul ctx.sb.c0 (qToB48 (qM0 a w.alpha)))) ctx.sb.eps).ok &&
            (if YuQ9.Ell.qLe (1, 1) (qAdd a w.alpha) then B48.add (B48.mul ctx.sb.c (evalEllFbInt48 ctx.sb xB yB)) ctx.sb.c0
             else B48.mul ctx.sb.c (evalEllFbInt48 ctx.sb xB yB)).ok &&
            (if YuQ9.Ell.qLt (1, 1) (qAdd a w.alpha) then B48.add (B48.mul ctx.sb.c (evalEllFbInt48 ctx.sb xB yB)) ctx.sb.c0
             else B48.mul ctx.sb.c (evalEllFbInt48 ctx.sb xB yB)).ok) with
        | false => simp [hok] at hev
        | true =>
          rw [hok] at hev; simp only [↓reduceIte, Option.some.injEq] at hev; subst hev
          simp only [Bool.and_eq_true] at hok
          obtain ⟨th0B, nR0, htbl, hth0⟩ := hctx.htblR0
          have hfB : Bmem48 (evalEllFInt48 ctx.sb ctx.tblR0 (qToB48 a) (qToB48 w.alpha) xB yB w.th1B w.nEx)
              (ellF sp (qToReal a) (qToReal w.alpha)) := by
            rw [htbl]
            exact Bmem48_evalEllFInt48 hctx.hsp hctx.hsb nR0 w.nEx hth0
              (Bmem48_qToB48 a) (Bmem48_qToB48 w.alpha) ha0 ha1 hb0 hb1 hx hy
          have hm0B : Bmem48 (qToB48 (qM0 a w.alpha)) (max 0 (qToReal a + qToReal w.alpha - 1)) := by
            rw [← qM0_toReal ha_den hal_den]; exact Bmem48_qToB48 _
          have hpB : Bmem48 _ (ellPhiHat sp (qToReal a) (qToReal w.alpha) - sp.eps) :=
            Bmem48_sub (Bmem48_add (Bmem48_mul hctx.hsb.c hfB) (Bmem48_mul hctx.hsb.c0 hm0B)) hctx.hsb.eps
          have hfbB := (Bmem48_evalEllGrad_pair hctx.hsp hctx.hsb hx hy).2.2
          have hcfbB := Bmem48_mul hctx.hsb.c hfbB
          have hs_den : 0 < (qAdd a w.alpha).2 := qAdd_den_pos ha_den hal_den
          have hs_r : qToReal (qAdd a w.alpha) = qToReal a + qToReal w.alpha := qAdd_toReal ha_den hal_den
          have hgRB : Bmem48 (if YuQ9.Ell.qLe (1, 1) (qAdd a w.alpha) then B48.add (B48.mul ctx.sb.c (evalEllFbInt48 ctx.sb xB yB)) ctx.sb.c0
                else B48.mul ctx.sb.c (evalEllFbInt48 ctx.sb xB yB))
              (partialRightB (ellPiece sp false) (qToReal a) (qToReal w.alpha)) := by
            unfold ellPiece; simp only [Bool.false_eq_true, ↓reduceIte]
            rw [partialRightB_ellPhiHat_sub_eps hctx.hsp hctx.hhess ha0 ha1 hb0 hb1]
            split_ifs with hq hr hr
            · exact Bmem48_add hcfbB hctx.hsb.c0
            · exfalso; have := qPairLe_sound hq; rw [hs_r, show qToReal (1, 1) = 1 by unfold qToReal; norm_num] at this; exact hr this
            · exfalso; exact hq (qLe_one_of_le hs_den (by rw [hs_r]; exact hr))
            · simpa using hcfbB
          have hgLB : Bmem48 (if YuQ9.Ell.qLt (1, 1) (qAdd a w.alpha) then B48.add (B48.mul ctx.sb.c (evalEllFbInt48 ctx.sb xB yB)) ctx.sb.c0
                else B48.mul ctx.sb.c (evalEllFbInt48 ctx.sb xB yB))
              (partialLeftB (ellPiece sp false) (qToReal a) (qToReal w.alpha)) := by
            unfold ellPiece; simp only [Bool.false_eq_true, ↓reduceIte]
            rw [partialLeftB_ellPhiHat_sub_eps hctx.hsp hctx.hhess ha0 ha1 hb0 hb1]
            split_ifs with hq hr hr
            · exact Bmem48_add hcfbB hctx.hsb.c0
            · exfalso; have := qLt_sound hq; rw [hs_r, show qToReal (1, 1) = 1 by unfold qToReal; norm_num] at this; exact hr this
            · exfalso; exact hq (qLt_one_of_lt hs_den (by rw [hs_r]; exact hr))
            · simpa using hcfbB
          exact ⟨_, _, _,
            B48_lbOf_le hpB hok.1.1,
            B48_lbOf_le hgRB hok.1.2,
            B48_le_ubOf hgLB hok.2,
            Bmem48_lowerBall _, Bmem48_lowerBall _, Bmem48_upperBall _⟩
      · rw [hsb] at hev; simp only [↓reduceIte] at hev
        split_ifs at hev with hok
        injection hev with hpt; subst hpt
        simp only [Bool.and_eq_true] at hok
        obtain ⟨thSbB, nSb, htbl, hthSb⟩ := hctx.htblSb
        have hpB : Bmem48 (evalGaussLambdaNegInt48 ctx.tblSb (qToB48 a) (qToB48 w.alpha) xB yB)
            (gaussLambda (-sp.r_sb) (qToReal a) (qToReal w.alpha)) := by
          rw [htbl]
          exact Bmem48_evalGaussLambdaNegInt48 nSb hrsb0.le hctx.hsp.rsb_lt_one hthSb
            (Bmem48_qToB48 a) (Bmem48_qToB48 w.alpha) ha0 ha1 hb0 hb1 hx hy
        have hgB : Bmem48 (B48.Phi (B48.div (B48.add xB (B48.mul ctx.sb.rsb yB)) ctx.ssb))
            (gaussCdf ((gaussInv (qToReal a) + sp.r_sb * gaussInv (qToReal w.alpha)) / Real.sqrt (1 - sp.r_sb ^ 2))) :=
          Bmem48_Phi (Bmem48_div (Bmem48_add hx (Bmem48_mul hctx.hsb.rsb hy)) hctx.hssb)
        have hgr := partialRightB_gaussLambda_neg hrsb0 hctx.hsp.rsb_lt_one ha0 ha1 hb0 hb1
        have hgl := partialLeftB_gaussLambda_neg hrsb0 hctx.hsp.rsb_lt_one ha0 ha1 hb0 hb1
        exact ⟨_, _, _,
          by simpa [ellPiece] using B48_lbOf_le hpB hok.1,
          by simpa [ellPiece, hgr] using B48_lbOf_le hgB hok.2,
          by simpa [ellPiece, hgl] using B48_le_ubOf hgB hok.2,
          Bmem48_lowerBall _, Bmem48_lowerBall _, Bmem48_upperBall _⟩

private lemma evalEllCorner48_sound {ctx : EllLorCtx48} {sp : EllSpec}
    (hctx : EllLorCtx48Valid ctx sp) {a al : QPair} {ia iAl : Nat} {w : Ub1CornerWit} {cv : EllCorner48Val}
    (ha_den : 0 < a.2) (hal_den : 0 < al.2)
    (hev : evalEllCorner48 ctx a al ia iAl w = some cv) :
    ∃ pLo gaR gbR gaL gbL : ℝ,
      pLo ≤ ellPiece sp w.useSb (qToReal a) (qToReal al) ∧
      gaR ≤ partialRightA (ellPiece sp w.useSb) (qToReal a) (qToReal al) ∧
      gbR ≤ partialRightB (ellPiece sp w.useSb) (qToReal a) (qToReal al) ∧
      partialLeftA (ellPiece sp w.useSb) (qToReal a) (qToReal al) ≤ gaL ∧
      partialLeftB (ellPiece sp w.useSb) (qToReal a) (qToReal al) ≤ gbL ∧
      Bmem48 cv.pLo pLo ∧ Bmem48 cv.gaR gaR ∧ Bmem48 cv.gbR gbR ∧ Bmem48 cv.gaL gaL ∧ Bmem48 cv.gbL gbL := by
  unfold evalEllCorner48 at hev
  cases hlu : lookupPpf48 ctx.ppfTbl ia a with
  | none => simp [hlu] at hev
  | some xB =>
    cases hlv : lookupPpf48 ctx.ppfTbl iAl al with
    | none => simp [hlu, hlv] at hev
    | some yB =>
      rw [hlu, hlv] at hev; dsimp only at hev
      obtain ⟨ha0, ha1, hx⟩ := lookupPpf48_sound hctx.hppf hlu
      obtain ⟨hb0, hb1, hy⟩ := lookupPpf48_sound hctx.hppf hlv
      have hrsb0 : 0 < sp.r_sb := lt_trans (lt_trans hctx.hsp.r0_pos hctx.hsp.r0_lt_r1) hctx.hsp.r1_lt_rsb
      cases hsb : w.useSb
      · rw [hsb] at hev; simp only [Bool.false_eq_true, ↓reduceIte] at hev
        cases hok : ((B48.sub (B48.add (B48.mul ctx.sb.c (evalEllFInt48 ctx.sb ctx.tblR0 (qToB48 a) (qToB48 al) xB yB w.th1B w.nEx))
              (B48.mul ctx.sb.c0 (qToB48 (qM0 a al)))) ctx.sb.eps).ok &&
            (if YuQ9.Ell.qLe (1, 1) (qAdd a al) then B48.add (B48.mul ctx.sb.c (evalEllGradInt48 ctx.sb xB yB).1) ctx.sb.c0
             else B48.mul ctx.sb.c (evalEllGradInt48 ctx.sb xB yB).1).ok &&
            (if YuQ9.Ell.qLe (1, 1) (qAdd a al) then B48.add (B48.mul ctx.sb.c (evalEllGradInt48 ctx.sb xB yB).2) ctx.sb.c0
             else B48.mul ctx.sb.c (evalEllGradInt48 ctx.sb xB yB).2).ok &&
            (if YuQ9.Ell.qLt (1, 1) (qAdd a al) then B48.add (B48.mul ctx.sb.c (evalEllGradInt48 ctx.sb xB yB).1) ctx.sb.c0
             else B48.mul ctx.sb.c (evalEllGradInt48 ctx.sb xB yB).1).ok &&
            (if YuQ9.Ell.qLt (1, 1) (qAdd a al) then B48.add (B48.mul ctx.sb.c (evalEllGradInt48 ctx.sb xB yB).2) ctx.sb.c0
             else B48.mul ctx.sb.c (evalEllGradInt48 ctx.sb xB yB).2).ok) with
        | false => simp [hok] at hev
        | true =>
          rw [hok] at hev; simp only [↓reduceIte, Option.some.injEq] at hev; subst hev
          simp only [Bool.and_eq_true] at hok
          obtain ⟨th0B, nR0, htbl, hth0⟩ := hctx.htblR0
          have hfB : Bmem48 (evalEllFInt48 ctx.sb ctx.tblR0 (qToB48 a) (qToB48 al) xB yB w.th1B w.nEx)
              (ellF sp (qToReal a) (qToReal al)) := by
            rw [htbl]
            exact Bmem48_evalEllFInt48 hctx.hsp hctx.hsb nR0 w.nEx hth0
              (Bmem48_qToB48 a) (Bmem48_qToB48 al) ha0 ha1 hb0 hb1 hx hy
          have hm0B : Bmem48 (qToB48 (qM0 a al)) (max 0 (qToReal a + qToReal al - 1)) := by
            rw [← qM0_toReal ha_den hal_den]; exact Bmem48_qToB48 _
          have hpB : Bmem48 _ (ellPhiHat sp (qToReal a) (qToReal al) - sp.eps) :=
            Bmem48_sub (Bmem48_add (Bmem48_mul hctx.hsb.c hfB) (Bmem48_mul hctx.hsb.c0 hm0B)) hctx.hsb.eps
          have hgrad := Bmem48_evalEllGrad_pair hctx.hsp hctx.hsb hx hy
          have hcfaB := Bmem48_mul hctx.hsb.c hgrad.1
          have hcfbB := Bmem48_mul hctx.hsb.c hgrad.2.1
          have hs_den : 0 < (qAdd a al).2 := qAdd_den_pos ha_den hal_den
          have hs_r : qToReal (qAdd a al) = qToReal a + qToReal al := qAdd_toReal ha_den hal_den
          have hqLe_iff : YuQ9.Ell.qLe (1, 1) (qAdd a al) = true ↔ 1 ≤ qToReal a + qToReal al :=
            ⟨fun hq => by have := qPairLe_sound hq; rwa [hs_r, show qToReal (1, 1) = 1 by unfold qToReal; norm_num] at this,
             fun hr => qLe_one_of_le hs_den (by rw [hs_r]; exact hr)⟩
          have hqLt_iff : YuQ9.Ell.qLt (1, 1) (qAdd a al) = true ↔ 1 < qToReal a + qToReal al :=
            ⟨fun hq => by have := qLt_sound hq; rwa [hs_r, show qToReal (1, 1) = 1 by unfold qToReal; norm_num] at this,
             fun hr => qLt_one_of_lt hs_den (by rw [hs_r]; exact hr)⟩
          have hgaRB : Bmem48 (if YuQ9.Ell.qLe (1, 1) (qAdd a al) then B48.add (B48.mul ctx.sb.c (evalEllGradInt48 ctx.sb xB yB).1) ctx.sb.c0
                else B48.mul ctx.sb.c (evalEllGradInt48 ctx.sb xB yB).1)
              (partialRightA (ellPiece sp false) (qToReal a) (qToReal al)) := by
            unfold ellPiece; simp only [Bool.false_eq_true, ↓reduceIte]
            rw [partialRightA_ellPhiHat_sub_eps hctx.hsp hctx.hhess ha0 ha1 hb0 hb1]
            split_ifs with h1 h2 h2
            · exact Bmem48_add hcfaB hctx.hsb.c0
            · exact absurd (hqLe_iff.mp h1) h2
            · exact absurd (hqLe_iff.mpr h2) h1
            · simpa using hcfaB
          have hgbRB : Bmem48 (if YuQ9.Ell.qLe (1, 1) (qAdd a al) then B48.add (B48.mul ctx.sb.c (evalEllGradInt48 ctx.sb xB yB).2) ctx.sb.c0
                else B48.mul ctx.sb.c (evalEllGradInt48 ctx.sb xB yB).2)
              (partialRightB (ellPiece sp false) (qToReal a) (qToReal al)) := by
            unfold ellPiece; simp only [Bool.false_eq_true, ↓reduceIte]
            rw [partialRightB_ellPhiHat_sub_eps hctx.hsp hctx.hhess ha0 ha1 hb0 hb1]
            split_ifs with h1 h2 h2
            · exact Bmem48_add hcfbB hctx.hsb.c0
            · exact absurd (hqLe_iff.mp h1) h2
            · exact absurd (hqLe_iff.mpr h2) h1
            · simpa using hcfbB
          have hgaLB : Bmem48 (if YuQ9.Ell.qLt (1, 1) (qAdd a al) then B48.add (B48.mul ctx.sb.c (evalEllGradInt48 ctx.sb xB yB).1) ctx.sb.c0
                else B48.mul ctx.sb.c (evalEllGradInt48 ctx.sb xB yB).1)
              (partialLeftA (ellPiece sp false) (qToReal a) (qToReal al)) := by
            unfold ellPiece; simp only [Bool.false_eq_true, ↓reduceIte]
            rw [partialLeftA_ellPhiHat_sub_eps hctx.hsp hctx.hhess ha0 ha1 hb0 hb1]
            split_ifs with h1 h2 h2
            · exact Bmem48_add hcfaB hctx.hsb.c0
            · exact absurd (hqLt_iff.mp h1) h2
            · exact absurd (hqLt_iff.mpr h2) h1
            · simpa using hcfaB
          have hgbLB : Bmem48 (if YuQ9.Ell.qLt (1, 1) (qAdd a al) then B48.add (B48.mul ctx.sb.c (evalEllGradInt48 ctx.sb xB yB).2) ctx.sb.c0
                else B48.mul ctx.sb.c (evalEllGradInt48 ctx.sb xB yB).2)
              (partialLeftB (ellPiece sp false) (qToReal a) (qToReal al)) := by
            unfold ellPiece; simp only [Bool.false_eq_true, ↓reduceIte]
            rw [partialLeftB_ellPhiHat_sub_eps hctx.hsp hctx.hhess ha0 ha1 hb0 hb1]
            split_ifs with h1 h2 h2
            · exact Bmem48_add hcfbB hctx.hsb.c0
            · exact absurd (hqLt_iff.mp h1) h2
            · exact absurd (hqLt_iff.mpr h2) h1
            · simpa using hcfbB
          exact ⟨_, _, _, _, _,
            B48_lbOf_le hpB hok.1.1.1.1,
            B48_lbOf_le hgaRB hok.1.1.1.2,
            B48_lbOf_le hgbRB hok.1.1.2,
            B48_le_ubOf hgaLB hok.1.2,
            B48_le_ubOf hgbLB hok.2,
            Bmem48_lowerBall _, Bmem48_lowerBall _, Bmem48_lowerBall _, Bmem48_upperBall _, Bmem48_upperBall _⟩
      · rw [hsb] at hev; simp only [↓reduceIte] at hev
        split_ifs at hev with hok
        injection hev with hcv; subst hcv
        simp only [Bool.and_eq_true] at hok
        obtain ⟨thSbB, nSb, htbl, hthSb⟩ := hctx.htblSb
        have hpB : Bmem48 (evalGaussLambdaNegInt48 ctx.tblSb (qToB48 a) (qToB48 al) xB yB)
            (gaussLambda (-sp.r_sb) (qToReal a) (qToReal al)) := by
          rw [htbl]
          exact Bmem48_evalGaussLambdaNegInt48 nSb hrsb0.le hctx.hsp.rsb_lt_one hthSb
            (Bmem48_qToB48 a) (Bmem48_qToB48 al) ha0 ha1 hb0 hb1 hx hy
        have hgaB := Bmem48_Phi (Bmem48_div (Bmem48_add hy (Bmem48_mul hctx.hsb.rsb hx)) hctx.hssb)
        have hgbB := Bmem48_Phi (Bmem48_div (Bmem48_add hx (Bmem48_mul hctx.hsb.rsb hy)) hctx.hssb)
        have hgar := partialRightA_gaussLambda_neg hrsb0 hctx.hsp.rsb_lt_one ha0 ha1 hb0 hb1
        have hgbr := partialRightB_gaussLambda_neg hrsb0 hctx.hsp.rsb_lt_one ha0 ha1 hb0 hb1
        have hgal := partialLeftA_gaussLambda_neg hrsb0 hctx.hsp.rsb_lt_one ha0 ha1 hb0 hb1
        have hgbl := partialLeftB_gaussLambda_neg hrsb0 hctx.hsp.rsb_lt_one ha0 ha1 hb0 hb1
        exact ⟨_, _, _, _, _,
          by simpa [ellPiece] using B48_lbOf_le hpB hok.1.1,
          by simpa [ellPiece, hgar] using B48_lbOf_le hgaB hok.1.2,
          by simpa [ellPiece, hgbr] using B48_lbOf_le hgbB hok.2,
          by simpa [ellPiece, hgal] using B48_le_ubOf hgaB hok.1.2,
          by simpa [ellPiece, hgbl] using B48_le_ubOf hgbB hok.2,
          Bmem48_lowerBall _, Bmem48_lowerBall _, Bmem48_lowerBall _, Bmem48_upperBall _, Bmem48_upperBall _⟩

/-! ## 4. Soundness of 1D `U_Phi` Certificates (`EllU1DCert`) -/

private lemma check1DTangLeft_sound {omtB aLB aHB pLB sRLB uB : B48}
    {τ aL aH pL sRL u : ℝ}
    (homt : Bmem48 omtB (1 - τ)) (haL : Bmem48 aLB aL) (haH : Bmem48 aHB aH)
    (hpL : Bmem48 pLB pL) (hsL : Bmem48 sRLB sRL) (hu : Bmem48 uB u)
    (hchk : check1DTangLeft omtB aLB aHB pLB sRLB uB = true) :
    (1 - τ) * aL - pL + max (1 - τ - sRL) 0 * (aH - aL) ≤ u := by
  unfold check1DTangLeft at hchk
  have hval := Bmem48_add (Bmem48_sub (Bmem48_mul homt haL) hpL)
    (Bmem48_mul (Bmem48_max (Bmem48_sub homt hsL) Bmem48_zero) (Bmem48_sub haH haL))
  exact B48.le_sound hchk hval hu

private lemma check1DTangRight_sound {omtB aLB aHB pHB sLHB uB : B48}
    {τ aL aH pH sLH u : ℝ}
    (homt : Bmem48 omtB (1 - τ)) (haL : Bmem48 aLB aL) (haH : Bmem48 aHB aH)
    (hpH : Bmem48 pHB pH) (hsH : Bmem48 sLHB sLH) (hu : Bmem48 uB u)
    (hchk : check1DTangRight omtB aLB aHB pHB sLHB uB = true) :
    (1 - τ) * aH - pH + max (sLH - (1 - τ)) 0 * (aH - aL) ≤ u := by
  unfold check1DTangRight at hchk
  have hval := Bmem48_add (Bmem48_sub (Bmem48_mul homt haH) hpH)
    (Bmem48_mul (Bmem48_max (Bmem48_sub hsH homt) Bmem48_zero) (Bmem48_sub haH haL))
  exact B48.le_sound hchk hval hu

private lemma check1DTangKink_sound {omtB aLB aHB pLB sRLB pHB sLHB uB : B48}
    {τ aL aH pL sRL pH sLH u : ℝ} (haLH : aL ≤ aH)
    (homt : Bmem48 omtB (1 - τ)) (haL : Bmem48 aLB aL) (haH : Bmem48 aHB aH)
    (hpL : Bmem48 pLB pL) (hsL : Bmem48 sRLB sRL)
    (hpH : Bmem48 pHB pH) (hsH : Bmem48 sLHB sLH) (hu : Bmem48 uB u)
    (hchk : check1DTangKink omtB aLB aHB pLB sRLB pHB sLHB uB = true) :
    sRL < 1 - τ ∧ 1 - τ < sLH ∧
    let w := aH - aL
    let d_int := (pL - pH + sLH * w) / (sLH - sRL)
    (if d_int ≤ 0 then (1 - τ) * aL - pL
     else if w ≤ d_int then (1 - τ) * aH - pH
     else (1 - τ) * aL - pL + (1 - τ - sRL) * d_int) ≤ u := by
  unfold check1DTangKink at hchk
  cases hord : (B48.lt sRLB omtB && B48.lt omtB sLHB) with
  | false => simp [hord] at hchk
  | true =>
    simp only [hord, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
    simp only [Bool.and_eq_true] at hord
    have hsl : sRL < 1 - τ := B48.lt_sound hord.1 hsL homt
    have hsh : 1 - τ < sLH := B48.lt_sound hord.2 homt hsH
    refine ⟨hsl, hsh, ?_⟩
    dsimp only
    set w := aH - aL
    have hw0 : 0 ≤ w := by dsimp [w]; linarith
    set d_int := (pL - pH + sLH * w) / (sLH - sRL)
    have hwB : Bmem48 (B48.sub aHB aLB) w := Bmem48_sub haH haL
    have hdB : Bmem48 (B48.div (B48.add (B48.sub pLB pHB) (B48.mul sLHB (B48.sub aHB aLB))) (B48.sub sLHB sRLB)) d_int :=
      Bmem48_div (Bmem48_add (Bmem48_sub hpL hpH) (Bmem48_mul hsH hwB)) (Bmem48_sub hsH hsL)
    have hv0B : Bmem48 (B48.sub (B48.mul omtB aLB) pLB) ((1 - τ) * aL - pL) := Bmem48_sub (Bmem48_mul homt haL) hpL
    have hv1B : Bmem48 (B48.sub (B48.mul omtB aHB) pHB) ((1 - τ) * aH - pH) := Bmem48_sub (Bmem48_mul homt haH) hpH
    have hvmB : Bmem48 (B48.add (B48.sub (B48.mul omtB aLB) pLB) (B48.mul (B48.sub omtB sRLB) _))
        ((1 - τ) * aL - pL + (1 - τ - sRL) * d_int) :=
      Bmem48_add hv0B (Bmem48_mul (B48.sub omtB sRLB |> fun _ => Bmem48_sub homt hsL) hdB)
    have hden : 0 < sLH - sRL := by linarith
    have hcross : (1 - τ) * aL - pL + (1 - τ - sRL) * d_int = (1 - τ) * aH - pH + (sLH - (1 - τ)) * (w - d_int) := by
      dsimp [d_int, w]; field_simp [hden.ne']; ring
    split_ifs at hchk with hc1 hc2 hc3
    · have hd0 : d_int ≤ 0 := B48.le_sound hc1 hdB Bmem48_zero
      rw [if_pos hd0]; exact B48.le_sound hchk hv0B hu
    · have hdw : w ≤ d_int := B48.le_sound hc2 hwB hdB
      have hle1 : (1 - τ) * aH - pH ≤ u := B48.le_sound hchk hv1B hu
      split_ifs with hd0
      · have hd_eq : d_int = 0 := le_antisymm hd0 (le_trans hw0 hdw)
        have hw_eq : w = 0 := le_antisymm (le_trans hdw hd0) hw0
        rw [hd_eq, hw_eq] at hcross; linarith
      · exact hle1
    · simp only [Bool.and_eq_true] at hc3
      have h0d : 0 ≤ d_int := B48.le_sound hc3.1 Bmem48_zero hdB
      have hdw : d_int ≤ w := B48.le_sound hc3.2 hdB hwB
      have hmid : (1 - τ) * aL - pL + (1 - τ - sRL) * d_int ≤ u := B48.le_sound hchk hvmB hu
      split_ifs with hd0 hdw'
      · have hd_eq : d_int = 0 := le_antisymm hd0 h0d; rw [hd_eq] at hmid; linarith
      · have hd_eq : d_int = w := le_antisymm hdw hdw'
        rw [hd_eq] at hcross hmid; linarith
      · exact hmid
    · simp only [Bool.and_eq_true] at hchk
      split_ifs
      · exact B48.le_sound hchk.1.1 hv0B hu
      · exact B48.le_sound hchk.1.2 hv1B hu
      · exact B48.le_sound hchk.2 hvmB hu

/-- Lift one verified `EllU1DCert` into `U1DSummaryValid` (parameterized on `TwoPointValid sp.r (ellPhiTilde sp)`!). -/
theorem u1dSummaryValid_of_checkEllU1DCert {spQ : EllSpecQ} {ctx : EllLorCtx48} {c : EllU1DCert}
    (hctx : EllLorCtx48Valid ctx (ellSpecQToReal spQ))
    (hTwoPt : TwoPointValid (ellSpecQToReal spQ).r (ellPhiTilde (ellSpecQToReal spQ)))
    (hchk : checkEllU1DCert ctx c = true) :
    U1DSummaryValid (ellU1DCertToSummary spQ.r c) := by
  set sp := ellSpecQToReal spQ
  have hr0 : 0 ≤ sp.r := hctx.hsp.r_pos.le
  have hr1 : sp.r ≤ 1 := (lt_trans hctx.hsp.r_lt_r0 (lt_trans hctx.hsp.r0_lt_r1 hctx.hsp.r1_lt_one)).le
  unfold checkEllU1DCert at hchk
  split_ifs at hchk with hdom
  simp only [Bool.not_eq_true'] at hdom
  have hdom' : (qPairInClosed01 c.mu && decide (0 < c.tau.2) && decide (0 < c.uBound.2)) = true := by
    cases h : (qPairInClosed01 c.mu && decide (0 < c.tau.2) && decide (0 < c.uBound.2)) <;> simp_all
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hdom'
  obtain ⟨⟨hmu_c, htau_den⟩, hu_den⟩ := hdom'
  obtain ⟨hmu_den, hmu_Icc⟩ := qPairInClosed01_sound hmu_c
  refine ⟨hr0, hr1, hmu_Icc.1, hmu_Icc.2, qValid_qPairToQVal hu_den, ellPhiTilde sp, hTwoPt, ?_⟩
  change U_Phi (ellPhiTilde sp) (qToReal c.tau) (qToReal c.mu) ≤ qToReal c.uBound
  unfold U_Phi
  refine csSup_le ⟨_, ⟨(0 : ℝ), ⟨le_rfl, zero_le_one⟩, rfl⟩⟩ ?_
  rintro _ ⟨α, hα, rfl⟩
  cases hkind : c.kind with
  | trivZero =>
    rw [hkind] at hchk; simp only [Bool.and_eq_true, Bool.or_eq_true] at hchk
    have hu0 : 0 ≤ qToReal c.uBound := by
      have := qPairLe_sound hchk.2; rwa [show qToReal (0, 1) = 0 by unfold qToReal; norm_num] at this
    rcases hchk.1 with ⟨hmu0, htau0⟩ | htau1
    · have hm0 : qToReal c.mu = 0 := by
        have := qPairEq_sound hmu0; rwa [show qToReal (0, 1) = 0 by unfold qToReal; norm_num] at this
      have ht0 : 0 ≤ qToReal c.tau := by
        have := qPairLe_sound htau0; rwa [show qToReal (0, 1) = 0 by unfold qToReal; norm_num] at this
      unfold lorenzObj; rw [hm0, sub_zero, ellPhiTilde_one_left hctx.hsp hα]
      nlinarith [hα.1]
    · have ht1 : 1 ≤ qToReal c.tau := by
        have := qPairLe_sound htau1; rwa [show qToReal (1, 1) = 1 by unfold qToReal; norm_num] at this
      have hphi_nn : 0 ≤ ellPhiTilde sp (1 - qToReal c.mu) α :=
        (ellPhiTilde_mem_Icc hctx.hsp ⟨by linarith [hmu_Icc.2], by linarith [hmu_Icc.1]⟩ hα).1
      unfold lorenzObj; nlinarith [hα.1]
  | trivOne =>
    rw [hkind] at hchk; simp only [Bool.and_eq_true] at hchk
    have hm1 : qToReal c.mu = 1 := by
      have := qPairEq_sound hchk.1.1; rwa [show qToReal (1, 1) = 1 by unfold qToReal; norm_num] at this
    have hu0 : 0 ≤ qToReal c.uBound := by
      have := qPairLe_sound hchk.1.2; rwa [show qToReal (0, 1) = 0 by unfold qToReal; norm_num] at this
    have hu1 : 1 - qToReal c.tau ≤ qToReal c.uBound := by
      have := qPairLe_sound hchk.2
      rwa [qSub_toReal (by omega) htau_den, show qToReal (1, 1) = 1 by unfold qToReal; norm_num] at this
    unfold lorenzObj; rw [hm1, sub_self, ellPhiTilde_zero_left hctx.hsp hα, sub_zero]
    nlinarith [hα.1, hα.2]
  | twoPt ia wL wH =>
    rw [hkind] at hchk; dsimp only at hchk
    set aQ := qSub (1, 1) c.mu
    have haQ_den : 0 < aQ.2 := qSub_den_pos (by omega) hmu_den
    have haQ_r : qToReal aQ = 1 - qToReal c.mu := by
      dsimp [aQ]; rw [qSub_toReal (by omega) hmu_den]; unfold qToReal; norm_num
    cases ha_ok : (qPairInOpen01 aQ && qPairInOpen01 wL.alpha && qPairInOpen01 wH.alpha &&
        YuQ9.Ell.qLe wL.alpha wH.alpha) with
    | false => simp [ha_ok] at hchk
    | true =>
      rw [ha_ok] at hchk; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
      simp only [Bool.and_eq_true] at ha_ok
      obtain ⟨⟨⟨ha_op, hL_op⟩, hH_op⟩, hLH_q⟩ := ha_ok
      obtain ⟨_, ha0, ha1⟩ := qPairInOpen01_sound ha_op
      obtain ⟨hL_den, hL0, hL1⟩ := qPairInOpen01_sound hL_op
      obtain ⟨hH_den, hH0, hH1⟩ := qPairInOpen01_sound hH_op
      have hLH : qToReal wL.alpha ≤ qToReal wH.alpha := qPairLe_sound hLH_q
      cases hevL : evalEllPt1D48 ctx aQ ia wL with
      | none => simp [hevL] at hchk
      | some ptL =>
        cases hevH : evalEllPt1D48 ctx aQ ia wH with
        | none => simp [hevL, hevH] at hchk
        | some ptH =>
          simp only [hevL, hevH, Bool.and_eq_true] at hchk
          obtain ⟨⟨hokLeft, hokRight⟩, hokMid⟩ := hchk
          obtain ⟨pL, sRL, sLL, hpL, hsRL, hsLL, hmPL, hmSRL, hmSLL⟩ :=
            evalEllPt1D48_sound hctx haQ_den hL_den hevL
          obtain ⟨pH, sRH, sLH, hpH, hsRH, hsLH, hmPH, hmSRH, hmSLH⟩ :=
            evalEllPt1D48_sound hctx haQ_den hH_den hevH
          have homt : Bmem48 (B48.sub B48.one (qToB48 c.tau)) (1 - qToReal c.tau) :=
            Bmem48_sub Bmem48_one (Bmem48_qToB48 c.tau)
          have hpieceL := ellPiece_lorenz_hyps hctx.hsp hctx.hhess wL.useSb
          have hpieceH := ellPiece_lorenz_hyps hctx.hsp hctx.hhess wH.useSb
          have hsubL_right : ∀ x ∈ Icc (0 : ℝ) (qToReal wL.alpha),
              pL - sLL * (qToReal wL.alpha - x) ≤ ellPhiTilde sp (1 - qToReal c.mu) x := fun x hx => by
            rw [← haQ_r]
            have hx01 : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1, hx.2.trans hL1.le⟩
            have h1 := sub_le_leftDeriv01_mul (f := fun t => ellPiece sp wL.useSb (qToReal aQ) t)
              (fun u v hu hv huv => hpieceL.2.2.2 (qToReal aQ) u v ⟨ha0.le, ha1.le⟩ hu hv huv)
              hx01 ⟨hL0.le, hL1.le⟩ hx.2
            have h2 : leftDeriv01 (fun t => ellPiece sp wL.useSb (qToReal aQ) t) (qToReal wL.alpha) ≤ sLL := hsLL
            have h3 := ellPiece_le_ellPhiTilde sp wL.useSb (qToReal aQ) x
            nlinarith [hx.2]
          have hsubL_left : ∀ x ∈ Icc (qToReal wL.alpha) (qToReal wH.alpha),
              pL + sRL * (x - qToReal wL.alpha) ≤ ellPhiTilde sp (1 - qToReal c.mu) x := fun x hx => by
            rw [← haQ_r]
            have hx01 : x ∈ Icc (0 : ℝ) 1 := ⟨hL0.le.trans hx.1, hx.2.trans hH1.le⟩
            have h1 := rightDeriv01_mul_le_sub (f := fun t => ellPiece sp wL.useSb (qToReal aQ) t)
              (fun u v hu hv huv => hpieceL.2.2.2 (qToReal aQ) u v ⟨ha0.le, ha1.le⟩ hu hv huv)
              ⟨hL0.le, hL1.le⟩ hx01 hx.1
            have h2 : sRL ≤ rightDeriv01 (fun t => ellPiece sp wL.useSb (qToReal aQ) t) (qToReal wL.alpha) := hsRL
            have h3 := ellPiece_le_ellPhiTilde sp wL.useSb (qToReal aQ) x
            nlinarith [hx.1]
          have hsubH_left : ∀ x ∈ Icc (qToReal wH.alpha) 1,
              pH + sRH * (x - qToReal wH.alpha) ≤ ellPhiTilde sp (1 - qToReal c.mu) x := fun x hx => by
            rw [← haQ_r]
            have hx01 : x ∈ Icc (0 : ℝ) 1 := ⟨hH0.le.trans hx.1, hx.2⟩
            have h1 := rightDeriv01_mul_le_sub (f := fun t => ellPiece sp wH.useSb (qToReal aQ) t)
              (fun u v hu hv huv => hpieceH.2.2.2 (qToReal aQ) u v ⟨ha0.le, ha1.le⟩ hu hv huv)
              ⟨hH0.le, hH1.le⟩ hx01 hx.1
            have h2 : sRH ≤ rightDeriv01 (fun t => ellPiece sp wH.useSb (qToReal aQ) t) (qToReal wH.alpha) := hsRH
            have h3 := ellPiece_le_ellPhiTilde sp wH.useSb (qToReal aQ) x
            nlinarith [hx.1]
          have hsubH_right : ∀ x ∈ Icc (qToReal wL.alpha) (qToReal wH.alpha),
              pH - sLH * (qToReal wH.alpha - x) ≤ ellPhiTilde sp (1 - qToReal c.mu) x := fun x hx => by
            rw [← haQ_r]
            have hx01 : x ∈ Icc (0 : ℝ) 1 := ⟨hL0.le.trans hx.1, hx.2.trans hH1.le⟩
            have h1 := sub_le_leftDeriv01_mul (f := fun t => ellPiece sp wH.useSb (qToReal aQ) t)
              (fun u v hu hv huv => hpieceH.2.2.2 (qToReal aQ) u v ⟨ha0.le, ha1.le⟩ hu hv huv)
              hx01 ⟨hH0.le, hH1.le⟩ hx.2
            have h2 : leftDeriv01 (fun t => ellPiece sp wH.useSb (qToReal aQ) t) (qToReal wH.alpha) ≤ sLH := hsLH
            have h3 := ellPiece_le_ellPhiTilde sp wH.useSb (qToReal aQ) x
            nlinarith [hx.2]
          rcases le_total α (qToReal wL.alpha) with h1 | h1
          · exact (lorenzObj_le_one_tangent_right ⟨hα.1, h1⟩ hsubL_right).trans
              (check1DTangRight_sound homt Bmem48_zero (Bmem48_qToB48 wL.alpha) hmPL hmSLL (Bmem48_qToB48 c.uBound) hokLeft)
          · rcases le_total (qToReal wH.alpha) α with h2 | h2
            · exact (lorenzObj_le_one_tangent_left ⟨h2, hα.2⟩ hsubH_left).trans
                (check1DTangLeft_sound homt (Bmem48_qToB48 wH.alpha) Bmem48_one hmPH hmSRH (Bmem48_qToB48 c.uBound) hokRight)
            · split_ifs at hokMid with heq
              · have ha_eq : α = qToReal wL.alpha := le_antisymm (h2.trans (qPairEq_sound heq).symm.le) h1
                exact (lorenzObj_le_one_tangent_right ⟨hα.1, ha_eq.le⟩ hsubL_right).trans
                  (check1DTangRight_sound homt Bmem48_zero (Bmem48_qToB48 wL.alpha) hmPL hmSLL (Bmem48_qToB48 c.uBound) hokLeft)
              · simp only [Bool.or_eq_true] at hokMid
                rcases hokMid with (hml | hmr) | hmk
                · exact (lorenzObj_le_one_tangent_left ⟨h1, h2⟩ hsubL_left).trans
                    (check1DTangLeft_sound homt (Bmem48_qToB48 wL.alpha) (Bmem48_qToB48 wH.alpha) hmPL hmSRL (Bmem48_qToB48 c.uBound) hml)
                · exact (lorenzObj_le_one_tangent_right ⟨h1, h2⟩ hsubH_right).trans
                    (check1DTangRight_sound homt (Bmem48_qToB48 wL.alpha) (Bmem48_qToB48 wH.alpha) hmPH hmSLH (Bmem48_qToB48 c.uBound) hmr)
                · obtain ⟨hsl, hsh, hkbd⟩ := check1DTangKink_sound hLH homt (Bmem48_qToB48 wL.alpha) (Bmem48_qToB48 wH.alpha)
                    hmPL hmSRL hmPH hmSLH (Bmem48_qToB48 c.uBound) hmk
                  exact (lorenzObj_le_two_tangent_kink ⟨h1, h2⟩ hsl hsh hsubL_left hsubH_right).trans hkbd

/-- Lift a verified pure-kernel `checkEllU1DShard` shard directly into `U1DSummaryValid`. -/
theorem u1dSummariesValid_of_checkEllU1DShard {spQ : EllSpecQ} {th0B thSbB : B48} {nR0 nSb : Nat}
    {ppfTbl : Array (QPair × B48)} {certs : List EllU1DCert}
    (hsp : EllSpecValid (ellSpecQToReal spQ))
    (hhess : EllGlobalHessPos (ellSpecQToReal spQ))
    (hTwoPt : TwoPointValid (ellSpecQToReal spQ).r (ellPhiTilde (ellSpecQToReal spQ)))
    (hchk : checkEllU1DShard spQ th0B thSbB nR0 nSb ppfTbl certs = true) :
    ∀ s ∈ certs.map (ellU1DCertToSummary spQ.r), U1DSummaryValid s := by
  unfold checkEllU1DShard at hchk
  split_ifs at hchk with hhdr
  simp only [Bool.not_eq_true'] at hhdr
  have hhdr' : checkEllLorCtx48Header spQ th0B thSbB ppfTbl = true := by
    cases h : checkEllLorCtx48Header spQ th0B thSbB ppfTbl <;> simp_all
  have hctx := mkEllLorCtx48_valid (nR0 := nR0) (nSb := nSb) hsp hhess hhdr'
  intro s hs
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hs
  exact u1dSummaryValid_of_checkEllU1DCert hctx hTwoPt (List.all_eq_true.mp hchk c hc)

/-! ## 5. Soundness of 2D `U_{b,1}` Certificates (`EllUb1Cert`) & `Ub1SummaryValid` -/

/-- Semantic validity of a `Ub1Summary`: `rAnc ∈ [0, 1]`, `0 ≤ bLo ≤ bHi ≤ 1`, `uBound` valid,
and there exists a `TwoPointValid` envelope `Φ` at `rAnc` with `∀ β ∈ [bLo, bHi], U_b1 rAnc Φ tau β ≤ uBound`. -/
def Ub1SummaryValid (s : Ub1Summary) : Prop :=
  0 ≤ evalQVal s.rAnc ∧ evalQVal s.rAnc ≤ 1 ∧
  0 ≤ evalQVal s.bLo ∧ evalQVal s.bLo ≤ evalQVal s.bHi ∧ evalQVal s.bHi ≤ 1 ∧
  qValid s.uBound = true ∧
  ∃ Φ : ℝ → ℝ → ℝ, TwoPointValid (evalQVal s.rAnc) Φ ∧
    ∀ β ∈ Icc (evalQVal s.bLo) (evalQVal s.bHi),
      U_b1 (evalQVal s.rAnc) Φ (evalQVal s.tau) β ≤ evalQVal s.uBound

private lemma Bmem48_evalPlaneLCorners48 {omtHalfB waB wbB hdbB dawB aLB aHB : B48}
    {c1 c2 : EllCorner48Val}
    {τ wa wb b₀ b₁ α_l α_h p1 ga1 gb1 p2 ga2 gb2 : ℝ}
    (homt : Bmem48 omtHalfB ((1 - τ) / 2)) (hwa : Bmem48 waB wa) (hwb : Bmem48 wbB wb)
    (hhdb : Bmem48 hdbB ((b₁ - b₀) / 2)) (hdaw : Bmem48 dawB (α_h - α_l))
    (haL : Bmem48 aLB α_l) (haH : Bmem48 aHB α_h)
    (hp1 : Bmem48 c1.pLo p1) (hga1 : Bmem48 c1.gaR ga1) (hgb1 : Bmem48 c1.gbR gb1)
    (hp2 : Bmem48 c2.pLo p2) (hga2 : Bmem48 c2.gaR ga2) (hgb2 : Bmem48 c2.gbR gb2) :
    let res := evalPlaneLCorners48 omtHalfB waB wbB hdbB dawB aLB aHB c1 c2
    Bmem48 res.1 (planeL τ wa wb b₀ b₁ α_l p1 ga1 gb1 p2 ga2 gb2 b₀ α_l) ∧
    Bmem48 res.2.1 (planeL τ wa wb b₀ b₁ α_l p1 ga1 gb1 p2 ga2 gb2 b₁ α_l) ∧
    Bmem48 res.2.2.1 (planeL τ wa wb b₀ b₁ α_l p1 ga1 gb1 p2 ga2 gb2 b₀ α_h) ∧
    Bmem48 res.2.2.2 (planeL τ wa wb b₀ b₁ α_l p1 ga1 gb1 p2 ga2 gb2 b₁ α_h) := by
  obtain ⟨hc00, hc10, hc01, hc11⟩ := planeL_corners τ wa wb b₀ b₁ α_l α_h p1 ga1 gb1 p2 ga2 gb2
  rw [hc00, hc10, hc01, hc11]
  unfold evalPlaneLCorners48; dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact Bmem48_sub (Bmem48_mul homt haL) (Bmem48_add (Bmem48_mul hwa hp1) (Bmem48_mul hwb (Bmem48_add hp2 (Bmem48_mul hga2 hhdb))))
  · exact Bmem48_sub (Bmem48_mul homt haL) (Bmem48_add (Bmem48_mul hwa (Bmem48_add hp1 (Bmem48_mul hga1 hhdb))) (Bmem48_mul hwb hp2))
  · exact Bmem48_sub (Bmem48_mul homt haH) (Bmem48_add (Bmem48_mul hwa (Bmem48_add hp1 (Bmem48_mul hgb1 hdaw)))
      (Bmem48_mul hwb (Bmem48_add (Bmem48_add hp2 (Bmem48_mul hga2 hhdb)) (Bmem48_mul hgb2 hdaw))))
  · exact Bmem48_sub (Bmem48_mul homt haH) (Bmem48_add (Bmem48_mul hwa (Bmem48_add (Bmem48_add hp1 (Bmem48_mul hga1 hhdb)) (Bmem48_mul hgb1 hdaw)))
      (Bmem48_mul hwb (Bmem48_add hp2 (Bmem48_mul hgb2 hdaw))))

private lemma Bmem48_evalPlaneHCorners48 {omtHalfB waB wbB hdbB dawB aLB aHB : B48}
    {c1 c2 : EllCorner48Val}
    {τ wa wb b₀ b₁ α_l α_h p1 ga1 gb1 p2 ga2 gb2 : ℝ}
    (homt : Bmem48 omtHalfB ((1 - τ) / 2)) (hwa : Bmem48 waB wa) (hwb : Bmem48 wbB wb)
    (hhdb : Bmem48 hdbB ((b₁ - b₀) / 2)) (hdaw : Bmem48 dawB (α_h - α_l))
    (haL : Bmem48 aLB α_l) (haH : Bmem48 aHB α_h)
    (hp1 : Bmem48 c1.pLo p1) (hga1 : Bmem48 c1.gaL ga1) (hgb1 : Bmem48 c1.gbL gb1)
    (hp2 : Bmem48 c2.pLo p2) (hga2 : Bmem48 c2.gaL ga2) (hgb2 : Bmem48 c2.gbL gb2) :
    let res := evalPlaneHCorners48 omtHalfB waB wbB hdbB dawB aLB aHB c1 c2
    Bmem48 res.1 (planeH τ wa wb b₀ b₁ α_h p1 ga1 gb1 p2 ga2 gb2 b₀ α_l) ∧
    Bmem48 res.2.1 (planeH τ wa wb b₀ b₁ α_h p1 ga1 gb1 p2 ga2 gb2 b₁ α_l) ∧
    Bmem48 res.2.2.1 (planeH τ wa wb b₀ b₁ α_h p1 ga1 gb1 p2 ga2 gb2 b₀ α_h) ∧
    Bmem48 res.2.2.2 (planeH τ wa wb b₀ b₁ α_h p1 ga1 gb1 p2 ga2 gb2 b₁ α_h) := by
  obtain ⟨hc00, hc10, hc01, hc11⟩ := planeH_corners τ wa wb b₀ b₁ α_l α_h p1 ga1 gb1 p2 ga2 gb2
  rw [hc00, hc10, hc01, hc11]
  unfold evalPlaneHCorners48; dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact Bmem48_sub (Bmem48_mul homt haL) (Bmem48_add (Bmem48_mul hwa (Bmem48_sub (Bmem48_sub hp1 (Bmem48_mul hga1 hhdb)) (Bmem48_mul hgb1 hdaw)))
      (Bmem48_mul hwb (Bmem48_sub hp2 (Bmem48_mul hgb2 hdaw))))
  · exact Bmem48_sub (Bmem48_mul homt haL) (Bmem48_add (Bmem48_mul hwa (Bmem48_sub hp1 (Bmem48_mul hgb1 hdaw)))
      (Bmem48_mul hwb (Bmem48_sub (Bmem48_sub hp2 (Bmem48_mul hga2 hhdb)) (Bmem48_mul hgb2 hdaw))))
  · exact Bmem48_sub (Bmem48_mul homt haH) (Bmem48_add (Bmem48_mul hwa (Bmem48_sub hp1 (Bmem48_mul hga1 hhdb))) (Bmem48_mul hwb hp2))
  · exact Bmem48_sub (Bmem48_mul homt haH) (Bmem48_add (Bmem48_mul hwa hp1) (Bmem48_mul hwb (Bmem48_sub hp2 (Bmem48_mul hga2 hhdb))))

private lemma checkUb1Rect_sound {ctx : EllLorCtx48} {sp : EllSpec}
    (hctx : EllLorCtx48Valid ctx sp)
    {omtHalfB waB wbB mB hdbB : B48} {τ wa wb M : ℝ}
    (hwa0 : 0 ≤ wa) (hwb0 : 0 ≤ wb)
    (homt : Bmem48 omtHalfB ((1 - τ) / 2)) (hwa : Bmem48 waB wa) (hwb : Bmem48 wbB wb) (hmB : Bmem48 mB M)
    {st : Ub1Strip} (hb0_den : 0 < st.b0.2) (hb1_den : 0 < st.b1.2)
    (hb0_nn : 0 ≤ qToReal st.b0) (hb01 : qToReal st.b0 ≤ qToReal st.b1) (hb1_lt : qToReal st.b1 < 1)
    (hhdb : Bmem48 hdbB ((qToReal st.b1 - qToReal st.b0) / 2))
    {rc : Ub1Rect}
    (hchk : checkUb1Rect ctx omtHalfB waB wbB mB hdbB
      (qHalf (qAdd (1, 1) st.b0)) (qHalf (qAdd (1, 1) st.b1))
      (qHalf (qSub (1, 1) st.b1)) (qHalf (qSub (1, 1) st.b0)) st rc = true)
    {β α : ℝ} (hβ : β ∈ Icc (qToReal st.b0) (qToReal st.b1)) (hα : α ∈ Icc (qToReal rc.aLo) (qToReal rc.aHi)) :
    lorenzBranchG wa wb (ellPhiTilde sp) τ β α ≤ M := by
  set mp0 := qHalf (qAdd (1, 1) st.b0)
  set mp1 := qHalf (qAdd (1, 1) st.b1)
  set mm0 := qHalf (qSub (1, 1) st.b1)
  set mm1 := qHalf (qSub (1, 1) st.b0)
  have hmp0_den : 0 < mp0.2 := qHalf_den_pos (qAdd_den_pos (by omega) hb0_den)
  have hmp1_den : 0 < mp1.2 := qHalf_den_pos (qAdd_den_pos (by omega) hb1_den)
  have hmm0_den : 0 < mm0.2 := qHalf_den_pos (qSub_den_pos (by omega) hb1_den)
  have hmm1_den : 0 < mm1.2 := qHalf_den_pos (qSub_den_pos (by omega) hb0_den)
  have hmp0_r : qToReal mp0 = (1 + qToReal st.b0) / 2 := by
    dsimp [mp0]; rw [qHalf_toReal (qAdd_den_pos (by omega) hb0_den), qAdd_toReal (by omega) hb0_den]; unfold qToReal; norm_num
  have hmp1_r : qToReal mp1 = (1 + qToReal st.b1) / 2 := by
    dsimp [mp1]; rw [qHalf_toReal (qAdd_den_pos (by omega) hb1_den), qAdd_toReal (by omega) hb1_den]; unfold qToReal; norm_num
  have hmm0_r : qToReal mm0 = (1 - qToReal st.b1) / 2 := by
    dsimp [mm0]; rw [qHalf_toReal (qSub_den_pos (by omega) hb1_den), qSub_toReal (by omega) hb1_den]; unfold qToReal; norm_num
  have hmm1_r : qToReal mm1 = (1 - qToReal st.b0) / 2 := by
    dsimp [mm1]; rw [qHalf_toReal (qSub_den_pos (by omega) hb0_den), qSub_toReal (by omega) hb0_den]; unfold qToReal; norm_num
  have hb0_m11 : qToReal st.b0 ∈ Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hb1_m11 : qToReal st.b1 ∈ Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
  unfold checkUb1Rect at hchk
  cases hdom : (qPairInClosed01 rc.aLo && qPairInClosed01 rc.aHi && YuQ9.Ell.qLe rc.aLo rc.aHi) with
  | false => simp [hdom] at hchk
  | true =>
    rw [hdom] at hchk; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
    simp only [Bool.and_eq_true] at hdom
    obtain ⟨⟨hal_c, hah_c⟩, _⟩ := hdom
    obtain ⟨hal_den, hal_Icc⟩ := qPairInClosed01_sound hal_c
    obtain ⟨hah_den, hah_Icc⟩ := qPairInClosed01_sound hah_c
    have hdaw : Bmem48 (B48.sub (qToB48 rc.aHi) (qToB48 rc.aLo)) (qToReal rc.aHi - qToReal rc.aLo) :=
      Bmem48_sub (Bmem48_qToB48 rc.aHi) (Bmem48_qToB48 rc.aLo)
    cases hrule : rc.rule with
    | onlyH w1H w2H =>
      rw [hrule] at hchk; dsimp only at hchk
      cases hop : qPairInOpen01 rc.aHi with
      | false => simp [hop] at hchk
      | true =>
        rw [hop] at hchk; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
        cases he1 : evalEllCorner48 ctx mp1 rc.aHi st.iMp1 rc.iHi w1H with
        | none => simp [he1] at hchk
        | some c1H =>
          cases he2 : evalEllCorner48 ctx mm1 rc.aHi st.iMm1 rc.iHi w2H with
          | none => simp [he1, he2] at hchk
          | some c2H =>
            rw [he1, he2] at hchk; dsimp only at hchk
            simp only [Bool.and_eq_true] at hchk
            obtain ⟨p1H, ga1H, gb1H, ga1HL, gb1HL, hp1H, _, _, hga1HL, hgb1HL, mP1, _, _, mGa1, mGb1⟩ :=
              evalEllCorner48_sound hctx hmp1_den hah_den he1
            obtain ⟨p2H, ga2H, gb2H, ga2HL, gb2HL, hp2H, _, _, hga2HL, hgb2HL, mP2, _, _, mGa2, mGb2⟩ :=
              evalEllCorner48_sound hctx hmm1_den hah_den he2
            rw [hmp1_r] at hp1H hga1HL hgb1HL
            rw [hmm1_r] at hp2H hga2HL hgb2HL
            have hph1 := ellPiece_lorenz_hyps hctx.hsp hctx.hhess w1H.useSb
            have hph2 := ellPiece_lorenz_hyps hctx.hsp hctx.hhess w2H.useSb
            have hH_le : ∀ b ∈ Icc (qToReal st.b0) (qToReal st.b1), ∀ a ∈ Icc (qToReal rc.aLo) (qToReal rc.aHi),
                lorenzBranchG wa wb (ellPhiTilde sp) τ b a ≤
                  planeH τ wa wb (qToReal st.b0) (qToReal st.b1) (qToReal rc.aHi) p1H ga1HL gb1HL p2H ga2HL gb2HL b a :=
              fun b hb a ha => lorenzBranchG_le_planeH
                (fun u _ v _ => ellPiece_le_ellPhiTilde sp w1H.useSb u v)
                (fun u _ v _ => ellPiece_le_ellPhiTilde sp w2H.useSb u v)
                hph1.1 hph1.2.1 hph1.2.2 hph2.1 hph2.2.1 hph2.2.2 hwa0 hwb0 hb0_m11 hb1_m11 hal_Icc hah_Icc hb ha
                hp1H hga1HL hgb1HL hp2H hga2HL hgb2HL
            have hcomb : lorenzBranchG wa wb (ellPhiTilde sp) τ β α ≤
                max (max (planeH τ wa wb (qToReal st.b0) (qToReal st.b1) (qToReal rc.aHi) p1H ga1HL gb1HL p2H ga2HL gb2HL (qToReal st.b0) (qToReal rc.aLo))
                         (planeH τ wa wb (qToReal st.b0) (qToReal st.b1) (qToReal rc.aHi) p1H ga1HL gb1HL p2H ga2HL gb2HL (qToReal st.b1) (qToReal rc.aLo)))
                    (max (planeH τ wa wb (qToReal st.b0) (qToReal st.b1) (qToReal rc.aHi) p1H ga1HL gb1HL p2H ga2HL gb2HL (qToReal st.b0) (qToReal rc.aHi))
                         (planeH τ wa wb (qToReal st.b0) (qToReal st.b1) (qToReal rc.aHi) p1H ga1HL gb1HL p2H ga2HL gb2HL (qToReal st.b1) (qToReal rc.aHi))) := by
              set cH0 := planeH τ wa wb (qToReal st.b0) (qToReal st.b1) (qToReal rc.aHi) p1H ga1HL gb1HL p2H ga2HL gb2HL (qToReal st.b1) (qToReal rc.aHi) -
                planeSlopeP wa wb ga1HL ga2HL * qToReal st.b1 - planeSlopeQ τ wa wb gb1HL gb2HL * qToReal rc.aHi
              have hHeq : ∀ b a, planeH τ wa wb (qToReal st.b0) (qToReal st.b1) (qToReal rc.aHi) p1H ga1HL gb1HL p2H ga2HL gb2HL b a =
                  cH0 + planeSlopeP wa wb ga1HL ga2HL * b + planeSlopeQ τ wa wb gb1HL gb2HL * a := fun b a => by
                rw [planeH_eq_affine]; dsimp [cH0]; ring
              refine (hH_le β hβ α hα).trans ?_
              simp_rw [hHeq]
              exact affine_le_max4_corners _ _ _ (qToReal st.b0) (qToReal st.b1) (qToReal rc.aLo) (qToReal rc.aHi) β α hβ hα
            have hc := Bmem48_evalPlaneHCorners48 homt hwa hwb hhdb hdaw (Bmem48_qToB48 rc.aLo) (Bmem48_qToB48 rc.aHi)
              mP1 mGa1 mGb1 mP2 mGa2 mGb2
            have h00 := B48.le_sound hchk.1.1.1 hc.1 hmB
            have h10 := B48.le_sound hchk.1.1.2 hc.2.1 hmB
            have h01 := B48.le_sound hchk.1.2 hc.2.2.1 hmB
            have h11 := B48.le_sound hchk.2 hc.2.2.2 hmB
            exact hcomb.trans (max_le (max_le h00 h10) (max_le h01 h11))
    | onlyL w1L w2L =>
      rw [hrule] at hchk; dsimp only at hchk
      cases hop : qPairInOpen01 rc.aLo with
      | false => simp [hop] at hchk
      | true =>
        rw [hop] at hchk; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
        cases he1 : evalEllCorner48 ctx mp0 rc.aLo st.iMp0 rc.iLo w1L with
        | none => simp [he1] at hchk
        | some c1L =>
          cases he2 : evalEllCorner48 ctx mm0 rc.aLo st.iMm0 rc.iLo w2L with
          | none => simp [he1, he2] at hchk
          | some c2L =>
            rw [he1, he2] at hchk; dsimp only at hchk
            simp only [Bool.and_eq_true] at hchk
            obtain ⟨p1L, ga1L, gb1L, _, _, hp1L, hga1L, hgb1L, _, _, mP1, mGa1, mGb1, _, _⟩ :=
              evalEllCorner48_sound hctx hmp0_den hal_den he1
            obtain ⟨p2L, ga2L, gb2L, _, _, hp2L, hga2L, hgb2L, _, _, mP2, mGa2, mGb2, _, _⟩ :=
              evalEllCorner48_sound hctx hmm0_den hal_den he2
            rw [hmp0_r] at hp1L hga1L hgb1L
            rw [hmm0_r] at hp2L hga2L hgb2L
            have hpl1 := ellPiece_lorenz_hyps hctx.hsp hctx.hhess w1L.useSb
            have hpl2 := ellPiece_lorenz_hyps hctx.hsp hctx.hhess w2L.useSb
            have hL_le : ∀ b ∈ Icc (qToReal st.b0) (qToReal st.b1), ∀ a ∈ Icc (qToReal rc.aLo) (qToReal rc.aHi),
                lorenzBranchG wa wb (ellPhiTilde sp) τ b a ≤
                  planeL τ wa wb (qToReal st.b0) (qToReal st.b1) (qToReal rc.aLo) p1L ga1L gb1L p2L ga2L gb2L b a :=
              fun b hb a ha => lorenzBranchG_le_planeL
                (fun u _ v _ => ellPiece_le_ellPhiTilde sp w1L.useSb u v)
                (fun u _ v _ => ellPiece_le_ellPhiTilde sp w2L.useSb u v)
                hpl1.1 hpl1.2.1 hpl1.2.2 hpl2.1 hpl2.2.1 hpl2.2.2 hwa0 hwb0 hb0_m11 hb1_m11 hal_Icc hah_Icc hb ha
                hp1L hga1L hgb1L hp2L hga2L hgb2L
            have hcomb : lorenzBranchG wa wb (ellPhiTilde sp) τ β α ≤
                max (max (planeL τ wa wb (qToReal st.b0) (qToReal st.b1) (qToReal rc.aLo) p1L ga1L gb1L p2L ga2L gb2L (qToReal st.b0) (qToReal rc.aLo))
                         (planeL τ wa wb (qToReal st.b0) (qToReal st.b1) (qToReal rc.aLo) p1L ga1L gb1L p2L ga2L gb2L (qToReal st.b1) (qToReal rc.aLo)))
                    (max (planeL τ wa wb (qToReal st.b0) (qToReal st.b1) (qToReal rc.aLo) p1L ga1L gb1L p2L ga2L gb2L (qToReal st.b0) (qToReal rc.aHi))
                         (planeL τ wa wb (qToReal st.b0) (qToReal st.b1) (qToReal rc.aLo) p1L ga1L gb1L p2L ga2L gb2L (qToReal st.b1) (qToReal rc.aHi))) := by
              set cL0 := planeL τ wa wb (qToReal st.b0) (qToReal st.b1) (qToReal rc.aLo) p1L ga1L gb1L p2L ga2L gb2L (qToReal st.b0) (qToReal rc.aLo) -
                planeSlopeP wa wb ga1L ga2L * qToReal st.b0 - planeSlopeQ τ wa wb gb1L gb2L * qToReal rc.aLo
              have hLeq : ∀ b a, planeL τ wa wb (qToReal st.b0) (qToReal st.b1) (qToReal rc.aLo) p1L ga1L gb1L p2L ga2L gb2L b a =
                  cL0 + planeSlopeP wa wb ga1L ga2L * b + planeSlopeQ τ wa wb gb1L gb2L * a := fun b a => by
                rw [planeL_eq_affine]; dsimp [cL0]; ring
              refine (hL_le β hβ α hα).trans ?_
              simp_rw [hLeq]
              exact affine_le_max4_corners _ _ _ (qToReal st.b0) (qToReal st.b1) (qToReal rc.aLo) (qToReal rc.aHi) β α hβ hα
            have hc := Bmem48_evalPlaneLCorners48 homt hwa hwb hhdb hdaw (Bmem48_qToB48 rc.aLo) (Bmem48_qToB48 rc.aHi)
              mP1 mGa1 mGb1 mP2 mGa2 mGb2
            have h00 := B48.le_sound hchk.1.1.1 hc.1 hmB
            have h10 := B48.le_sound hchk.1.1.2 hc.2.1 hmB
            have h01 := B48.le_sound hchk.1.2 hc.2.2.1 hmB
            have h11 := B48.le_sound hchk.2 hc.2.2.2 hmB
            exact hcomb.trans (max_le (max_le h00 h10) (max_le h01 h11))
    | comb lamQ w1L w2L w1H w2H =>
      rw [hrule] at hchk; dsimp only at hchk
      cases hlam_ok : (qPairInClosed01 lamQ && qPairInOpen01 rc.aLo && qPairInOpen01 rc.aHi) with
      | false => simp [hlam_ok] at hchk
      | true =>
        rw [hlam_ok] at hchk; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
        simp only [Bool.and_eq_true] at hlam_ok
        have hlam_Icc : qToReal lamQ ∈ Icc (0 : ℝ) 1 := (qPairInClosed01_sound hlam_ok.1.1).2
        cases he1L : evalEllCorner48 ctx mp0 rc.aLo st.iMp0 rc.iLo w1L with
        | none => simp [he1L] at hchk
        | some c1L =>
          cases he2L : evalEllCorner48 ctx mm0 rc.aLo st.iMm0 rc.iLo w2L with
          | none => simp [he1L, he2L] at hchk
          | some c2L =>
            cases he1H : evalEllCorner48 ctx mp1 rc.aHi st.iMp1 rc.iHi w1H with
            | none => simp [he1L, he2L, he1H] at hchk
            | some c1H =>
              cases he2H : evalEllCorner48 ctx mm1 rc.aHi st.iMm1 rc.iHi w2H with
              | none => simp [he1L, he2L, he1H, he2H] at hchk
              | some c2H =>
                rw [he1L, he2L, he1H, he2H] at hchk; dsimp only at hchk
                simp only [Bool.and_eq_true] at hchk
                obtain ⟨p1L, ga1L, gb1L, _, _, hp1L, hga1L, hgb1L, _, _, mP1L, mGa1L, mGb1L, _, _⟩ :=
                  evalEllCorner48_sound hctx hmp0_den hal_den he1L
                obtain ⟨p2L, ga2L, gb2L, _, _, hp2L, hga2L, hgb2L, _, _, mP2L, mGa2L, mGb2L, _, _⟩ :=
                  evalEllCorner48_sound hctx hmm0_den hal_den he2L
                obtain ⟨p1H, _, _, ga1H, gb1H, hp1H, _, _, hga1H, hgb1H, mP1H, _, _, mGa1H, mGb1H⟩ :=
                  evalEllCorner48_sound hctx hmp1_den hah_den he1H
                obtain ⟨p2H, _, _, ga2H, gb2H, hp2H, _, _, hga2H, hgb2H, mP2H, _, _, mGa2H, mGb2H⟩ :=
                  evalEllCorner48_sound hctx hmm1_den hah_den he2H
                rw [hmp0_r] at hp1L hga1L hgb1L
                rw [hmm0_r] at hp2L hga2L hgb2L
                rw [hmp1_r] at hp1H hga1H hgb1H
                rw [hmm1_r] at hp2H hga2H hgb2H
                have hpl1 := ellPiece_lorenz_hyps hctx.hsp hctx.hhess w1L.useSb
                have hpl2 := ellPiece_lorenz_hyps hctx.hsp hctx.hhess w2L.useSb
                have hph1 := ellPiece_lorenz_hyps hctx.hsp hctx.hhess w1H.useSb
                have hph2 := ellPiece_lorenz_hyps hctx.hsp hctx.hhess w2H.useSb
                have hL_le : ∀ b ∈ Icc (qToReal st.b0) (qToReal st.b1), ∀ a ∈ Icc (qToReal rc.aLo) (qToReal rc.aHi),
                    lorenzBranchG wa wb (ellPhiTilde sp) τ b a ≤
                      planeL τ wa wb (qToReal st.b0) (qToReal st.b1) (qToReal rc.aLo) p1L ga1L gb1L p2L ga2L gb2L b a :=
                  fun b hb a ha => lorenzBranchG_le_planeL
                    (fun u _ v _ => ellPiece_le_ellPhiTilde sp w1L.useSb u v)
                    (fun u _ v _ => ellPiece_le_ellPhiTilde sp w2L.useSb u v)
                    hpl1.1 hpl1.2.1 hpl1.2.2 hpl2.1 hpl2.2.1 hpl2.2.2 hwa0 hwb0 hb0_m11 hb1_m11 hal_Icc hah_Icc hb ha
                    hp1L hga1L hgb1L hp2L hga2L hgb2L
                have hH_le : ∀ b ∈ Icc (qToReal st.b0) (qToReal st.b1), ∀ a ∈ Icc (qToReal rc.aLo) (qToReal rc.aHi),
                    lorenzBranchG wa wb (ellPhiTilde sp) τ b a ≤
                      planeH τ wa wb (qToReal st.b0) (qToReal st.b1) (qToReal rc.aHi) p1H ga1H gb1H p2H ga2H gb2H b a :=
                  fun b hb a ha => lorenzBranchG_le_planeH
                    (fun u _ v _ => ellPiece_le_ellPhiTilde sp w1H.useSb u v)
                    (fun u _ v _ => ellPiece_le_ellPhiTilde sp w2H.useSb u v)
                    hph1.1 hph1.2.1 hph1.2.2 hph2.1 hph2.2.1 hph2.2.2 hwa0 hwb0 hb0_m11 hb1_m11 hal_Icc hah_Icc hb ha
                    hp1H hga1H hgb1H hp2H hga2H hgb2H
                have hcomb := planeLH_convexComb_le_max4 hlam_Icc hL_le hH_le hβ hα
                have hcL := Bmem48_evalPlaneLCorners48 homt hwa hwb hhdb hdaw (Bmem48_qToB48 rc.aLo) (Bmem48_qToB48 rc.aHi)
                  mP1L mGa1L mGb1L mP2L mGa2L mGb2L
                have hcH := Bmem48_evalPlaneHCorners48 homt hwa hwb hhdb hdaw (Bmem48_qToB48 rc.aLo) (Bmem48_qToB48 rc.aHi)
                  mP1H mGa1H mGb1H mP2H mGa2H mGb2H
                have hlamB := Bmem48_qToB48 lamQ
                have homlB := Bmem48_sub Bmem48_one hlamB
                have h00 := B48.le_sound hchk.1.1.1 (Bmem48_add (Bmem48_mul homlB hcL.1) (Bmem48_mul hlamB hcH.1)) hmB
                have h10 := B48.le_sound hchk.1.1.2 (Bmem48_add (Bmem48_mul homlB hcL.2.1) (Bmem48_mul hlamB hcH.2.1)) hmB
                have h01 := B48.le_sound hchk.1.2 (Bmem48_add (Bmem48_mul homlB hcL.2.2.1) (Bmem48_mul hlamB hcH.2.2.1)) hmB
                have h11 := B48.le_sound hchk.2 (Bmem48_add (Bmem48_mul homlB hcL.2.2.2) (Bmem48_mul hlamB hcH.2.2.2)) hmB
                exact hcomb.trans (max_le (max_le h00 h10) (max_le h01 h11))

private lemma checkUb1RectsCover_sound_strict {ctx : EllLorCtx48} {sp : EllSpec}
    (hctx : EllLorCtx48Valid ctx sp)
    {omtHalfB waB wbB mB hdbB : B48} {τ wa wb M : ℝ}
    (hwa0 : 0 ≤ wa) (hwb0 : 0 ≤ wb)
    (homt : Bmem48 omtHalfB ((1 - τ) / 2)) (hwa : Bmem48 waB wa) (hwb : Bmem48 wbB wb) (hmB : Bmem48 mB M)
    {st : Ub1Strip} (hb0_den : 0 < st.b0.2) (hb1_den : 0 < st.b1.2)
    (hb0_nn : 0 ≤ qToReal st.b0) (hb01 : qToReal st.b0 ≤ qToReal st.b1) (hb1_lt : qToReal st.b1 < 1)
    (hhdb : Bmem48 hdbB ((qToReal st.b1 - qToReal st.b0) / 2)) :
    ∀ (rects : List Ub1Rect) (cur : QPair),
      checkUb1RectsCover ctx omtHalfB waB wbB mB hdbB
        (qHalf (qAdd (1, 1) st.b0)) (qHalf (qAdd (1, 1) st.b1))
        (qHalf (qSub (1, 1) st.b1)) (qHalf (qSub (1, 1) st.b0)) st cur rects = true →
      ∀ β ∈ Icc (qToReal st.b0) (qToReal st.b1), ∀ α,
        ((rects ≠ [] ∧ qToReal cur ≤ α) ∨ qToReal cur < α) → α ≤ 1 →
        lorenzBranchG wa wb (ellPhiTilde sp) τ β α ≤ M
  | [], cur, hchk, _, _, α, hlo, hhi => by
    rcases hlo with ⟨hne, _⟩ | hlt
    · exact False.elim (hne rfl)
    · have h1 : 1 ≤ qToReal cur := by
        have := qPairLe_sound hchk; rwa [show qToReal (1, 1) = 1 by unfold qToReal; norm_num] at this
      linarith
  | rc :: rest, cur, hchk, β, hβ, α, hlo, hhi => by
    unfold checkUb1RectsCover at hchk; simp only [Bool.and_eq_true] at hchk
    have hcur_le : qToReal cur ≤ α := by rcases hlo with ⟨_, h⟩ | h <;> linarith
    have hal_le : qToReal rc.aLo ≤ qToReal cur := qPairLe_sound hchk.1.1
    rcases le_or_gt α (qToReal rc.aHi) with hle | hlt
    · exact checkUb1Rect_sound hctx hwa0 hwb0 homt hwa hwb hmB hb0_den hb1_den hb0_nn hb01 hb1_lt hhdb
        hchk.1.2 hβ ⟨le_trans hal_le hcur_le, hle⟩
    · exact checkUb1RectsCover_sound_strict hctx hwa0 hwb0 homt hwa hwb hmB hb0_den hb1_den hb0_nn hb01 hb1_lt hhdb
        rest rc.aHi hchk.2 β hβ α (Or.inr hlt) hhi

private lemma checkUb1Strip_sound {ctx : EllLorCtx48} {sp : EllSpec}
    (hctx : EllLorCtx48Valid ctx sp)
    {omtHalfB waB wbB mB : B48} {τ wa wb M : ℝ}
    (hwa0 : 0 ≤ wa) (hwb0 : 0 ≤ wb)
    (homt : Bmem48 omtHalfB ((1 - τ) / 2)) (hwa : Bmem48 waB wa) (hwb : Bmem48 wbB wb) (hmB : Bmem48 mB M)
    {st : Ub1Strip} (hchk : checkUb1Strip ctx omtHalfB waB wbB mB st = true) :
    ∀ β ∈ Icc (qToReal st.b0) (qToReal st.b1), U_branch wa wb (ellPhiTilde sp) τ β ≤ M := by
  unfold checkUb1Strip at hchk
  split_ifs at hchk with hdom
  simp only [Bool.not_eq_true'] at hdom
  have hdom' : (YuQ9.Ell.qLe (0, 1) st.b0 && YuQ9.Ell.qLe st.b0 st.b1 && YuQ9.Ell.qLt st.b1 (1, 1)) = true := by
    cases h : (YuQ9.Ell.qLe (0, 1) st.b0 && YuQ9.Ell.qLe st.b0 st.b1 && YuQ9.Ell.qLt st.b1 (1, 1)) <;> simp_all
  simp only [Bool.and_eq_true] at hdom'
  have hb0_den := qPair_den_pos_of_qLe_right hdom'.1.1
  have hb1_den := qPair_den_pos_of_qLe_right hdom'.1.2
  have hb0_nn : 0 ≤ qToReal st.b0 := by
    have := qPairLe_sound hdom'.1.1; rwa [show qToReal (0, 1) = 0 by unfold qToReal; norm_num] at this
  have hb01 : qToReal st.b0 ≤ qToReal st.b1 := qPairLe_sound hdom'.1.2
  have hb1_lt : qToReal st.b1 < 1 := by
    have := qLt_sound hdom'.2; rwa [show qToReal (1, 1) = 1 by unfold qToReal; norm_num] at this
  have hhdb : Bmem48 (B48.scalePow2 (B48.sub (qToB48 st.b1) (qToB48 st.b0)) (-1)) ((qToReal st.b1 - qToReal st.b0) / 2) := by
    have h := Bmem48_scalePow2 (Bmem48_sub (Bmem48_qToB48 st.b1) (Bmem48_qToB48 st.b0)) (-1)
    rwa [show (qToReal st.b1 - qToReal st.b0) * (2 : ℝ) ^ (-1 : ℤ) = (qToReal st.b1 - qToReal st.b0) / 2 by norm_num; ring] at h
  have hne : st.rects ≠ [] := by
    intro hemp; rw [hemp] at hchk; unfold checkUb1RectsCover at hchk
    have := qPairLe_sound hchk; unfold qToReal at this; norm_num at this
  intro β hβ
  unfold U_branch
  refine csSup_le ⟨_, ⟨(0 : ℝ), ⟨le_rfl, zero_le_one⟩, rfl⟩⟩ ?_
  rintro _ ⟨α, hα, rfl⟩
  exact checkUb1RectsCover_sound_strict hctx hwa0 hwb0 homt hwa hwb hmB hb0_den hb1_den hb0_nn hb01 hb1_lt hhdb
    st.rects (0, 1) hchk β hβ α (Or.inl ⟨hne, by simpa [qToReal] using hα.1⟩) hα.2

private lemma checkUb1Branch_sound_strict {ctx : EllLorCtx48} {sp : EllSpec}
    (hctx : EllLorCtx48Valid ctx sp)
    {omtHalfB waB wbB mB : B48} {τ wa wb M : ℝ}
    (hwa0 : 0 ≤ wa) (hwb0 : 0 ≤ wb)
    (homt : Bmem48 omtHalfB ((1 - τ) / 2)) (hwa : Bmem48 waB wa) (hwb : Bmem48 wbB wb) (hmB : Bmem48 mB M)
    (bHi : QPair) :
    ∀ (strips : List Ub1Strip) (cur : QPair),
      checkUb1Branch ctx omtHalfB waB wbB mB bHi cur strips = true →
      ∀ β, ((strips ≠ [] ∧ qToReal cur ≤ β) ∨ qToReal cur < β) → β ≤ qToReal bHi →
        U_branch wa wb (ellPhiTilde sp) τ β ≤ M
  | [], cur, hchk, β, hlo, hhi => by
    rcases hlo with ⟨hne, _⟩ | hlt
    · exact False.elim (hne rfl)
    · have h1 : qToReal bHi ≤ qToReal cur := qPairLe_sound hchk
      linarith
  | st :: rest, cur, hchk, β, hlo, hhi => by
    unfold checkUb1Branch at hchk; simp only [Bool.and_eq_true] at hchk
    have hcur_le : qToReal cur ≤ β := by rcases hlo with ⟨_, h⟩ | h <;> linarith
    have hb0_le : qToReal st.b0 ≤ qToReal cur := qPairLe_sound hchk.1.1
    rcases le_or_gt β (qToReal st.b1) with hle | hlt
    · exact checkUb1Strip_sound hctx hwa0 hwb0 homt hwa hwb hmB hchk.1.2 β ⟨le_trans hb0_le hcur_le, hle⟩
    · exact checkUb1Branch_sound_strict hctx hwa0 hwb0 homt hwa hwb hmB bHi rest st.b1 hchk.2 β (Or.inr hlt) hhi

/-- Lift one verified `EllUb1Cert` into `Ub1SummaryValid` (parameterized on `TwoPointValid sp.r (ellPhiTilde sp)`!). -/
theorem ub1SummaryValid_of_checkEllUb1Cert {spQ : EllSpecQ} {ctx : EllLorCtx48} {c : EllUb1Cert}
    (hctx : EllLorCtx48Valid ctx (ellSpecQToReal spQ))
    (hTwoPt : TwoPointValid (ellSpecQToReal spQ).r (ellPhiTilde (ellSpecQToReal spQ)))
    (hchk : checkEllUb1Cert ctx c = true) :
    Ub1SummaryValid (ellUb1CertToSummary spQ.r c) := by
  set sp := ellSpecQToReal spQ
  have hr0 : 0 ≤ sp.r := hctx.hsp.r_pos.le
  have hr1 : sp.r ≤ 1 := (lt_trans hctx.hsp.r_lt_r0 (lt_trans hctx.hsp.r0_lt_r1 hctx.hsp.r1_lt_one)).le
  have hr_abs : |sp.r| ≤ 1 := abs_le.mpr ⟨by linarith, hr1⟩
  unfold checkEllUb1Cert at hchk
  split_ifs at hchk with hdom
  simp only [Bool.not_eq_true'] at hdom
  have hdom' : (YuQ9.Ell.qLe (0, 1) c.bLo && YuQ9.Ell.qLe c.bLo c.bHi && YuQ9.Ell.qLt c.bHi (1, 1) &&
      decide (0 < c.tau.2) && decide (0 < c.uBound.2) &&
      decide (0 < c.m1.2) && decide (0 < c.m2.2) &&
      YuQ9.Ell.qLe (qAdd c.m1 c.m2) c.uBound &&
      !c.branch1.isEmpty && !c.branch2.isEmpty) = true := by
    cases h : (YuQ9.Ell.qLe (0, 1) c.bLo && YuQ9.Ell.qLe c.bLo c.bHi && YuQ9.Ell.qLt c.bHi (1, 1) &&
      decide (0 < c.tau.2) && decide (0 < c.uBound.2) &&
      decide (0 < c.m1.2) && decide (0 < c.m2.2) &&
      YuQ9.Ell.qLe (qAdd c.m1 c.m2) c.uBound &&
      !c.branch1.isEmpty && !c.branch2.isEmpty) <;> simp_all
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hdom' hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hb0_q, hb01_q⟩, hb1_q⟩, htau_den⟩, hu_den⟩, hm1_den⟩, hm2_den⟩, hsum_q⟩, hne1_b⟩, hne2_b⟩ := hdom'
  have hb0_nn : 0 ≤ qToReal c.bLo := by
    have := qPairLe_sound hb0_q; rwa [show qToReal (0, 1) = 0 by unfold qToReal; norm_num] at this
  have hb01 : qToReal c.bLo ≤ qToReal c.bHi := qPairLe_sound hb01_q
  have hb1_lt : qToReal c.bHi < 1 := by
    have := qLt_sound hb1_q; rwa [show qToReal (1, 1) = 1 by unfold qToReal; norm_num] at this
  have hsum : qToReal c.m1 + qToReal c.m2 ≤ qToReal c.uBound := by
    have := qPairLe_sound hsum_q; rwa [qAdd_toReal hm1_den hm2_den] at this
  have hne1 : c.branch1 ≠ [] := fun h => by simp [h] at hne1_b
  have hne2 : c.branch2 ≠ [] := fun h => by simp [h] at hne2_b
  have homt : Bmem48 (B48.scalePow2 (B48.sub B48.one (qToB48 c.tau)) (-1)) ((1 - qToReal c.tau) / 2) := by
    have h := Bmem48_scalePow2 (Bmem48_sub Bmem48_one (Bmem48_qToB48 c.tau)) (-1)
    rwa [show (1 - qToReal c.tau) * (2 : ℝ) ^ (-1 : ℤ) = (1 - qToReal c.tau) / 2 by norm_num; ring] at h
  have hM1 : ∀ β ∈ Icc (qToReal c.bLo) (qToReal c.bHi),
      U_branch ((1 - sp.r) / 4) ((1 + sp.r) / 4) (ellPhiTilde sp) (qToReal c.tau) β ≤ qToReal c.m1 :=
    fun β hβ => checkUb1Branch_sound_strict hctx (by linarith) (by linarith) homt hctx.hwM hctx.hwP
      (Bmem48_qToB48 c.m1) c.bHi c.branch1 c.bLo hchk.1 β (Or.inl ⟨hne1, hβ.1⟩) hβ.2
  have hM2 : ∀ β ∈ Icc (qToReal c.bLo) (qToReal c.bHi),
      U_branch ((1 + sp.r) / 4) ((1 - sp.r) / 4) (ellPhiTilde sp) (qToReal c.tau) β ≤ qToReal c.m2 :=
    fun β hβ => checkUb1Branch_sound_strict hctx (by linarith) (by linarith) homt hctx.hwP hctx.hwM
      (Bmem48_qToB48 c.m2) c.bHi c.branch2 c.bLo hchk.2 β (Or.inl ⟨hne2, hβ.1⟩) hβ.2
  refine ⟨hr0, hr1, hb0_nn, hb01, hb1_lt.le, qValid_qPairToQVal hu_den, ellPhiTilde sp, hTwoPt, ?_⟩
  intro β hβ
  have hsub : Icc (qToReal c.bLo) (qToReal c.bHi) ⊆ Icc (-1 : ℝ) 1 := fun x hx =>
    ⟨by linarith [hb0_nn, hx.1], by linarith [hb1_lt, hx.2]⟩
  exact (U_b1_le_of_branch_bounds hr_abs hTwoPt hsub hM1 hM2 hβ).trans hsum

/-- Lift a verified pure-kernel `checkEllUb1Shard` shard directly into `Ub1SummaryValid`. -/
theorem ub1SummariesValid_of_checkEllUb1Shard {spQ : EllSpecQ} {th0B thSbB : B48} {nR0 nSb : Nat}
    {ppfTbl : Array (QPair × B48)} {certs : List EllUb1Cert}
    (hsp : EllSpecValid (ellSpecQToReal spQ))
    (hhess : EllGlobalHessPos (ellSpecQToReal spQ))
    (hTwoPt : TwoPointValid (ellSpecQToReal spQ).r (ellPhiTilde (ellSpecQToReal spQ)))
    (hchk : checkEllUb1Shard spQ th0B thSbB nR0 nSb ppfTbl certs = true) :
    ∀ s ∈ certs.map (ellUb1CertToSummary spQ.r), Ub1SummaryValid s := by
  unfold checkEllUb1Shard at hchk
  split_ifs at hchk with hhdr
  simp only [Bool.not_eq_true'] at hhdr
  have hhdr' : checkEllLorCtx48Header spQ th0B thSbB ppfTbl = true := by
    cases h : checkEllLorCtx48Header spQ th0B thSbB ppfTbl <;> simp_all
  have hctx := mkEllLorCtx48_valid (nR0 := nR0) (nSb := nSb) hsp hhess hhdr'
  intro s hs
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hs
  exact ub1SummaryValid_of_checkEllUb1Cert hctx hTwoPt (List.all_eq_true.mp hchk c hc)

/-! ## 6. Bridge `Ub1SummaryValid` → `LorenzBoundValid` & O(log N) Binary Search Soundness -/

private lemma boxDomOk_sound' {rHi bLo bHi : QInt} (h : boxDomOk rHi bLo bHi = true) :
    0 ≤ rHi.toReal ∧ 0 ≤ bLo.toReal ∧ bLo.toReal ≤ bHi.toReal ∧ bHi.toReal ≤ 1 := by
  unfold boxDomOk at h
  obtain ⟨hr, h⟩ := (YuQ9.Cert.band_eq_true _ _).mp h
  obtain ⟨hb0, h⟩ := (YuQ9.Cert.band_eq_true _ _).mp h
  obtain ⟨hble, hb1⟩ := (YuQ9.Cert.band_eq_true _ _).mp h
  have h0 : evalQVal ⟨0, 1⟩ = 0 := by simp [evalQVal]
  have h1 : evalQVal ⟨1, 1⟩ = 1 := by simp [evalQVal]
  refine ⟨(qNonneg_sound hr).2,
    by simpa [h0, qIntToQVal, evalQVal, QInt.toReal] using (qLe_sound hb0).2.2,
    by simpa [qIntToQVal, evalQVal, QInt.toReal] using (qLe_sound hble).2.2,
    by simpa [h1, qIntToQVal, evalQVal, QInt.toReal] using (qLe_sound hb1).2.2⟩

/-- Lift `Ub1SummaryValid` into `LorenzBoundValid` on `.f`-channel cuts via `lorenz_f_channel_four_hinge`. -/
theorem lorenzBoundValid_of_Ub1Summary {rHi bLo bHi : QInt} {u : LorenzCutUse} {s : Ub1Summary}
    (hs : Ub1SummaryValid s)
    (hdom : boxDomOk rHi bLo bHi = true)
    (hcov : summaryCoversUb1 rHi bLo bHi u s = true) :
    0 ≤ ratReal u.w ∧
    LorenzBoundValid rHi.toReal bLo.toReal bHi.toReal u.ch (ratReal u.tau) (evalQVal s.uBound) := by
  obtain ⟨hrA0, hrA1, _, _, _, _, Φ, hΦ, hUb1⟩ := hs
  obtain ⟨_, _, _, _⟩ := boxDomOk_sound' hdom
  cases hch : u.ch with
  | b | oneSubB | u | v => simp [summaryCoversUb1, hch] at hcov
  | f =>
    unfold summaryCoversUb1 at hcov; rw [hch] at hcov
    obtain ⟨hrle, hcov⟩ := (YuQ9.Cert.band_eq_true _ _).mp hcov
    obtain ⟨hblle, hcov⟩ := (YuQ9.Cert.band_eq_true _ _).mp hcov
    obtain ⟨hbhle, hcov⟩ := (YuQ9.Cert.band_eq_true _ _).mp hcov
    obtain ⟨htaueq, hcov⟩ := (YuQ9.Cert.band_eq_true _ _).mp hcov
    obtain ⟨hwnn, _⟩ := (YuQ9.Cert.band_eq_true _ _).mp hcov
    have hrHi_le : rHi.toReal ≤ evalQVal s.rAnc := by
      simpa [qIntToQVal, evalQVal, QInt.toReal] using (qLe_sound hrle).2.2
    have hbLo_le : evalQVal s.bLo ≤ bLo.toReal := by
      simpa [qIntToQVal, evalQVal, QInt.toReal] using (qLe_sound hblle).2.2
    have hbHi_le : bHi.toReal ≤ evalQVal s.bHi := by
      simpa [qIntToQVal, evalQVal, QInt.toReal] using (qLe_sound hbhle).2.2
    have htau_eq : ratReal u.tau = evalQVal s.tau := by
      simpa [rpToQVal, evalQVal, ratReal] using (qEq_sound htaueq).2.2
    have hw0 : 0 ≤ ratReal u.w := by simpa [rpToQVal, evalQVal, ratReal] using (qNonneg_sound hwnn).2
    refine ⟨hw0, ?_⟩
    intro ι _ _ S r hr0 hrr0 hSβLo hSβHi
    have hd0 : ∀ z, 0 ≤ S.d z := fun z => by
      rcases S.hd_vals z with h | h
      · rw [h]
      · rw [h]; norm_num
    have hcd : ∀ z, |S.c z| + S.d z ≤ 1 := fun z => by
      have h1 := S.hcd z
      rcases S.hc_vals z with hc | hc | hc
      · rw [hc] at h1 ⊢; norm_num at h1 ⊢; linarith
      · rw [hc] at h1 ⊢; norm_num at h1 ⊢; linarith
      · rw [hc] at h1 ⊢; norm_num at h1 ⊢; linarith
    have hbase := lorenz_f_channel_four_hinge hr0 hrr0 hrHi_le hrA1 hΦ hcd hd0 S.hc_bal (evalQVal s.tau)
    have hβ_mem : S.β ∈ Icc (evalQVal s.bLo) (evalQVal s.bHi) := ⟨le_trans hbLo_le hSβLo, le_trans hSβHi hbHi_le⟩
    have hrew : (fun z => lorenzChanHingeReal rHi.toReal .f (evalQVal s.tau) (S.a r z) (S.b r z)) =
        fun z => (max ((1 + T r S.c z + rHi.toReal * T r S.d z) / 2 - evalQVal s.tau) 0 +
                  max (1 - (1 + T r S.c z + rHi.toReal * T r S.d z) / 2 - evalQVal s.tau) 0 +
                  max ((1 + T r S.c z - rHi.toReal * T r S.d z) / 2 - evalQVal s.tau) 0 +
                  max (1 - (1 + T r S.c z - rHi.toReal * T r S.d z) / 2 - evalQVal s.tau) 0) / 4 := by
      funext z; simp only [lorenzChanHingeReal, YuQ9.Base97.SectionLaw.a, YuQ9.Base97.SectionLaw.b, max_comm]
      have h1 : 1 - (1 + T r S.c z + rHi.toReal * T r S.d z) / 2 = (1 - T r S.c z - rHi.toReal * T r S.d z) / 2 := by ring
      have h2 : 1 - (1 + T r S.c z - rHi.toReal * T r S.d z) / 2 = (1 - T r S.c z + rHi.toReal * T r S.d z) / 2 := by ring
      rw [h1, h2]; ring
    rw [htau_eq, hrew]
    exact hbase.trans ((min_le_right _ _).trans (hUb1 S.β hβ_mem))

private lemma bsearchMatchAux_sound {α : Type} (arr : Array α) (cmp : α → Int) (pred : α → Bool) :
    ∀ fuel lo hi x, bsearchMatchAux arr cmp pred fuel lo hi = some x →
      x ∈ arr.toList ∧ pred x = true
  | 0, _, _, _, h => by simp [bsearchMatchAux] at h
  | fuel + 1, lo, hi, x, h => by
    unfold bsearchMatchAux at h; dsimp only at h
    split_ifs at h with hle hlt hpred hlt0 hgt0
    · injection h with hx; subst hx
      exact ⟨Array.getElem_mem_toList hlt, hpred⟩
    · exact bsearchMatchAux_sound arr cmp pred fuel lo (lo + (hi - lo) / 2) x h
    · exact bsearchMatchAux_sound arr cmp pred fuel (lo + (hi - lo) / 2 + 1) hi x h
    · cases hL : bsearchMatchAux arr cmp pred fuel lo (lo + (hi - lo) / 2) with
      | some y =>
        rw [hL] at h; injection h with hy; subst hy
        exact bsearchMatchAux_sound arr cmp pred fuel lo (lo + (hi - lo) / 2) y hL
      | none =>
        rw [hL] at h
        exact bsearchMatchAux_sound arr cmp pred fuel (lo + (hi - lo) / 2 + 1) hi x h

private lemma bsearchMatch_sound {α : Type} {arr : Array α} {cmp : α → Int} {pred : α → Bool} {x : α}
    (h : bsearchMatch arr cmp pred = some x) :
    x ∈ arr.toList ∧ pred x = true :=
  bsearchMatchAux_sound arr cmp pred 32 0 arr.size x h

private lemma checkLeafLorenzFull_sound {u1ds : Array U1DSummary} {ub1s : Array Ub1Summary}
    (h1 : ∀ s ∈ u1ds.toList, U1DSummaryValid s)
    (hB : ∀ s ∈ ub1s.toList, Ub1SummaryValid s)
    {lf : CertLeafData} (hchk : checkLeafLorenzFull u1ds ub1s lf = true) :
    ∀ u ∈ lf.lorenz, LorenzCutValid lf.box.rHi.toReal lf.box.bLo.toReal lf.box.bHi.toReal u := by
  unfold checkLeafLorenzFull at hchk
  split_ifs at hchk with hemp
  · intro u hu; exact False.elim ((List.isEmpty_iff.mp hemp ▸ hu) |> List.not_mem_nil)
  · obtain ⟨hdom, hall⟩ := (YuQ9.Cert.band_eq_true _ _).mp hchk
    intro u hu
    have hcut := List.all_eq_true.mp hall u hu
    unfold checkCutLorenzFull at hcut; dsimp only at hcut
    cases hb1 : bsearchMatch u1ds
        (cmpU1DKey (rpToQVal u.tau) (LorenzAdapter.channelMuQ u.ch lf.box.bLo lf.box.bHi))
        (fun s => YuQ9.Cert.band (LorenzAdapter.summaryCoversCut lf.box.rHi lf.box.bLo lf.box.bHi u s)
          (qLe s.uBound (rpToQVal u.rhs))) with
    | some s =>
      obtain ⟨hmem, hpred⟩ := bsearchMatch_sound hb1
      obtain ⟨hcov, hle⟩ := (YuQ9.Cert.band_eq_true _ _).mp hpred
      obtain ⟨hw0, _, _, hbd⟩ := lorenzBoundValid_of_U1DSummary (h1 s hmem) hdom hcov
      have hsu : evalQVal s.uBound ≤ ratReal u.rhs := by
        simpa [rpToQVal, evalQVal, ratReal] using (qLe_sound hle).2.2
      intro ι _ _
      exact lorenzCutValid_of_bound hw0 (by intro ι' _ _ S r hr0 hrr0 hβ0 hβ1; exact (hbd S r hr0 hrr0 hβ0 hβ1).trans hsu) (ι := ι)
    | none =>
      rw [hb1] at hcut
      cases hch : u.ch with
      | b | oneSubB | u | v => simp [hch] at hcut
      | f =>
        simp only [hch] at hcut
        cases hbb : bsearchMatch ub1s
            (cmpUb1Key (rpToQVal u.tau) (qIntToQVal lf.box.bLo) (qIntToQVal lf.box.bHi))
            (fun s => YuQ9.Cert.band (summaryCoversUb1 lf.box.rHi lf.box.bLo lf.box.bHi u s)
              (qLe s.uBound (rpToQVal u.rhs))) with
        | none => simp [hbb] at hcut
        | some s =>
          obtain ⟨hmem, hpred⟩ := bsearchMatch_sound hbb
          obtain ⟨hcov, hle⟩ := (YuQ9.Cert.band_eq_true _ _).mp hpred
          obtain ⟨hw0, hbd⟩ := lorenzBoundValid_of_Ub1Summary (hB s hmem) hdom hcov
          have hsu : evalQVal s.uBound ≤ ratReal u.rhs := by
            simpa [rpToQVal, evalQVal, ratReal] using (qLe_sound hle).2.2
          intro ι _ _
          exact lorenzCutValid_of_bound hw0 (by intro ι' _ _ S r hr0 hrr0 hβ0 hβ1; exact (hbd S r hr0 hrr0 hβ0 hβ1).trans hsu) (ι := ι)

/-- Discharge `StdLorenzHyp` across all standard shards of a slab (`0.0` slack!). -/
theorem checkShardsLorenzFull_sound {u1ds : Array U1DSummary} {ub1s : Array Ub1Summary}
    (h1 : ∀ s ∈ u1ds.toList, U1DSummaryValid s)
    (hB : ∀ s ∈ ub1s.toList, Ub1SummaryValid s)
    {shs : List (List CertLeafData)}
    (hchk : checkShardsLorenzFull u1ds ub1s shs = true) :
    ∀ sh ∈ shs, ∀ lf ∈ sh, ∀ u ∈ lf.lorenz,
      LorenzCutValid lf.box.rHi.toReal lf.box.bLo.toReal lf.box.bHi.toReal u := by
  intro sh hsh lf hlf
  exact checkLeafLorenzFull_sound h1 hB
    (List.all_eq_true.mp (List.all_eq_true.mp hchk sh hsh) lf hlf)

/-- Discharge `SmoothLorenzHyp` across all smooth shards of a slab (`0.0` slack!). -/
theorem checkSmoothShardsLorenzFull_sound {u1ds : Array U1DSummary} {ub1s : Array Ub1Summary}
    (h1 : ∀ s ∈ u1ds.toList, U1DSummaryValid s)
    (hB : ∀ s ∈ ub1s.toList, Ub1SummaryValid s)
    {shs : List (List SmoothLeafData)}
    (hchk : checkSmoothShardsLorenzFull u1ds ub1s shs = true) :
    ∀ sh ∈ shs, ∀ lf ∈ sh, ∀ u ∈ lf.base.lorenz,
      LorenzCutValid lf.base.box.rHi.toReal lf.base.box.bLo.toReal lf.base.box.bHi.toReal u := by
  intro sh hsh lf hlf
  exact checkLeafLorenzFull_sound h1 hB
    (List.all_eq_true.mp (List.all_eq_true.mp hchk sh hsh) lf hlf)

end YuQ9.Interior.EllAnchor
