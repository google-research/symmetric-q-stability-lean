/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/
import YuQ9.Ell.EllTwoPtPlackett

/-!
# `YuQ9.Ell.EllTwoPtRules`: Soundness of Rules 1–3 (`pruned`, `sb`, `coneCS`) and 2D Chain Rule

Part 1 of the formal soundness proof for `YuQ9.Ell.EllTwoPtEval`:
1. `B.*_ok` extraction helpers, `absMax` / endpoint helpers, and piecewise-linear `max 0` slope.
2. Generic 2D chain rule `hasDerivAt_comp₂_of_partials` instantiated for `ellF`, `ellFa`, `ellFb`,
   `gaussLambda (-γ)`, and `ellRho`, plus boundary-aware `evalCGradBoxQ_edge` / `evalLsbGradBoxQ_edge`.
3. `EllCtxValid`, `checkEllCtxHeader_sound`, `mkEllCtx_valid`, and canonical `twoPtOp` weights.
4. **Rule 1 (`pruned`)**: `propBox2D_sound`, `propBox4D_sound`, `Box4Q.isEmpty_sound`.
5. **Rule 2 (`sbFast`, `sbMono`, `sbMVT`)**: `checkSBFast_sound`, `checkSBMono_sound`,
   `checkSBMVT_sound`, and Sheppard–Borell discharge `twoPtOp_ellPhiTilde_nonneg_of_sb_dom`.
6. **Rule 3 (`coneCS`, `collarCone`)**: `checkConeCSCore_sound` and `checkLeafConeCS_sound`.
-/

namespace YuQ9.Ell

open Set Filter YuHalf.Cert
open scoped Topology

/-! ## 0. Ball `ok` Extraction, Endpoint Helpers, and `max 0` Slope -/

lemma B.pos_ok {a : B} (h : B.pos a = true) : a.ok = true :=
  (band_eq_true_iff.mp h).1

lemma B.nonneg_ok {a : B} (h : B.nonneg a = true) : a.ok = true :=
  (band_eq_true_iff.mp h).1

lemma B.le_ok {a b : B} (h : B.le a b = true) : a.ok = true ∧ b.ok = true :=
  band_eq_true_iff.mp (band_eq_true_iff.mp h).1

lemma B.lt_ok {a b : B} (h : B.lt a b = true) : a.ok = true ∧ b.ok = true :=
  band_eq_true_iff.mp (band_eq_true_iff.mp h).1

lemma B.nonpos_ok {a : B} (h : B.nonpos a = true) : a.ok = true :=
  (B.le_ok h).1

lemma B.add_ok {a b : B} (h : (B.add a b).ok = true) : a.ok = true ∧ b.ok = true :=
  band_eq_true_iff.mp h

lemma B.sub_ok {a b : B} (h : (B.sub a b).ok = true) : a.ok = true ∧ b.ok = true :=
  band_eq_true_iff.mp h

lemma B.neg_ok {a : B} (h : (B.neg a).ok = true) : a.ok = true := h

lemma B.scalePow2_ok' {a : B} {k : Int} (h : (B.scalePow2 a k).ok = true) : a.ok = true := by
  unfold B.scalePow2 at h
  cases k with
  | ofNat n => exact h
  | negSucc n => exact h

lemma B.mul_ok {a b : B} (h : (B.mul a b).ok = true) : a.ok = true ∧ b.ok = true := by
  unfold B.mul at h; dsimp only at h
  cases hnn : band (B.isNonnegRaw a) (B.isNonnegRaw b)
  · rw [hnn, bsel_false] at h; exact band_eq_true_iff.mp h
  · rw [hnn, bsel_true] at h; unfold B.mulNonnegR at h; dsimp only at h
    cases hz : bor (a.hiNat.beq 0) (b.hiNat.beq 0)
    · rw [hz, bsel_false] at h; exact band_eq_true_iff.mp h
    · rw [hz, bsel_true] at h; exact band_eq_true_iff.mp h

lemma B.fromNonnegBounds_ok (lo hi : Nat) (k : Bool) : (B.fromNonnegBounds lo hi k).ok = k := rfl

lemma B.sq_ok {a : B} (h : (B.sq a).ok = true) : a.ok = true := by
  unfold B.sq B.sqR at h; dsimp only at h
  cases hz : Nat.beq (Nat.add a.am a.R) 0
  · rw [hz, bsel_false, B.fromNonnegBounds_ok] at h; exact h
  · rw [hz, bsel_true] at h; exact h

lemma B.inv_ok {a : B} (h : (B.inv a).ok = true) : a.ok = true := by
  unfold B.inv B.invR at h
  exact (band_eq_true_iff.mp h).1

lemma B.div_ok {a b : B} (h : (B.div a b).ok = true) : a.ok = true ∧ b.ok = true := by
  obtain ⟨ha, hb⟩ := B.mul_ok h
  exact ⟨ha, B.inv_ok hb⟩

lemma B.min_ok {a b : B} (h : (B.min a b).ok = true) : a.ok = true ∧ b.ok = true :=
  band_eq_true_iff.mp h

lemma B.max_ok {a b : B} (h : (B.max a b).ok = true) : a.ok = true ∧ b.ok = true :=
  band_eq_true_iff.mp h

lemma B.absMax_ok (a : B) : a.absMax.ok = a.ok := by unfold B.absMax; rfl
lemma B.upperBall_ok (a : B) : a.upperBall.ok = a.ok := by unfold B.upperBall; rfl
lemma B.lowerBall_ok (a : B) : a.lowerBall.ok = a.ok := by unfold B.lowerBall; rfl

lemma B.upperBall_ubOf (a : B) : a.upperBall.ubOf = a.ubOf := by
  unfold B.upperBall B.ubOf B.mid B.rad
  dsimp only
  have h : a.M.add a.R = a.M + a.R := rfl
  rw [h]
  push_cast
  ring

private lemma expPt16_ok {p : B} (h : (expPt16 p).ok = true) : p.ok = true := by
  unfold expPt16 at h
  split_ifs at h with hle
  · exact (B.le_ok hle).1
  · have h1 := (B.mul_ok (B.scalePow2_ok' h)).2
    have h2 : (band (B.le negInv32B (B.sub p (B.mul (B.ofInt (expHint16 p)) ln2Div16Lit)))
        (B.le (B.sub p (B.mul (B.ofInt (expHint16 p)) ln2Div16Lit)) inv32B)) = true :=
      (band_eq_true_iff.mp h1).1
    exact (B.sub_ok (B.le_ok (band_eq_true_iff.mp h2).1).2).1

lemma B.exp16_ok {a : B} (h : (exp16 a).ok = true) : a.ok = true := by
  unfold exp16 at h
  split_ifs at h with h0
  · exact expPt16_ok h
  · have h1 := expPt16_ok (band_eq_true_iff.mp h).1
    rwa [B.lowerBall_ok] at h1

lemma B.tanhNonnegB_ok {z : B} (h : (tanhNonnegB z).ok = true) : z.ok = true := by
  unfold tanhNonnegB at h
  exact B.scalePow2_ok' (B.exp16_ok (B.sub_ok (B.div_ok h).1).1)

lemma Bmem_absMax_self (a : B) : Bmem a.absMax a.absMax.mid := fun _ => by
  unfold Bin B.absMax B.rad; simp

lemma absMax_mid_nonneg (a : B) : 0 ≤ a.absMax.mid := by
  have hs := B.absMax_spec (a := a) (x := a.mid) (by unfold Bin B.rad; simp; positivity)
  exact hs.2.2.1

lemma abs_le_absMax_mid {a : B} {x : ℝ} (ha : Bmem a x) (hok : a.ok = true) :
    |x| ≤ a.absMax.mid :=
  (B.absMax_spec (ha hok)).2.2.2

lemma lbOf_le_of_Bmem {a : B} {x : ℝ} (ha : Bmem a x) (hok : a.ok = true) : a.lbOf ≤ x :=
  ((Bin_iff_Icc a x).mp (ha hok)).1

lemma le_ubOf_of_Bmem {a : B} {x : ℝ} (ha : Bmem a x) (hok : a.ok = true) : x ≤ a.ubOf :=
  ((Bin_iff_Icc a x).mp (ha hok)).2

lemma lbOf_le_ubOf (a : B) : a.lbOf ≤ a.ubOf := by
  unfold B.lbOf B.ubOf B.rad; linarith [show (0 : ℝ) ≤ (a.R : ℝ) / 2 ^ 96 by positivity]

lemma B.nonneg_lowerBall_iff {a : B} (hok : a.ok = true) :
    B.nonneg a.lowerBall = true ↔ 0 ≤ a.lbOf := by
  constructor
  · intro h; exact B.nonneg_sound h (Bmem_lowerBall_lbOf a)
  · intro h0
    unfold B.nonneg B.lowerBall
    dsimp only
    rw [hok]
    have hO : ((B.cO : ℕ) : ℝ) = 2 ^ 192 := by unfold B.cO; norm_num
    have hlb : a.lbOf = ((a.M : ℝ) - 2 ^ 192 - (a.R : ℝ)) / 2 ^ 96 := by
      unfold B.lbOf B.mid B.rad; ring
    rw [hlb] at h0
    have hS : (0 : ℝ) < 2 ^ 96 := by positivity
    have h1 : (0 : ℝ) ≤ (a.M : ℝ) - 2 ^ 192 - (a.R : ℝ) := by
      have := mul_nonneg h0 hS.le
      rwa [div_mul_cancel₀ _ hS.ne'] at this
    have h2 : (B.cO : ℝ) + (a.R : ℝ) ≤ (a.M : ℝ) := by linarith
    have h3 : B.cO + a.R ≤ a.M := by exact_mod_cast h2
    have hlt : Nat.blt (a.M.sub a.R) (B.cO.add (a.R.sub a.M)) = false := by
      unfold Nat.blt
      exact Bool.eq_false_iff.mpr (fun h' => by
        have hle : a.M - a.R + 1 ≤ B.cO + (a.R - a.M) := Nat.le_of_ble_eq_true h'; omega)
    rw [hlt, bsel_false]; rfl

lemma B.nonpos_upperBall_iff {a : B} (hok : a.ok = true) :
    B.nonpos a.upperBall = true ↔ a.ubOf ≤ 0 := by
  constructor
  · intro h; exact B.nonpos_sound h (Bmem_upperBall_ubOf a)
  · intro h0
    unfold B.nonpos B.le B.upperBall B.zero
    dsimp only
    rw [hok]
    have hO : ((B.cO : ℕ) : ℝ) = 2 ^ 192 := by unfold B.cO; norm_num
    have hub : a.ubOf = ((a.M : ℝ) - 2 ^ 192 + (a.R : ℝ)) / 2 ^ 96 := by
      unfold B.ubOf B.mid B.rad; ring
    rw [hub] at h0
    have hS : (0 : ℝ) < 2 ^ 96 := by positivity
    have h1 : (a.M : ℝ) - 2 ^ 192 + (a.R : ℝ) ≤ 0 := by
      have := mul_nonpos_of_nonpos_of_nonneg h0 hS.le
      rwa [div_mul_cancel₀ _ hS.ne'] at this
    have h2 : (a.M : ℝ) + (a.R : ℝ) ≤ (B.cO : ℝ) := by linarith
    have h3 : a.M + a.R ≤ B.cO := by exact_mod_cast h2
    have hlt : Nat.blt B.cO ((a.M.add a.R).add (Nat.add 0 0)) = false := by
      unfold Nat.blt
      exact Bool.eq_false_iff.mpr (fun h' => by
        have hle : B.cO + 1 ≤ a.M + a.R + (0 + 0) := Nat.le_of_ble_eq_true h'; omega)
    rw [hlt, bsel_false]; rfl

/-- Piecewise-linear secant slope of `s ↦ max 0 s`: always exists `θ ∈ [0, 1]` with
`max 0 s₁ - max 0 s₀ = θ * (s₁ - s₀)`. -/
lemma exists_slope_max_zero (s₀ s₁ : ℝ) :
    ∃ θ ∈ Icc (0 : ℝ) 1, max 0 s₁ - max 0 s₀ = θ * (s₁ - s₀) := by
  by_cases h : s₁ = s₀
  · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [h]⟩
  · refine ⟨(max 0 s₁ - max 0 s₀) / (s₁ - s₀), ⟨?_, ?_⟩, (div_mul_cancel₀ _ (sub_ne_zero.mpr h)).symm⟩
    · rcases lt_or_gt_of_ne h with hlt | hgt
      · exact div_nonneg_of_nonpos (by simp only [max_def]; split_ifs <;> linarith) (by linarith)
      · exact div_nonneg (by simp only [max_def]; split_ifs <;> linarith) (by linarith)
    · rcases lt_or_gt_of_ne h with hlt | hgt
      · rw [div_le_one_of_neg (by linarith)]; simp only [max_def]; split_ifs <;> linarith
      · rw [div_le_one (by linarith)]; simp only [max_def]; split_ifs <;> linarith

/-! ## 1. Generic 2D Chain Rule, Smoothness, and Edge-Aware Gradient Enclosures -/

/-- Generic 2D chain rule for `τ ↦ f (u τ) (v τ)` on an open rectangle `Ioo ax bx × Ioo ay by`
where `f` has partial derivatives `fa, fb` with `fa` continuous on the rectangle. -/
theorem hasDerivAt_comp₂_of_partials {f fa fb : ℝ → ℝ → ℝ} {ax bx ay by_ : ℝ}
    {u v : ℝ → ℝ} {t u' v' : ℝ}
    (hu_t : u t ∈ Ioo ax bx) (hv_t : v t ∈ Ioo ay by_)
    (hfa_cont : ContinuousAt (fun p : ℝ × ℝ => fa p.1 p.2) (u t, v t))
    (hfa : ∀ x ∈ Ioo ax bx, ∀ y ∈ Ioo ay by_, HasDerivAt (fun w => f w y) (fa x y) x)
    (hfb : HasDerivAt (fun w => f (u t) w) (fb (u t) (v t)) (v t))
    (hdu : HasDerivAt u u' t) (hdv : HasDerivAt v v' t) :
    HasDerivAt (fun τ => f (u τ) (v τ)) (fa (u t) (v t) * u' + fb (u t) (v t) * v') t := by
  have hdb := hfb.comp t hdv
  rw [hasDerivAt_iff_tendsto_slope]
  have hslope_b := hasDerivAt_iff_tendsto_slope.mp hdb
  have hslope_a : Tendsto (slope (fun τ => f (u τ) (v τ) - f (u t) (v τ)) t)
      (𝓝[≠] t) (𝓝 (fa (u t) (v t) * u')) := by
    have hcont_A := Metric.continuousAt_iff.mp hfa_cont
    have hslope_u := hasDerivAt_iff_tendsto_slope.mp hdu
    rw [Metric.tendsto_nhds]
    intro η hη
    set A0 := fa (u t) (v t)
    set ε1 : ℝ := η / (2 * (|u'| + 1))
    have hε1 : 0 < ε1 := by dsimp [ε1]; positivity
    obtain ⟨δ1, hδ1, hA_close⟩ := hcont_A ε1 hε1
    have hδ_open : 0 < min (min (u t - ax) (bx - u t)) (min (v t - ay) (by_ - v t)) :=
      lt_min (lt_min (sub_pos.mpr hu_t.1) (sub_pos.mpr hu_t.2))
        (lt_min (sub_pos.mpr hv_t.1) (sub_pos.mpr hv_t.2))
    set δ := min δ1 (min (min (u t - ax) (bx - u t)) (min (v t - ay) (by_ - v t)))
    have hδ : 0 < δ := lt_min hδ1 hδ_open
    have h1 : ∀ᶠ τ in 𝓝[≠] t, dist (u τ) (u t) < δ :=
      (hdu.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) (Metric.ball_mem_nhds _ hδ)
    have h2 : ∀ᶠ τ in 𝓝[≠] t, dist (v τ) (v t) < δ :=
      (hdv.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) (Metric.ball_mem_nhds _ hδ)
    have h3 : ∀ᶠ τ in 𝓝[≠] t, dist (slope u t τ) u' < min 1 (η / (2 * (|A0| + 1))) :=
      hslope_u (Metric.ball_mem_nhds _ (lt_min one_pos (by positivity)))
    filter_upwards [h1, h2, h3, self_mem_nhdsWithin] with τ hτ1 hτ2 hτ3 _
    have huτ_mem : u τ ∈ Ioo ax bx := by
      rw [Real.dist_eq, abs_lt] at hτ1
      have hle1 : δ ≤ u t - ax := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
      have hle2 : δ ≤ bx - u t := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
      exact ⟨by linarith, by linarith⟩
    have hvτ_mem : v τ ∈ Ioo ay by_ := by
      rw [Real.dist_eq, abs_lt] at hτ2
      have hle1 : δ ≤ v t - ay := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
      have hle2 : δ ≤ by_ - v t := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
      exact ⟨by linarith, by linarith⟩
    have hmvt : ∃ ξ : ℝ, dist ξ (u t) < δ1 ∧
        f (u τ) (v τ) - f (u t) (v τ) = fa ξ (v τ) * (u τ - u t) := by
      have hτ1' : dist (u τ) (u t) < δ1 := lt_of_lt_of_le hτ1 (min_le_left _ _)
      rcases lt_trichotomy (u t) (u τ) with hlt | heq | hgt
      · have hd : ∀ z ∈ Icc (u t) (u τ), HasDerivAt (fun w => f w (v τ)) (fa z (v τ)) z :=
          fun z hz => hfa z ⟨lt_of_lt_of_le hu_t.1 hz.1, lt_of_le_of_lt hz.2 huτ_mem.2⟩ (v τ) hvτ_mem
        obtain ⟨ξ, hξ, hmv⟩ := exists_hasDerivAt_eq_slope (fun w => f w (v τ)) (fun z => fa z (v τ))
          hlt (fun z hz => (hd z hz).continuousAt.continuousWithinAt)
          (fun z hz => hd z ⟨hz.1.le, hz.2.le⟩)
        refine ⟨ξ, ?_, ?_⟩
        · rw [Real.dist_eq] at hτ1' ⊢
          rw [abs_of_pos (by linarith [hξ.1])]
          rw [abs_of_pos (by linarith)] at hτ1'
          linarith [hξ.2]
        · rw [eq_div_iff (sub_ne_zero.mpr hlt.ne')] at hmv; linarith
      · exact ⟨u t, by simpa using hδ1, by rw [heq]; ring⟩
      · have hd : ∀ z ∈ Icc (u τ) (u t), HasDerivAt (fun w => f w (v τ)) (fa z (v τ)) z :=
          fun z hz => hfa z ⟨lt_of_lt_of_le huτ_mem.1 hz.1, lt_of_le_of_lt hz.2 hu_t.2⟩ (v τ) hvτ_mem
        obtain ⟨ξ, hξ, hmv⟩ := exists_hasDerivAt_eq_slope (fun w => f w (v τ)) (fun z => fa z (v τ))
          hgt (fun z hz => (hd z hz).continuousAt.continuousWithinAt)
          (fun z hz => hd z ⟨hz.1.le, hz.2.le⟩)
        refine ⟨ξ, ?_, ?_⟩
        · rw [Real.dist_eq] at hτ1' ⊢
          rw [abs_of_neg (by linarith [hξ.2])]
          rw [abs_of_neg (by linarith)] at hτ1'
          linarith [hξ.1]
        · rw [eq_div_iff (sub_ne_zero.mpr hgt.ne')] at hmv; linarith
    obtain ⟨ξ, hξd, hξeq⟩ := hmvt
    have hτ2' : dist (v τ) (v t) < δ1 := lt_of_lt_of_le hτ2 (min_le_left _ _)
    have hξA : dist (fa ξ (v τ)) A0 < ε1 :=
      hA_close (x := (ξ, v τ)) (by rw [Prod.dist_eq]; exact max_lt hξd hτ2')
    have hslope_eq : slope (fun τ => f (u τ) (v τ) - f (u t) (v τ)) t τ =
        fa ξ (v τ) * slope u t τ := by
      simp only [slope_def_field, sub_self, sub_zero, hξeq]; ring
    rw [hslope_eq, Real.dist_eq]
    set su := slope u t τ
    rw [Real.dist_eq] at hξA hτ3
    have hsu_bd : |su| ≤ |u'| + 1 := by
      linarith [abs_sub_abs_le_abs_sub su u', lt_of_lt_of_le hτ3 (min_le_left _ _)]
    have hsu_close : |su - u'| < η / (2 * (|A0| + 1)) := lt_of_lt_of_le hτ3 (min_le_right _ _)
    have htri := abs_add_le ((fa ξ (v τ) - A0) * su) (A0 * (su - u'))
    rw [show fa ξ (v τ) * su - A0 * u' = (fa ξ (v τ) - A0) * su + A0 * (su - u') by ring]
    rw [abs_mul, abs_mul] at htri
    have ht1 : |fa ξ (v τ) - A0| * |su| < η / 2 := by
      have hlt1 := mul_le_mul_of_nonneg_left hsu_bd (abs_nonneg (fa ξ (v τ) - A0))
      have hlt2 := mul_lt_mul_of_pos_right hξA (by positivity : 0 < |u'| + 1)
      have heq1 : ε1 * (|u'| + 1) = η / 2 := by
        dsimp [ε1]; field_simp [(by positivity : |u'| + 1 ≠ 0)]
      linarith
    have ht2 : |A0| * |su - u'| < η / 2 := by
      have hlt1 : |A0| * |su - u'| ≤ (|A0| + 1) * |su - u'| := by nlinarith [abs_nonneg (su - u')]
      have hlt2 := mul_lt_mul_of_pos_left hsu_close (by positivity : 0 < |A0| + 1)
      have heq2 : (|A0| + 1) * (η / (2 * (|A0| + 1))) = η / 2 := by
        field_simp [(by positivity : |A0| + 1 ≠ 0)]
      linarith
    linarith
  refine (hslope_a.add hslope_b).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with τ _
  simp only [slope_def_field, Function.comp_apply]; ring

/-- Joint continuity of `ellR, ellDex, ellRho, ellSx, ellSy, ellSxx, ellSyy, ellSxy, ellAtilde, ellBtilde, ellCtilde` on `ℝ × ℝ`. -/
lemma continuous_ellR (sp : EllSpec) : Continuous (fun p : ℝ × ℝ => ellR sp p.1 p.2) := by
  unfold ellR; fun_prop

lemma continuous_ellDex (sp : EllSpec) : Continuous (fun p : ℝ × ℝ => ellDex sp p.1 p.2) := by
  unfold ellDex ellS; exact continuous_const.mul (Real.continuous_exp.comp ((continuous_ellR sp).sub continuous_const).neg)

lemma continuous_ellRho (sp : EllSpec) : Continuous (fun p : ℝ × ℝ => ellRho sp p.1 p.2) := by
  have heq : (fun p : ℝ × ℝ => ellRho sp p.1 p.2) = fun p => sp.r_ell0 + ellDex sp p.1 p.2 := rfl
  rw [heq]; exact continuous_const.add (continuous_ellDex sp)

lemma continuous_ellSx {sp : EllSpec} (hsp : EllSpecValid sp) :
    Continuous (fun p : ℝ × ℝ => ellSx sp p.1 p.2) := by
  unfold ellSx
  exact Continuous.div (by fun_prop) (continuous_ellR sp) fun p =>
    (ellR_pos hsp.d_pos hsp.au_pos.le hsp.av_pos.le p.1 p.2).ne'

lemma continuous_ellSy {sp : EllSpec} (hsp : EllSpecValid sp) :
    Continuous (fun p : ℝ × ℝ => ellSy sp p.1 p.2) := by
  unfold ellSy
  exact Continuous.div (by fun_prop) (continuous_ellR sp) fun p =>
    (ellR_pos hsp.d_pos hsp.au_pos.le hsp.av_pos.le p.1 p.2).ne'

lemma continuous_ellSxx {sp : EllSpec} (hsp : EllSpecValid sp) :
    Continuous (fun p : ℝ × ℝ => ellSxx sp p.1 p.2) := by
  unfold ellSxx
  exact Continuous.div (by fun_prop) ((continuous_ellR sp).pow 3) fun p =>
    pow_ne_zero 3 (ellR_pos hsp.d_pos hsp.au_pos.le hsp.av_pos.le p.1 p.2).ne'

lemma continuous_ellSyy {sp : EllSpec} (hsp : EllSpecValid sp) :
    Continuous (fun p : ℝ × ℝ => ellSyy sp p.1 p.2) := by
  unfold ellSyy
  exact Continuous.div (by fun_prop) ((continuous_ellR sp).pow 3) fun p =>
    pow_ne_zero 3 (ellR_pos hsp.d_pos hsp.au_pos.le hsp.av_pos.le p.1 p.2).ne'

lemma continuous_ellSxy {sp : EllSpec} (hsp : EllSpecValid sp) :
    Continuous (fun p : ℝ × ℝ => ellSxy sp p.1 p.2) := by
  unfold ellSxy
  exact Continuous.div (by fun_prop) ((continuous_ellR sp).pow 3) fun p =>
    pow_ne_zero 3 (ellR_pos hsp.d_pos hsp.au_pos.le hsp.av_pos.le p.1 p.2).ne'

lemma continuous_ellK {sp : EllSpec} (hsp : EllSpecValid sp) :
    Continuous (fun p : ℝ × ℝ => ellK sp p.1 p.2) := by
  unfold ellK
  have hr := continuous_ellRho sp
  refine Continuous.div ?_ ((continuous_const.sub (hr.pow 2)).pow 2) fun p =>
    pow_ne_zero 2 (one_sub_sq_pos (hsp.abs_ellRho_lt_one p.1 p.2)).ne'
  exact ((hr.mul (continuous_const.sub (hr.pow 2))).sub (hr.mul ((continuous_fst.pow 2).add (continuous_snd.pow 2)))).sub
    (((continuous_const.add (hr.pow 2)).mul continuous_fst).mul continuous_snd)

lemma continuous_ellXp {sp : EllSpec} (hsp : EllSpecValid sp) :
    Continuous (fun p : ℝ × ℝ => ellXp sp p.1 p.2) := by
  unfold ellXp
  have hr := continuous_ellRho sp
  exact Continuous.div (continuous_fst.add (hr.mul continuous_snd)) (continuous_const.sub (hr.pow 2)) fun p =>
    (one_sub_sq_pos (hsp.abs_ellRho_lt_one p.1 p.2)).ne'

lemma continuous_ellYp {sp : EllSpec} (hsp : EllSpecValid sp) :
    Continuous (fun p : ℝ × ℝ => ellYp sp p.1 p.2) := by
  unfold ellYp
  have hr := continuous_ellRho sp
  exact Continuous.div (continuous_snd.add (hr.mul continuous_fst)) (continuous_const.sub (hr.pow 2)) fun p =>
    (one_sub_sq_pos (hsp.abs_ellRho_lt_one p.1 p.2)).ne'

lemma continuous_ellAtilde {sp : EllSpec} (hsp : EllSpecValid sp) :
    Continuous (fun p : ℝ × ℝ => ellAtilde sp p.1 p.2) := by
  unfold ellAtilde
  have hd := continuous_ellDex sp
  have hsx := continuous_ellSx hsp
  have hsxx := continuous_ellSxx hsp
  have hxp := continuous_ellXp hsp
  have hK := continuous_ellK hsp
  exact continuous_const.add (hd.mul ((((continuous_const.sub (((continuous_const.mul hxp).sub continuous_fst).mul hsx)).sub
    ((hsx.pow 2).sub hsxx)).sub ((hK.mul hd).mul (hsx.pow 2)))))

lemma continuous_ellCtilde {sp : EllSpec} (hsp : EllSpecValid sp) :
    Continuous (fun p : ℝ × ℝ => ellCtilde sp p.1 p.2) := by
  unfold ellCtilde
  have hd := continuous_ellDex sp
  have hsx := continuous_ellSx hsp
  have hsy := continuous_ellSy hsp
  have hsxy := continuous_ellSxy hsp
  have hxp := continuous_ellXp hsp
  have hyp := continuous_ellYp hsp
  have hK := continuous_ellK hsp
  exact continuous_const.add (hd.mul ((((hxp.neg.mul hsy).sub (hyp.mul hsx)).sub
    ((hsx.mul hsy).sub hsxy)).sub (((hK.mul hd).mul hsx).mul hsy)))

lemma continuous_gaussPdf2_neg_ellRho {sp : EllSpec} (hsp : EllSpecValid sp) :
    Continuous (fun p : ℝ × ℝ => gaussPdf2 (-ellRho sp p.1 p.2) p.1 p.2) := by
  unfold gaussPdf2
  have hr := continuous_ellRho sp
  have hs : Continuous (fun p : ℝ × ℝ => 1 - (-ellRho sp p.1 p.2) ^ 2) :=
    continuous_const.sub (hr.neg.pow 2)
  have hsr : Continuous (fun p : ℝ × ℝ => Real.sqrt (1 - (-ellRho sp p.1 p.2) ^ 2)) :=
    Real.continuous_sqrt.comp hs
  refine Continuous.mul ?_ (Real.continuous_exp.comp ?_)
  · exact Continuous.div continuous_const (continuous_const.mul hsr) fun p => by
      have h1 := one_sub_sq_pos (hsp.abs_neg_ellRho_lt_one p.1 p.2)
      have hpi := Real.pi_pos; positivity
  · refine Continuous.div ?_ (continuous_const.mul hs) fun p => by
      have h1 := one_sub_sq_pos (hsp.abs_neg_ellRho_lt_one p.1 p.2); positivity
    exact (((continuous_fst.pow 2).sub (((continuous_const.mul hr.neg).mul continuous_fst).mul continuous_snd)).add
      (continuous_snd.pow 2)).neg

lemma continuousAt_ellFa {sp : EllSpec} (hsp : EllSpecValid sp) {a b : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1) :
    ContinuousAt (fun p : ℝ × ℝ => ellFa sp p.1 p.2) (a, b) := by
  have hinv1 : ContinuousAt (fun p : ℝ × ℝ => gaussInv p.1) (a, b) :=
    (continuousAt_gaussInv ha0 ha1).comp (continuous_fst (X := ℝ) (Y := ℝ)).continuousAt
  have hinv2 : ContinuousAt (fun p : ℝ × ℝ => gaussInv p.2) (a, b) :=
    (continuousAt_gaussInv hb0 hb1).comp (continuous_snd (X := ℝ) (Y := ℝ)).continuousAt
  have hinv : ContinuousAt (fun p : ℝ × ℝ => (gaussInv p.1, gaussInv p.2)) (a, b) :=
    hinv1.prodMk hinv2
  let houter : ℝ × ℝ → ℝ := fun q =>
    gaussCdf ((q.2 + ellRho sp q.1 q.2 * q.1) / Real.sqrt (1 - ellRho sp q.1 q.2 ^ 2)) +
    (ellDex sp q.1 q.2 * ellSx sp q.1 q.2 / gaussPdf q.1) * gaussPdf2 (-ellRho sp q.1 q.2) q.1 q.2
  have houter_cont : Continuous houter := by
    dsimp [houter]
    have hr := continuous_ellRho sp
    have hsr : Continuous (fun q : ℝ × ℝ => Real.sqrt (1 - ellRho sp q.1 q.2 ^ 2)) :=
      Real.continuous_sqrt.comp (continuous_const.sub (hr.pow 2))
    refine (continuous_gaussCdf.comp (Continuous.div (continuous_snd.add (hr.mul continuous_fst)) hsr fun q =>
      (Real.sqrt_pos.mpr (one_sub_sq_pos (hsp.abs_ellRho_lt_one q.1 q.2))).ne')).add ?_
    refine Continuous.mul (Continuous.div ((continuous_ellDex sp).mul (continuous_ellSx hsp))
      (continuous_gaussPdf.comp continuous_fst) fun q => (gaussPdf_pos q.1).ne')
      (continuous_gaussPdf2_neg_ellRho hsp)
  have heq : (fun p : ℝ × ℝ => ellFa sp p.1 p.2) = houter ∘ (fun p : ℝ × ℝ => (gaussInv p.1, gaussInv p.2)) := by
    ext ⟨_, _⟩; unfold ellFa; rfl
  rw [heq]
  exact houter_cont.continuousAt.comp hinv

lemma continuousAt_ellFaa {sp : EllSpec} (hsp : EllSpecValid sp) {a b : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1) :
    ContinuousAt (fun p : ℝ × ℝ =>
      (gaussPdf2 (-ellRho sp (gaussInv p.1) (gaussInv p.2)) (gaussInv p.1) (gaussInv p.2) /
        gaussPdf (gaussInv p.1) ^ 2) * ellAtilde sp (gaussInv p.1) (gaussInv p.2)) (a, b) := by
  have hinv1 : ContinuousAt (fun p : ℝ × ℝ => gaussInv p.1) (a, b) :=
    (continuousAt_gaussInv ha0 ha1).comp (continuous_fst (X := ℝ) (Y := ℝ)).continuousAt
  have hinv2 : ContinuousAt (fun p : ℝ × ℝ => gaussInv p.2) (a, b) :=
    (continuousAt_gaussInv hb0 hb1).comp (continuous_snd (X := ℝ) (Y := ℝ)).continuousAt
  have hinv : ContinuousAt (fun p : ℝ × ℝ => (gaussInv p.1, gaussInv p.2)) (a, b) :=
    hinv1.prodMk hinv2
  let houter : ℝ × ℝ → ℝ := fun q =>
    (gaussPdf2 (-ellRho sp q.1 q.2) q.1 q.2 / gaussPdf q.1 ^ 2) * ellAtilde sp q.1 q.2
  have houter_cont : Continuous houter :=
    (Continuous.div (continuous_gaussPdf2_neg_ellRho hsp)
      ((continuous_gaussPdf.comp continuous_fst).pow 2) fun q =>
        pow_ne_zero 2 (gaussPdf_pos q.1).ne').mul (continuous_ellAtilde hsp)
  have heq : (fun p : ℝ × ℝ =>
      (gaussPdf2 (-ellRho sp (gaussInv p.1) (gaussInv p.2)) (gaussInv p.1) (gaussInv p.2) /
        gaussPdf (gaussInv p.1) ^ 2) * ellAtilde sp (gaussInv p.1) (gaussInv p.2)) =
      houter ∘ (fun p : ℝ × ℝ => (gaussInv p.1, gaussInv p.2)) := rfl
  rw [heq]
  exact houter_cont.continuousAt.comp hinv

lemma continuousAt_ellFab {sp : EllSpec} (hsp : EllSpecValid sp) {a b : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1) :
    ContinuousAt (fun p : ℝ × ℝ =>
      (gaussPdf2 (-ellRho sp (gaussInv p.1) (gaussInv p.2)) (gaussInv p.1) (gaussInv p.2) /
        (gaussPdf (gaussInv p.1) * gaussPdf (gaussInv p.2))) * ellCtilde sp (gaussInv p.1) (gaussInv p.2)) (a, b) := by
  have hinv1 : ContinuousAt (fun p : ℝ × ℝ => gaussInv p.1) (a, b) :=
    (continuousAt_gaussInv ha0 ha1).comp (continuous_fst (X := ℝ) (Y := ℝ)).continuousAt
  have hinv2 : ContinuousAt (fun p : ℝ × ℝ => gaussInv p.2) (a, b) :=
    (continuousAt_gaussInv hb0 hb1).comp (continuous_snd (X := ℝ) (Y := ℝ)).continuousAt
  have hinv : ContinuousAt (fun p : ℝ × ℝ => (gaussInv p.1, gaussInv p.2)) (a, b) :=
    hinv1.prodMk hinv2
  let houter : ℝ × ℝ → ℝ := fun q =>
    (gaussPdf2 (-ellRho sp q.1 q.2) q.1 q.2 / (gaussPdf q.1 * gaussPdf q.2)) * ellCtilde sp q.1 q.2
  have houter_cont : Continuous houter :=
    (Continuous.div (continuous_gaussPdf2_neg_ellRho hsp)
      ((continuous_gaussPdf.comp continuous_fst).mul (continuous_gaussPdf.comp continuous_snd)) fun q =>
        mul_ne_zero (gaussPdf_pos q.1).ne' (gaussPdf_pos q.2).ne').mul (continuous_ellCtilde hsp)
  have heq : (fun p : ℝ × ℝ =>
      (gaussPdf2 (-ellRho sp (gaussInv p.1) (gaussInv p.2)) (gaussInv p.1) (gaussInv p.2) /
        (gaussPdf (gaussInv p.1) * gaussPdf (gaussInv p.2))) * ellCtilde sp (gaussInv p.1) (gaussInv p.2)) =
      houter ∘ (fun p : ℝ × ℝ => (gaussInv p.1, gaussInv p.2)) := rfl
  rw [heq]
  exact houter_cont.continuousAt.comp hinv

/-- 2D chain rule for `ellF sp` on `(0, 1)²`. -/
lemma hasDerivAt_ellF_comp {sp : EllSpec} (hsp : EllSpecValid sp) {u v : ℝ → ℝ} {t u' v' : ℝ}
    (hu : u t ∈ Ioo (0 : ℝ) 1) (hv : v t ∈ Ioo (0 : ℝ) 1)
    (hdu : HasDerivAt u u' t) (hdv : HasDerivAt v v' t) :
    HasDerivAt (fun τ => ellF sp (u τ) (v τ))
      (ellFa sp (u t) (v t) * u' + ellFb sp (u t) (v t) * v') t :=
  hasDerivAt_comp₂_of_partials hu hv (continuousAt_ellFa hsp hu.1 hu.2 hv.1 hv.2)
    (fun _ hx _ hy => hasDerivAt_ellF_a hsp hx.1 hx.2 hy.1 hy.2)
    (hasDerivAt_ellF_b hsp hu.1 hu.2 hv.1 hv.2) hdu hdv

/-- 2D chain rule for `ellFa sp` on `(0, 1)²`. -/
lemma hasDerivAt_ellFa_comp {sp : EllSpec} (hsp : EllSpecValid sp) {u v : ℝ → ℝ} {t u' v' : ℝ}
    (hu : u t ∈ Ioo (0 : ℝ) 1) (hv : v t ∈ Ioo (0 : ℝ) 1)
    (hdu : HasDerivAt u u' t) (hdv : HasDerivAt v v' t) :
    HasDerivAt (fun τ => ellFa sp (u τ) (v τ))
      (((gaussPdf2 (-ellRho sp (gaussInv (u t)) (gaussInv (v t))) (gaussInv (u t)) (gaussInv (v t)) /
          gaussPdf (gaussInv (u t)) ^ 2) * ellAtilde sp (gaussInv (u t)) (gaussInv (v t))) * u' +
       ((gaussPdf2 (-ellRho sp (gaussInv (u t)) (gaussInv (v t))) (gaussInv (u t)) (gaussInv (v t)) /
          (gaussPdf (gaussInv (u t)) * gaussPdf (gaussInv (v t)))) * ellCtilde sp (gaussInv (u t)) (gaussInv (v t))) * v') t :=
  hasDerivAt_comp₂_of_partials
    (fb := fun x y =>
      (gaussPdf2 (-ellRho sp (gaussInv x) (gaussInv y)) (gaussInv x) (gaussInv y) /
        (gaussPdf (gaussInv x) * gaussPdf (gaussInv y))) * ellCtilde sp (gaussInv x) (gaussInv y))
    hu hv (continuousAt_ellFaa hsp hu.1 hu.2 hv.1 hv.2)
    (fun _ hx _ hy => hasDerivAt_ellFa_a hsp hx.1 hx.2 hy.1 hy.2)
    (hasDerivAt_ellFa_b hsp hu.1 hu.2 hv.1 hv.2) hdu hdv

/-- 2D chain rule for `ellFb sp` on `(0, 1)²`. -/
lemma hasDerivAt_ellFb_comp {sp : EllSpec} (hsp : EllSpecValid sp) {u v : ℝ → ℝ} {t u' v' : ℝ}
    (hu : u t ∈ Ioo (0 : ℝ) 1) (hv : v t ∈ Ioo (0 : ℝ) 1)
    (hdu : HasDerivAt u u' t) (hdv : HasDerivAt v v' t) :
    HasDerivAt (fun τ => ellFb sp (u τ) (v τ))
      (((gaussPdf2 (-ellRho sp (gaussInv (u t)) (gaussInv (v t))) (gaussInv (u t)) (gaussInv (v t)) /
          (gaussPdf (gaussInv (u t)) * gaussPdf (gaussInv (v t)))) * ellCtilde sp (gaussInv (u t)) (gaussInv (v t))) * u' +
       ((gaussPdf2 (-ellRho sp (gaussInv (u t)) (gaussInv (v t))) (gaussInv (u t)) (gaussInv (v t)) /
          gaussPdf (gaussInv (v t)) ^ 2) * ellBtilde sp (gaussInv (u t)) (gaussInv (v t))) * v') t := by
  have heq : (fun τ => ellFb sp (u τ) (v τ)) = fun τ => ellFa sp (v τ) (u τ) :=
    funext fun τ => ellFb_eq_ellFa_swap sp (u τ) (v τ)
  rw [heq]
  refine (hasDerivAt_ellFa_comp hsp hv hu hdv hdu).congr_deriv ?_
  rw [ellRho_symm, gaussPdf2_symm, ellBtilde_eq_ellAtilde_swap, ellCtilde_symm]
  ring

/-- 2D chain rule for `gaussLambda (-γ)` on `(0, 1)²`. -/
lemma hasDerivAt_gaussLambda_neg_comp' {γ : ℝ} (hγ : |γ| < 1) {u v : ℝ → ℝ} {t u' v' : ℝ}
    (hu : u t ∈ Ioo (0 : ℝ) 1) (hv : v t ∈ Ioo (0 : ℝ) 1)
    (hdu : HasDerivAt u u' t) (hdv : HasDerivAt v v' t) :
    HasDerivAt (fun τ => gaussLambda (-γ) (u τ) (v τ))
      (gaussCdf ((gaussInv (v t) + γ * gaussInv (u t)) / Real.sqrt (1 - γ ^ 2)) * u' +
       gaussCdf ((gaussInv (u t) + γ * gaussInv (v t)) / Real.sqrt (1 - γ ^ 2)) * v') t := by
  have hcont : ContinuousAt (fun p : ℝ × ℝ =>
      gaussCdf ((gaussInv p.2 + γ * gaussInv p.1) / Real.sqrt (1 - γ ^ 2))) (u t, v t) := by
    have h1 : ContinuousAt (fun p : ℝ × ℝ => gaussInv p.1) (u t, v t) :=
      ContinuousAt.comp (f := fun p : ℝ × ℝ => p.1) (x := (u t, v t))
        (continuousAt_gaussInv hu.1 hu.2) continuous_fst.continuousAt
    have h2 : ContinuousAt (fun p : ℝ × ℝ => gaussInv p.2) (u t, v t) :=
      ContinuousAt.comp (f := fun p : ℝ × ℝ => p.2) (x := (u t, v t))
        (continuousAt_gaussInv hv.1 hv.2) continuous_snd.continuousAt
    exact continuous_gaussCdf.continuousAt.comp ((h2.add (continuousAt_const.mul h1)).div_const _)
  have hda : ∀ x ∈ Ioo (0 : ℝ) 1, ∀ y ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (fun w => gaussLambda (-γ) w y)
        (gaussCdf ((gaussInv y + γ * gaussInv x) / Real.sqrt (1 - γ ^ 2))) x := fun x hx y hy => by
    have h := hasDerivAt_gaussLambda_a (-γ) hx.1 hx.2 hy.1 hy.2
    simpa [neg_sq, sub_neg_eq_add] using h
  have hdb : HasDerivAt (fun w => gaussLambda (-γ) (u t) w)
      (gaussCdf ((gaussInv (u t) + γ * gaussInv (v t)) / Real.sqrt (1 - γ ^ 2))) (v t) := by
    have h := hasDerivAt_gaussLambda_b (γ := -γ) (by rwa [abs_neg]) hu.1 hu.2 hv.1 hv.2
    simpa [neg_sq, sub_neg_eq_add] using h
  exact hasDerivAt_comp₂_of_partials (fb := fun x y => gaussCdf ((gaussInv x + γ * gaussInv y) / Real.sqrt (1 - γ ^ 2)))
    hu hv hcont hda hdb hdu hdv

/-- 2D chain rule for `ellRho sp` on `ℝ²`. -/
lemma hasDerivAt_ellRho_comp {sp : EllSpec} (hsp : EllSpecValid sp) {u v : ℝ → ℝ} {t u' v' : ℝ}
    (hdu : HasDerivAt u u' t) (hdv : HasDerivAt v v' t) :
    HasDerivAt (fun τ => ellRho sp (u τ) (v τ))
      (-(ellDex sp (u t) (v t) * ellSx sp (u t) (v t)) * u' +
       -(ellDex sp (u t) (v t) * ellSy sp (u t) (v t)) * v') t := by
  have hcont : ContinuousAt (fun p : ℝ × ℝ => -(ellDex sp p.1 p.2 * ellSx sp p.1 p.2)) (u t, v t) :=
    ((continuous_ellDex sp).mul (continuous_ellSx hsp)).neg.continuousAt
  exact hasDerivAt_comp₂_of_partials (fb := fun x y => -(ellDex sp x y * ellSy sp x y))
    (ax := u t - 1) (bx := u t + 1) (ay := v t - 1) (by_ := v t + 1)
    ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hcont
    (fun x _ y _ => hasDerivAt_ellRho_x hsp.d_pos hsp.au_pos.le hsp.av_pos.le x y)
    (hasDerivAt_ellRho_y hsp.d_pos hsp.au_pos.le hsp.av_pos.le (u t) (v t)) hdu hdv

/-- Exact `qLe ↔ ≤` equivalence when denominators are positive. -/
lemma qLe_iff_le {a b : QPair} (ha : 0 < a.2) (hb : 0 < b.2) :
    qLe a b = true ↔ qToReal a ≤ qToReal b := by
  constructor
  · exact qPairLe_sound
  · intro hle
    rcases a with ⟨n1, d1⟩; rcases b with ⟨n2, d2⟩
    unfold qLe
    unfold qToReal at hle
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    have hd1 : (0 : ℝ) < d1 := by exact_mod_cast ha
    have hd2 : (0 : ℝ) < d2 := by exact_mod_cast hb
    rw [div_le_div_iff₀ hd1 hd2] at hle
    refine ⟨⟨ha, hb⟩, ?_⟩
    exact_mod_cast hle

lemma qLt_iff_lt {a b : QPair} (ha : 0 < a.2) (hb : 0 < b.2) :
    qLt a b = true ↔ qToReal a < qToReal b := by
  constructor
  · exact qLt_sound
  · intro hlt
    rcases a with ⟨n1, d1⟩; rcases b with ⟨n2, d2⟩
    unfold qLt
    unfold qToReal at hlt
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    have hd1 : (0 : ℝ) < d1 := by exact_mod_cast ha
    have hd2 : (0 : ℝ) < d2 := by exact_mod_cast hb
    rw [div_lt_div_iff₀ hd1 hd2] at hlt
    refine ⟨⟨ha, hb⟩, ?_⟩
    exact_mod_cast hlt

/-- Edge-aware boundary membership for `evalCGradBoxQ`: when `ul ≤ 0 ∨ vl ≤ 0`, `(0, 0)` lies in
`evalCGradBoxQ`; when `1 ≤ uh ∨ 1 ≤ vh`, `(c, c)` lies in `evalCGradBoxQ`. -/
lemma Bmem_evalCGradBoxQ_zero {sb : EllSpecB} {sp : EllSpec} (hsp : EllSpecValid sp)
    (hh : EllGlobalHessPos sp) (hsb : EllSpecBMem sb sp)
    {ppfTbl : Array (QPair × B)} (htbl : checkPpfTable ppfTbl = true)
    {ul uh vl vh : QPair} (iul iuh ivl ivh : Nat)
    (hdul : 0 < ul.2) (hduh : 0 < uh.2) (hdvl : 0 < vl.2) (hdvh : 0 < vh.2)
    (hzero : qToReal ul ≤ 0 ∨ qToReal vl ≤ 0) :
    Bmem (evalCGradBoxQ sb ppfTbl ul uh vl vh iul iuh ivl ivh).1 0 ∧
    Bmem (evalCGradBoxQ sb ppfTbl ul uh vl vh iul iuh ivl ivh).2 0 := by
  have hpt_nn : ∀ (u v : QPair) (iu iv : Nat), ∃ x y, 0 ≤ x ∧ 0 ≤ y ∧
      Bmem (evalCGradPtQ sb ppfTbl u v iu iv).1 x ∧ Bmem (evalCGradPtQ sb ppfTbl u v iu iv).2 y := by
    intro u v iu iv; unfold evalCGradPtQ
    split_ifs with h1 h2 h3
    · exact ⟨0, 0, le_rfl, le_rfl, (by simpa using Bmem_mul hsb.c (Bmem_unitPos le_rfl zero_le_one)),
        (by simpa using Bmem_mul hsb.c (Bmem_unitPos le_rfl zero_le_one))⟩
    · exact ⟨0, 0, le_rfl, le_rfl, Bmem_zero, Bmem_zero⟩
    · exact ⟨sp.c_ell, sp.c_ell, hsp.c_pos.le, hsp.c_pos.le, hsb.c, hsb.c⟩
    · cases hlu : lookupPpf ppfTbl iu u with
      | none => exact ⟨0, 0, le_rfl, le_rfl, (fun h => by cases h), (fun h => by cases h)⟩
      | some xB =>
        cases hlv : lookupPpf ppfTbl iv v with
        | none => exact ⟨0, 0, le_rfl, le_rfl, (fun h => by cases h), (fun h => by cases h)⟩
        | some yB =>
          obtain ⟨hu0, hu1, hx⟩ := lookupPpf_sound htbl hlu
          obtain ⟨hv0, hv1, hy⟩ := lookupPpf_sound htbl hlv
          have hg := Bmem_evalEllGradInt hsp hsb hu0 hu1 hv0 hv1 hx hy
          exact ⟨sp.c_ell * ellFa sp (qToReal u) (qToReal v),
            sp.c_ell * ellFb sp (qToReal u) (qToReal v),
            mul_nonneg hsp.c_pos.le (ellFa_mem_Ioo hsp hh hu0 hu1 hv0 hv1).1.le,
            mul_nonneg hsp.c_pos.le (ellFb_mem_Ioo hsp hh hu0 hu1 hv0 hv1).1.le,
            Bmem_mul hsb.c hg.1, Bmem_mul hsb.c hg.2⟩
  unfold evalCGradBoxQ
  split_ifs with hbad
  · exact ⟨by simpa using Bmem_mul hsb.c (Bmem_unitPos le_rfl zero_le_one),
      by simpa using Bmem_mul hsb.c (Bmem_unitPos le_rfl zero_le_one)⟩
  · have hq0 : (qLe ul (0, 1) || qLe vl (0, 1)) = true := by
      rw [Bool.or_eq_true, qLe_iff_le hdul (by omega), qLe_iff_le hdvl (by omega)]
      simpa [qToReal] using hzero
    have hlo0 : Bmem (evalCGradPtQ sb ppfTbl ul vl iul ivl).1 0 ∧
        Bmem (evalCGradPtQ sb ppfTbl ul vl iul ivl).2 0 := by
      unfold evalCGradPtQ
      split_ifs with h1
      · exact ⟨by simpa using Bmem_mul hsb.c (Bmem_unitPos le_rfl zero_le_one),
          by simpa using Bmem_mul hsb.c (Bmem_unitPos le_rfl zero_le_one)⟩
      · exact ⟨Bmem_zero, Bmem_zero⟩
    obtain ⟨x1, y1, hx1, hy1, hmx1, hmy1⟩ := hpt_nn uh vh iuh ivh
    exact ⟨Bmem_hull hlo0.1 hmx1 ⟨min_le_left _ _, le_trans hx1 (le_max_right _ _)⟩,
      Bmem_hull hlo0.2 hmy1 ⟨min_le_left _ _, le_trans hy1 (le_max_right _ _)⟩⟩

lemma Bmem_evalCGradBoxQ_one {sb : EllSpecB} {sp : EllSpec} (hsp : EllSpecValid sp)
    (hh : EllGlobalHessPos sp) (hsb : EllSpecBMem sb sp)
    {ppfTbl : Array (QPair × B)} (htbl : checkPpfTable ppfTbl = true)
    {ul uh vl vh : QPair} (iul iuh ivl ivh : Nat)
    (hdul : 0 < ul.2) (hduh : 0 < uh.2) (hdvl : 0 < vl.2) (hdvh : 0 < vh.2)
    (hleu : qToReal ul ≤ qToReal uh) (hlev : qToReal vl ≤ qToReal vh)
    (hone : 1 ≤ qToReal uh ∨ 1 ≤ qToReal vh) :
    Bmem (evalCGradBoxQ sb ppfTbl ul uh vl vh iul iuh ivl ivh).1 sp.c_ell ∧
    Bmem (evalCGradBoxQ sb ppfTbl ul uh vl vh iul iuh ivl ivh).2 sp.c_ell := by
  have hpt_le : ∀ (u v : QPair) (iu iv : Nat), ∃ x y, x ≤ sp.c_ell ∧ y ≤ sp.c_ell ∧
      Bmem (evalCGradPtQ sb ppfTbl u v iu iv).1 x ∧ Bmem (evalCGradPtQ sb ppfTbl u v iu iv).2 y := by
    intro u v iu iv; unfold evalCGradPtQ
    split_ifs with h1 h2 h3
    · exact ⟨sp.c_ell, sp.c_ell, le_rfl, le_rfl, (by simpa using Bmem_mul hsb.c (Bmem_unitPos zero_le_one le_rfl)),
        (by simpa using Bmem_mul hsb.c (Bmem_unitPos zero_le_one le_rfl))⟩
    · exact ⟨0, 0, hsp.c_pos.le, hsp.c_pos.le, Bmem_zero, Bmem_zero⟩
    · exact ⟨sp.c_ell, sp.c_ell, le_rfl, le_rfl, hsb.c, hsb.c⟩
    · cases hlu : lookupPpf ppfTbl iu u with
      | none => exact ⟨0, 0, hsp.c_pos.le, hsp.c_pos.le, (fun h => by cases h), (fun h => by cases h)⟩
      | some xB =>
        cases hlv : lookupPpf ppfTbl iv v with
        | none => exact ⟨0, 0, hsp.c_pos.le, hsp.c_pos.le, (fun h => by cases h), (fun h => by cases h)⟩
        | some yB =>
          obtain ⟨hu0, hu1, hx⟩ := lookupPpf_sound htbl hlu
          obtain ⟨hv0, hv1, hy⟩ := lookupPpf_sound htbl hlv
          have hg := Bmem_evalEllGradInt hsp hsb hu0 hu1 hv0 hv1 hx hy
          exact ⟨sp.c_ell * ellFa sp (qToReal u) (qToReal v),
            sp.c_ell * ellFb sp (qToReal u) (qToReal v),
            by nlinarith [hsp.c_pos, (ellFa_mem_Ioo hsp hh hu0 hu1 hv0 hv1).2],
            by nlinarith [hsp.c_pos, (ellFb_mem_Ioo hsp hh hu0 hu1 hv0 hv1).2],
            Bmem_mul hsb.c hg.1, Bmem_mul hsb.c hg.2⟩
  unfold evalCGradBoxQ
  split_ifs with hbad
  · exact ⟨by simpa using Bmem_mul hsb.c (Bmem_unitPos zero_le_one le_rfl),
      by simpa using Bmem_mul hsb.c (Bmem_unitPos zero_le_one le_rfl)⟩
  · have hq1 : (qLe (1, 1) uh || qLe (1, 1) vh) = true := by
      rw [Bool.or_eq_true, qLe_iff_le (by omega) hduh, qLe_iff_le (by omega) hdvh]
      simpa [qToReal] using hone
    have hhi1 : Bmem (evalCGradPtQ sb ppfTbl uh vh iuh ivh).1 sp.c_ell ∧
        Bmem (evalCGradPtQ sb ppfTbl uh vh iuh ivh).2 sp.c_ell := by
      unfold evalCGradPtQ
      split_ifs with h1 h2
      · exact ⟨by simpa using Bmem_mul hsb.c (Bmem_unitPos zero_le_one le_rfl),
          by simpa using Bmem_mul hsb.c (Bmem_unitPos zero_le_one le_rfl)⟩
      · exfalso
        rw [Bool.or_eq_true, qLe_iff_le hduh (by omega), qLe_iff_le hdvh (by omega)] at h2
        rw [show qToReal (0, 1) = 0 by unfold qToReal; norm_num] at h2
        rcases hone with huh1 | hvh1
        · rcases h2 with huh0 | hvh0
          · linarith
          · exact hbad (Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr
              ⟨(qLe_iff_le (by omega) hduh).mpr (by simpa [qToReal] using huh1),
               (qLe_iff_le hdvl (by omega)).mpr (by simpa [qToReal] using le_trans hlev hvh0)⟩)))
        · rcases h2 with huh0 | hvh0
          · exact hbad (Bool.or_eq_true_iff.mpr (Or.inl (Bool.and_eq_true_iff.mpr
              ⟨(qLe_iff_le hdul (by omega)).mpr (by simpa [qToReal] using le_trans hleu huh0),
               (qLe_iff_le (by omega) hdvh).mpr (by simpa [qToReal] using hvh1)⟩)))
          · linarith
      · exact ⟨hsb.c, hsb.c⟩
    obtain ⟨x0, y0, hx0, hy0, hmx0, hmy0⟩ := hpt_le ul vl iul ivl
    exact ⟨Bmem_hull hmx0 hhi1.1 ⟨le_trans (min_le_left _ _) hx0, le_max_right _ _⟩,
      Bmem_hull hmy0 hhi1.2 ⟨le_trans (min_le_left _ _) hy0, le_max_right _ _⟩⟩

lemma Bmem_evalLsbGradBoxQ_zero {rsbB ssbB : B} {rsb : ℝ}
    (hr0 : 0 < rsb) (hr1 : rsb < 1) (hrB : Bmem rsbB rsb)
    (hsB : Bmem ssbB (Real.sqrt (1 - rsb ^ 2)))
    {ppfTbl : Array (QPair × B)} (htbl : checkPpfTable ppfTbl = true)
    {ul uh vl vh : QPair} (iul iuh ivl ivh : Nat)
    (hdul : 0 < ul.2) (hdvl : 0 < vl.2)
    (hzero : qToReal ul ≤ 0 ∨ qToReal vl ≤ 0) :
    Bmem (evalLsbGradBoxQ rsbB ssbB ppfTbl ul uh vl vh iul iuh ivl ivh).1 0 ∧
    Bmem (evalLsbGradBoxQ rsbB ssbB ppfTbl ul uh vl vh iul iuh ivl ivh).2 0 := by
  have hpt_nn : ∀ (u v : QPair) (iu iv : Nat), ∃ x y, 0 ≤ x ∧ 0 ≤ y ∧
      Bmem (evalLsbGradPtQ rsbB ssbB ppfTbl u v iu iv).1 x ∧
      Bmem (evalLsbGradPtQ rsbB ssbB ppfTbl u v iu iv).2 y := by
    intro u v iu iv; unfold evalLsbGradPtQ
    split_ifs with h1 h2 h3
    · exact ⟨0, 0, le_rfl, le_rfl, Bmem_unitPos le_rfl zero_le_one, Bmem_unitPos le_rfl zero_le_one⟩
    · exact ⟨0, 0, le_rfl, le_rfl, Bmem_zero, Bmem_zero⟩
    · exact ⟨1, 1, zero_le_one, zero_le_one, Bmem_one, Bmem_one⟩
    · cases hlu : lookupPpf ppfTbl iu u with
      | none => exact ⟨0, 0, le_rfl, le_rfl, (fun h => by cases h), (fun h => by cases h)⟩
      | some xB =>
        cases hlv : lookupPpf ppfTbl iv v with
        | none => exact ⟨0, 0, le_rfl, le_rfl, (fun h => by cases h), (fun h => by cases h)⟩
        | some yB =>
          obtain ⟨_, _, hx⟩ := lookupPpf_sound htbl hlu
          obtain ⟨_, _, hy⟩ := lookupPpf_sound htbl hlv
          exact ⟨gaussCdf ((gaussInv (qToReal v) + rsb * gaussInv (qToReal u)) / Real.sqrt (1 - rsb ^ 2)),
            gaussCdf ((gaussInv (qToReal u) + rsb * gaussInv (qToReal v)) / Real.sqrt (1 - rsb ^ 2)),
            (gaussCdf_pos _).le, (gaussCdf_pos _).le,
            Bmem_PhiFast (Bmem_div (Bmem_add hy (Bmem_mul hrB hx)) hsB),
            Bmem_PhiFast (Bmem_div (Bmem_add hx (Bmem_mul hrB hy)) hsB)⟩
  unfold evalLsbGradBoxQ
  split_ifs with hbad
  · exact ⟨Bmem_unitPos le_rfl zero_le_one, Bmem_unitPos le_rfl zero_le_one⟩
  · have hq0 : (qLe ul (0, 1) || qLe vl (0, 1)) = true := by
      rw [Bool.or_eq_true, qLe_iff_le hdul (by omega), qLe_iff_le hdvl (by omega)]
      simpa [qToReal] using hzero
    have hlo0 : Bmem (evalLsbGradPtQ rsbB ssbB ppfTbl ul vl iul ivl).1 0 ∧
        Bmem (evalLsbGradPtQ rsbB ssbB ppfTbl ul vl iul ivl).2 0 := by
      unfold evalLsbGradPtQ
      split_ifs with h1
      · exact ⟨Bmem_unitPos le_rfl zero_le_one, Bmem_unitPos le_rfl zero_le_one⟩
      · exact ⟨Bmem_zero, Bmem_zero⟩
    obtain ⟨x1, y1, hx1, hy1, hmx1, hmy1⟩ := hpt_nn uh vh iuh ivh
    exact ⟨Bmem_hull hlo0.1 hmx1 ⟨min_le_left _ _, le_trans hx1 (le_max_right _ _)⟩,
      Bmem_hull hlo0.2 hmy1 ⟨min_le_left _ _, le_trans hy1 (le_max_right _ _)⟩⟩

lemma Bmem_evalLsbGradBoxQ_one {rsbB ssbB : B} {rsb : ℝ}
    (hr0 : 0 < rsb) (hr1 : rsb < 1) (hrB : Bmem rsbB rsb)
    (hsB : Bmem ssbB (Real.sqrt (1 - rsb ^ 2)))
    {ppfTbl : Array (QPair × B)} (htbl : checkPpfTable ppfTbl = true)
    {ul uh vl vh : QPair} (iul iuh ivl ivh : Nat)
    (hdul : 0 < ul.2) (hduh : 0 < uh.2) (hdvl : 0 < vl.2) (hdvh : 0 < vh.2)
    (hleu : qToReal ul ≤ qToReal uh) (hlev : qToReal vl ≤ qToReal vh)
    (hone : 1 ≤ qToReal uh ∨ 1 ≤ qToReal vh) :
    Bmem (evalLsbGradBoxQ rsbB ssbB ppfTbl ul uh vl vh iul iuh ivl ivh).1 1 ∧
    Bmem (evalLsbGradBoxQ rsbB ssbB ppfTbl ul uh vl vh iul iuh ivl ivh).2 1 := by
  have hpt_le : ∀ (u v : QPair) (iu iv : Nat), ∃ x y, x ≤ 1 ∧ y ≤ 1 ∧
      Bmem (evalLsbGradPtQ rsbB ssbB ppfTbl u v iu iv).1 x ∧
      Bmem (evalLsbGradPtQ rsbB ssbB ppfTbl u v iu iv).2 y := by
    intro u v iu iv; unfold evalLsbGradPtQ
    split_ifs with h1 h2 h3
    · exact ⟨1, 1, le_rfl, le_rfl, Bmem_unitPos zero_le_one le_rfl, Bmem_unitPos zero_le_one le_rfl⟩
    · exact ⟨0, 0, zero_le_one, zero_le_one, Bmem_zero, Bmem_zero⟩
    · exact ⟨1, 1, le_rfl, le_rfl, Bmem_one, Bmem_one⟩
    · cases hlu : lookupPpf ppfTbl iu u with
      | none => exact ⟨0, 0, zero_le_one, zero_le_one, (fun h => by cases h), (fun h => by cases h)⟩
      | some xB =>
        cases hlv : lookupPpf ppfTbl iv v with
        | none => exact ⟨0, 0, zero_le_one, zero_le_one, (fun h => by cases h), (fun h => by cases h)⟩
        | some yB =>
          obtain ⟨_, _, hx⟩ := lookupPpf_sound htbl hlu
          obtain ⟨_, _, hy⟩ := lookupPpf_sound htbl hlv
          exact ⟨gaussCdf ((gaussInv (qToReal v) + rsb * gaussInv (qToReal u)) / Real.sqrt (1 - rsb ^ 2)),
            gaussCdf ((gaussInv (qToReal u) + rsb * gaussInv (qToReal v)) / Real.sqrt (1 - rsb ^ 2)),
            (gaussCdf_lt_one _).le, (gaussCdf_lt_one _).le,
            Bmem_PhiFast (Bmem_div (Bmem_add hy (Bmem_mul hrB hx)) hsB),
            Bmem_PhiFast (Bmem_div (Bmem_add hx (Bmem_mul hrB hy)) hsB)⟩
  unfold evalLsbGradBoxQ
  split_ifs with hbad
  · exact ⟨Bmem_unitPos zero_le_one le_rfl, Bmem_unitPos zero_le_one le_rfl⟩
  · have hq1 : (qLe (1, 1) uh || qLe (1, 1) vh) = true := by
      rw [Bool.or_eq_true, qLe_iff_le (by omega) hduh, qLe_iff_le (by omega) hdvh]
      simpa [qToReal] using hone
    have hhi1 : Bmem (evalLsbGradPtQ rsbB ssbB ppfTbl uh vh iuh ivh).1 1 ∧
        Bmem (evalLsbGradPtQ rsbB ssbB ppfTbl uh vh iuh ivh).2 1 := by
      unfold evalLsbGradPtQ
      split_ifs with h1 h2
      · exact ⟨Bmem_unitPos zero_le_one le_rfl, Bmem_unitPos zero_le_one le_rfl⟩
      · exfalso
        rw [Bool.or_eq_true, qLe_iff_le hduh (by omega), qLe_iff_le hdvh (by omega)] at h2
        rw [show qToReal (0, 1) = 0 by unfold qToReal; norm_num] at h2
        rcases hone with huh1 | hvh1
        · rcases h2 with huh0 | hvh0
          · linarith
          · exact hbad (Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr
              ⟨(qLe_iff_le (by omega) hduh).mpr (by simpa [qToReal] using huh1),
               (qLe_iff_le hdvl (by omega)).mpr (by simpa [qToReal] using le_trans hlev hvh0)⟩)))
        · rcases h2 with huh0 | hvh0
          · exact hbad (Bool.or_eq_true_iff.mpr (Or.inl (Bool.and_eq_true_iff.mpr
              ⟨(qLe_iff_le hdul (by omega)).mpr (by simpa [qToReal] using le_trans hleu huh0),
               (qLe_iff_le (by omega) hdvh).mpr (by simpa [qToReal] using hvh1)⟩)))
          · linarith
      · exact ⟨Bmem_one, Bmem_one⟩
    obtain ⟨x0, y0, hx0, hy0, hmx0, hmy0⟩ := hpt_le ul vl iul ivl
    exact ⟨Bmem_hull hmx0 hhi1.1 ⟨le_trans (min_le_left _ _) hx0, le_max_right _ _⟩,
      Bmem_hull hmy0 hhi1.2 ⟨le_trans (min_le_left _ _) hy0, le_max_right _ _⟩⟩

/-! ## 2. Context Validity and Canonical Weights -/

/-- Opposite-sign and same-sign corner weights in `twoPtOp` for `k = -l` (`signKNeg = true`)
or `k = +l` (`signKNeg = false`). -/
noncomputable def wOppVal (r : ℝ) (signKNeg : Bool) : ℝ :=
  if signKNeg then (1 + r) / 4 else (1 - r) / 4

noncomputable def wSamVal (r : ℝ) (signKNeg : Bool) : ℝ :=
  if signKNeg then (1 - r) / 4 else (1 + r) / 4

lemma wOppVal_pos {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (signKNeg : Bool) :
    0 < wOppVal r signKNeg := by
  cases signKNeg <;> unfold wOppVal <;> simp <;> linarith

lemma wSamVal_pos {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (signKNeg : Bool) :
    0 < wSamVal r signKNeg := by
  cases signKNeg <;> unfold wSamVal <;> simp <;> linarith

lemma wOppVal_add_wSamVal (r : ℝ) (signKNeg : Bool) :
    2 * wOppVal r signKNeg + 2 * wSamVal r signKNeg = 1 := by
  cases signKNeg <;> unfold wOppVal wSamVal <;> simp <;> ring

lemma twoPtOp_eq_wOpp_wSam (r : ℝ) (Φ : ℝ → ℝ → ℝ) (signKNeg : Bool) (a b h l : ℝ) :
    twoPtOp r Φ a b h (if signKNeg then -l else l) =
      wOppVal r signKNeg * (Φ (a + h) (b - l) + Φ (a - h) (b + l)) +
      wSamVal r signKNeg * (Φ (a + h) (b + l) + Φ (a - h) (b - l)) - Φ a b := by
  cases signKNeg
  · unfold twoPtOp wOppVal wSamVal; simp; ring
  · unfold twoPtOp wOppVal wSamVal; simp [sub_neg_eq_add, sub_eq_add_neg]

/-- Bundled soundness invariants for a runtime `EllCtx`. -/
structure EllCtxValid (ctx : EllCtx) (sp : EllSpec) (signKNeg : Bool) : Prop where
  hsp : EllSpecValid sp
  hsb_sin : Real.sin (Real.pi * sp.r / 2) ≤ sp.r_sb
  hhess : EllGlobalHessPos sp
  hsb : EllSpecBMem ctx.sb sp
  hssb : Bmem ctx.ssb (Real.sqrt (1 - sp.r_sb ^ 2))
  hwOpp : Bmem ctx.wOpp (wOppVal sp.r signKNeg)
  hwSam : Bmem ctx.wSam (wSamVal sp.r signKNeg)
  htblR0 : ∃ th0B nR0, ctx.tblR0 = mkPlackettTable th0B nR0 ∧ Bmem th0B (Real.arcsin sp.r_ell0)
  htblSb : ∃ thSbB nSb, ctx.tblSb = mkPlackettTable thSbB nSb ∧ Bmem thSbB (Real.arcsin sp.r_sb)
  hppf : checkPpfTable ctx.ppfTbl = true

theorem mkEllCtx_valid {spQ : EllSpecQ} {signKNeg : Bool} {th0B thSbB : B} {nR0 nSb : Nat}
    {ppfTbl : Array (QPair × B)}
    (hsp : EllSpecValid (ellSpecQToReal spQ))
    (hsb_sin : Real.sin (Real.pi * (ellSpecQToReal spQ).r / 2) ≤ (ellSpecQToReal spQ).r_sb)
    (hhess : EllGlobalHessPos (ellSpecQToReal spQ))
    (hhdr : checkEllCtxHeader spQ th0B thSbB ppfTbl = true) :
    EllCtxValid (mkEllCtx spQ signKNeg th0B thSbB nR0 nSb ppfTbl) (ellSpecQToReal spQ) signKNeg := by
  unfold checkEllCtxHeader at hhdr
  simp only [Bool.and_eq_true] at hhdr
  obtain ⟨⟨hth0_chk, hthSb_chk⟩, hppf⟩ := hhdr
  have hsb := ellSpecBMem_mk spQ
  have hr0_1 : (ellSpecQToReal spQ).r_ell0 < 1 := lt_trans hsp.r0_lt_r1 hsp.r1_lt_one
  have hrsb_0 : 0 ≤ (ellSpecQToReal spQ).r_sb :=
    (lt_trans (lt_trans hsp.r0_pos hsp.r0_lt_r1) hsp.r1_lt_rsb).le
  have hth0 := (checkArcsinBracket_sound hsb.r0 hsp.r0_pos.le hr0_1 hth0_chk).2.2
  have hthSb := (checkArcsinBracket_sound hsb.rsb hrsb_0 hsp.rsb_lt_one hthSb_chk).2.2
  have hp1 : Bmem (B.scalePow2 (B.add B.one (mkEllSpecB spQ).r) (-2)) ((1 + (ellSpecQToReal spQ).r) / 4) := by
    have h := Bmem_scalePow2 (Bmem_add Bmem_one hsb.r) (-2)
    rwa [show (1 + (ellSpecQToReal spQ).r) * (2 : ℝ) ^ (-2 : Int) = (1 + (ellSpecQToReal spQ).r) / 4 by
      norm_num; ring] at h
  have hp0 : Bmem (B.scalePow2 (B.sub B.one (mkEllSpecB spQ).r) (-2)) ((1 - (ellSpecQToReal spQ).r) / 4) := by
    have h := Bmem_scalePow2 (Bmem_sub Bmem_one hsb.r) (-2)
    rwa [show (1 - (ellSpecQToReal spQ).r) * (2 : ℝ) ^ (-2 : Int) = (1 - (ellSpecQToReal spQ).r) / 4 by
      norm_num; ring] at h
  exact
    { hsp := hsp
      hsb_sin := hsb_sin
      hhess := hhess
      hsb := hsb
      hssb := Bmem_sqrt (Bmem_sub Bmem_one (Bmem_sq hsb.rsb))
      hwOpp := by cases signKNeg <;> simp [mkEllCtx, wOppVal, hp0, hp1]
      hwSam := by cases signKNeg <;> simp [mkEllCtx, wSamVal, hp0, hp1]
      htblR0 := ⟨th0B, nR0, rfl, hth0⟩
      htblSb := ⟨thSbB, nSb, rfl, hthSb⟩
      hppf := hppf }

/-! ## 3. Rule 1 (`pruned`): Exact Rational Box Propagation Soundness -/

def Box4Q.denPos (b : Box4Q) : Prop :=
  0 < b.upl.2 ∧ 0 < b.uph.2 ∧ 0 < b.uml.2 ∧ 0 < b.umh.2 ∧
  0 < b.vpl.2 ∧ 0 < b.vph.2 ∧ 0 < b.vml.2 ∧ 0 < b.vmh.2

def SlabBoundsQ.denPos (sb : SlabBoundsQ) : Prop :=
  0 < sb.aLo.2 ∧ 0 < sb.aHi.2 ∧ 0 < sb.bLo.2 ∧ 0 < sb.bHi.2 ∧
  0 < sb.twoHMin.2 ∧ 0 < sb.twoHMax.2 ∧ 0 < sb.twoLMin.2 ∧ 0 < sb.twoLMax.2

def InBox4Q (b : Box4Q) (up um vp vm : ℝ) : Prop :=
  qToReal b.upl ≤ up ∧ up ≤ qToReal b.uph ∧
  qToReal b.uml ≤ um ∧ um ≤ qToReal b.umh ∧
  qToReal b.vpl ≤ vp ∧ vp ≤ qToReal b.vph ∧
  qToReal b.vml ≤ vm ∧ vm ≤ qToReal b.vmh

def InSlab (sb : SlabBoundsQ) (a b h l : ℝ) : Prop :=
  qToReal sb.aLo ≤ a ∧ a ≤ qToReal sb.aHi ∧
  qToReal sb.bLo ≤ b ∧ b ≤ qToReal sb.bHi ∧
  qToReal sb.twoHMin ≤ 2 * h ∧ 2 * h ≤ qToReal sb.twoHMax ∧
  qToReal sb.twoLMin ≤ 2 * l ∧ 2 * l ≤ qToReal sb.twoLMax ∧
  0 ≤ h ∧ 0 ≤ l ∧ a ≤ b ∧ a + b ≤ 1 ∧
  a + h ∈ Icc (0 : ℝ) 1 ∧ a - h ∈ Icc (0 : ℝ) 1 ∧
  b + l ∈ Icc (0 : ℝ) 1 ∧ b - l ∈ Icc (0 : ℝ) 1

lemma propBox2D_denPos {al ah bl bh : QPair}
    (h1 : 0 < al.2) (h2 : 0 < ah.2) (h3 : 0 < bl.2) (h4 : 0 < bh.2) :
    let p := propBox2D al ah bl bh
    0 < p.1.2 ∧ 0 < p.2.1.2 ∧ 0 < p.2.2.1.2 ∧ 0 < p.2.2.2.2 := by
  dsimp only [propBox2D]
  have h1d : 0 < ((1, 1) : QPair).2 := by omega
  have hbl1 := qMax_den_pos h3 h1
  have hah1 := qMin_den_pos h2 h4
  have hah2 := qMin_den_pos hah1 (qSub_den_pos h1d hbl1)
  have hbh2 := qMin_den_pos h4 (qSub_den_pos h1d h1)
  exact ⟨h1, hah2, hbl1, hbh2⟩

lemma propBox2D_sound {al ah bl bh : QPair}
    (h1 : 0 < al.2) (h2 : 0 < ah.2) (h3 : 0 < bl.2) (h4 : 0 < bh.2)
    {a b : ℝ} (ha1 : qToReal al ≤ a) (ha2 : a ≤ qToReal ah)
    (hb1 : qToReal bl ≤ b) (hb2 : b ≤ qToReal bh)
    (hab : a ≤ b) (hsum : a + b ≤ 1) :
    let p := propBox2D al ah bl bh
    qToReal p.1 ≤ a ∧ a ≤ qToReal p.2.1 ∧ qToReal p.2.2.1 ≤ b ∧ b ≤ qToReal p.2.2.2 := by
  dsimp only [propBox2D]
  have h1d : 0 < ((1, 1) : QPair).2 := by omega
  have hbl1_d := qMax_den_pos h3 h1
  have hah1_d := qMin_den_pos h2 h4
  have hbl1 : qToReal (qMax bl al) ≤ b := by
    rw [qMax_toReal h3 h1]; exact max_le hb1 (le_trans ha1 hab)
  have hah1 : a ≤ qToReal (qMin ah bh) := by
    rw [qMin_toReal h2 h4]; exact le_min ha2 (le_trans hab hb2)
  have hah2 : a ≤ qToReal (qMin (qMin ah bh) (qSub (1, 1) (qMax bl al))) := by
    rw [qMin_toReal hah1_d (qSub_den_pos h1d hbl1_d), qSub_toReal h1d hbl1_d]
    have h1r : qToReal (1, 1) = 1 := by unfold qToReal; norm_num
    rw [h1r]; exact le_min hah1 (by linarith)
  have hbh2 : b ≤ qToReal (qMin bh (qSub (1, 1) al)) := by
    rw [qMin_toReal h4 (qSub_den_pos h1d h1), qSub_toReal h1d h1]
    have h1r : qToReal (1, 1) = 1 := by unfold qToReal; norm_num
    rw [h1r]; exact le_min hb2 (by linarith)
  exact ⟨ha1, hah2, hbl1, hbh2⟩

lemma propBox4DStep_denPos {sb : SlabBoundsQ} {b : Box4Q}
    (hsb : sb.denPos) (hb : b.denPos) : (propBox4DStep sb b).denPos := by
  obtain ⟨haL, haH, hbL, hbH, hhL, hhH, hlL, hlH⟩ := hsb
  obtain ⟨hupl, huph, huml, humh, hvpl, hvph, hvml, hvmh⟩ := hb
  unfold propBox4DStep; dsimp only [Box4Q.denPos]
  have h2d : 0 < ((2, 1) : QPair).2 := by omega
  set upl1 := qMax b.upl (qAdd b.uml sb.twoHMin)
  have d1 : 0 < upl1.2 := qMax_den_pos hupl (qAdd_den_pos huml hhL)
  set umh1 := qMin b.umh (qSub b.uph sb.twoHMin)
  have d2 : 0 < umh1.2 := qMin_den_pos humh (qSub_den_pos huph hhL)
  set uph1 := qMin b.uph (qAdd umh1 sb.twoHMax)
  have d3 : 0 < uph1.2 := qMin_den_pos huph (qAdd_den_pos d2 hhH)
  set uml1 := qMax b.uml (qSub upl1 sb.twoHMax)
  have d4 : 0 < uml1.2 := qMax_den_pos huml (qSub_den_pos d1 hhH)
  set vpl1 := qMax b.vpl (qAdd b.vml sb.twoLMin)
  have d5 : 0 < vpl1.2 := qMax_den_pos hvpl (qAdd_den_pos hvml hlL)
  set vmh1 := qMin b.vmh (qSub b.vph sb.twoLMin)
  have d6 : 0 < vmh1.2 := qMin_den_pos hvmh (qSub_den_pos hvph hlL)
  set vph1 := qMin b.vph (qAdd vmh1 sb.twoLMax)
  have d7 : 0 < vph1.2 := qMin_den_pos hvph (qAdd_den_pos d6 hlH)
  set vml1 := qMax b.vml (qSub vpl1 sb.twoLMax)
  have d8 : 0 < vml1.2 := qMax_den_pos hvml (qSub_den_pos d5 hlH)
  set upl2 := qMax upl1 (qSub (qDouble sb.aLo) umh1)
  have d9 : 0 < upl2.2 := qMax_den_pos d1 (qSub_den_pos (qDouble_den_pos haL) d2)
  set uml2 := qMax uml1 (qSub (qDouble sb.aLo) uph1)
  have d10 : 0 < uml2.2 := qMax_den_pos d4 (qSub_den_pos (qDouble_den_pos haL) d3)
  set uph2 := qMin uph1 (qSub (qDouble sb.aHi) uml2)
  have d11 : 0 < uph2.2 := qMin_den_pos d3 (qSub_den_pos (qDouble_den_pos haH) d10)
  set umh2 := qMin umh1 (qSub (qDouble sb.aHi) upl2)
  have d12 : 0 < umh2.2 := qMin_den_pos d2 (qSub_den_pos (qDouble_den_pos haH) d9)
  set vpl2 := qMax vpl1 (qSub (qDouble sb.bLo) vmh1)
  have d13 : 0 < vpl2.2 := qMax_den_pos d5 (qSub_den_pos (qDouble_den_pos hbL) d6)
  set vml2 := qMax vml1 (qSub (qDouble sb.bLo) vph1)
  have d14 : 0 < vml2.2 := qMax_den_pos d8 (qSub_den_pos (qDouble_den_pos hbL) d7)
  set vph2 := qMin vph1 (qSub (qDouble sb.bHi) vml2)
  have d15 : 0 < vph2.2 := qMin_den_pos d7 (qSub_den_pos (qDouble_den_pos hbH) d14)
  set vmh2 := qMin vmh1 (qSub (qDouble sb.bHi) vpl2)
  have d16 : 0 < vmh2.2 := qMin_den_pos d6 (qSub_den_pos (qDouble_den_pos hbH) d13)
  set vsumHi := qAdd vph2 vmh2
  have dv : 0 < vsumHi.2 := qAdd_den_pos d15 d16
  set uph3 := qMin uph2 (qSub vsumHi uml2)
  have d17 : 0 < uph3.2 := qMin_den_pos d11 (qSub_den_pos dv d10)
  set umh3 := qMin umh2 (qSub vsumHi upl2)
  have d18 : 0 < umh3.2 := qMin_den_pos d12 (qSub_den_pos dv d9)
  set usumLo := qAdd upl2 uml2
  have du : 0 < usumLo.2 := qAdd_den_pos d9 d10
  set vpl3 := qMax vpl2 (qSub usumLo vmh2)
  have d19 : 0 < vpl3.2 := qMax_den_pos d13 (qSub_den_pos du d16)
  set vml3 := qMax vml2 (qSub usumLo vph2)
  have d20 : 0 < vml3.2 := qMax_den_pos d14 (qSub_den_pos du d15)
  have d21 := qMin_den_pos d17 (qSub_den_pos (qSub_den_pos (qSub_den_pos h2d d10) d19) d20)
  have d22 := qMin_den_pos d18 (qSub_den_pos (qSub_den_pos (qSub_den_pos h2d d9) d19) d20)
  have d23 := qMin_den_pos d15 (qSub_den_pos (qSub_den_pos h2d du) d20)
  have d24 := qMin_den_pos d16 (qSub_den_pos (qSub_den_pos h2d du) d19)
  exact ⟨d9, d21, d10, d22, d19, d23, d20, d24⟩

lemma propBox4D_denPos {sb : SlabBoundsQ} {b : Box4Q}
    (hsb : sb.denPos) (hb : b.denPos) : (propBox4D sb b).denPos :=
  propBox4DStep_denPos hsb (propBox4DStep_denPos hsb (propBox4DStep_denPos hsb hb))

lemma propBox4DStep_sound {sb : SlabBoundsQ} {b0 : Box4Q}
    (hsb_d : sb.denPos) (hb_d : b0.denPos)
    {a b h l : ℝ} (hslab : InSlab sb a b h l)
    (hmem : InBox4Q b0 (a + h) (a - h) (b + l) (b - l)) :
    InBox4Q (propBox4DStep sb b0) (a + h) (a - h) (b + l) (b - l) := by
  obtain ⟨haL, haH, hbL, hbH, hhL, hhH, hlL, hlH⟩ := hsb_d
  obtain ⟨hupl, huph, huml, humh, hvpl, hvph, hvml, hvmh⟩ := hb_d
  obtain ⟨sa1, sa2, sb1, sb2, sh1, sh2, sl1, sl2, _, _, hab, hsum, _, _, _, _⟩ := hslab
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8⟩ := hmem
  set up := a + h; set um := a - h; set vp := b + l; set vm := b - l
  have h2a : up + um = 2 * a := by dsimp [up, um]; ring
  have h2b : vp + vm = 2 * b := by dsimp [vp, vm]; ring
  have h2h : up - um = 2 * h := by dsimp [up, um]; ring
  have h2l : vp - vm = 2 * l := by dsimp [vp, vm]; ring
  have hq2 : qToReal ((2, 1) : QPair) = 2 := by unfold qToReal; norm_num
  -- Mirror every single tightening step of `propBox4DStep`!
  unfold propBox4DStep; dsimp only [InBox4Q]
  have d2aL := qDouble_den_pos haL; have d2aH := qDouble_den_pos haH
  have d2bL := qDouble_den_pos hbL; have d2bH := qDouble_den_pos hbH
  have r2aL := qDouble_toReal haL; have r2aH := qDouble_toReal haH
  have r2bL := qDouble_toReal hbL; have r2bH := qDouble_toReal hbH
  -- Step 1: h and l bounds
  set upl1 := qMax b0.upl (qAdd b0.uml sb.twoHMin)
  have dupl1 := qMax_den_pos hupl (qAdd_den_pos huml hhL)
  have mupl1 : qToReal upl1 ≤ up := by
    rw [qMax_toReal hupl (qAdd_den_pos huml hhL), qAdd_toReal huml hhL]; exact max_le m1 (by linarith)
  set umh1 := qMin b0.umh (qSub b0.uph sb.twoHMin)
  have dumh1 := qMin_den_pos humh (qSub_den_pos huph hhL)
  have mumh1 : um ≤ qToReal umh1 := by
    rw [qMin_toReal humh (qSub_den_pos huph hhL), qSub_toReal huph hhL]; exact le_min m4 (by linarith)
  set uph1 := qMin b0.uph (qAdd umh1 sb.twoHMax)
  have duph1 := qMin_den_pos huph (qAdd_den_pos dumh1 hhH)
  have muph1 : up ≤ qToReal uph1 := by
    rw [qMin_toReal huph (qAdd_den_pos dumh1 hhH), qAdd_toReal dumh1 hhH]; exact le_min m2 (by linarith)
  set uml1 := qMax b0.uml (qSub upl1 sb.twoHMax)
  have duml1 := qMax_den_pos huml (qSub_den_pos dupl1 hhH)
  have muml1 : qToReal uml1 ≤ um := by
    rw [qMax_toReal huml (qSub_den_pos dupl1 hhH), qSub_toReal dupl1 hhH]; exact max_le m3 (by linarith)
  set vpl1 := qMax b0.vpl (qAdd b0.vml sb.twoLMin)
  have dvpl1 := qMax_den_pos hvpl (qAdd_den_pos hvml hlL)
  have mvpl1 : qToReal vpl1 ≤ vp := by
    rw [qMax_toReal hvpl (qAdd_den_pos hvml hlL), qAdd_toReal hvml hlL]; exact max_le m5 (by linarith)
  set vmh1 := qMin b0.vmh (qSub b0.vph sb.twoLMin)
  have dvmh1 := qMin_den_pos hvmh (qSub_den_pos hvph hlL)
  have mvmh1 : vm ≤ qToReal vmh1 := by
    rw [qMin_toReal hvmh (qSub_den_pos hvph hlL), qSub_toReal hvph hlL]; exact le_min m8 (by linarith)
  set vph1 := qMin b0.vph (qAdd vmh1 sb.twoLMax)
  have dvph1 := qMin_den_pos hvph (qAdd_den_pos dvmh1 hlH)
  have mvph1 : vp ≤ qToReal vph1 := by
    rw [qMin_toReal hvph (qAdd_den_pos dvmh1 hlH), qAdd_toReal dvmh1 hlH]; exact le_min m6 (by linarith)
  set vml1 := qMax b0.vml (qSub vpl1 sb.twoLMax)
  have dvml1 := qMax_den_pos hvml (qSub_den_pos dvpl1 hlH)
  have mvml1 : qToReal vml1 ≤ vm := by
    rw [qMax_toReal hvml (qSub_den_pos dvpl1 hlH), qSub_toReal dvpl1 hlH]; exact max_le m7 (by linarith)
  -- Step 2: a and b bounds
  set upl2 := qMax upl1 (qSub (qDouble sb.aLo) umh1)
  have dupl2 := qMax_den_pos dupl1 (qSub_den_pos d2aL dumh1)
  have mupl2 : qToReal upl2 ≤ up := by
    rw [qMax_toReal dupl1 (qSub_den_pos d2aL dumh1), qSub_toReal d2aL dumh1, r2aL]
    exact max_le mupl1 (by linarith)
  set uml2 := qMax uml1 (qSub (qDouble sb.aLo) uph1)
  have duml2 := qMax_den_pos duml1 (qSub_den_pos d2aL duph1)
  have muml2 : qToReal uml2 ≤ um := by
    rw [qMax_toReal duml1 (qSub_den_pos d2aL duph1), qSub_toReal d2aL duph1, r2aL]
    exact max_le muml1 (by linarith)
  set uph2 := qMin uph1 (qSub (qDouble sb.aHi) uml2)
  have duph2 := qMin_den_pos duph1 (qSub_den_pos d2aH duml2)
  have muph2 : up ≤ qToReal uph2 := by
    rw [qMin_toReal duph1 (qSub_den_pos d2aH duml2), qSub_toReal d2aH duml2, r2aH]
    exact le_min muph1 (by linarith)
  set umh2 := qMin umh1 (qSub (qDouble sb.aHi) upl2)
  have dumh2 := qMin_den_pos dumh1 (qSub_den_pos d2aH dupl2)
  have mumh2 : um ≤ qToReal umh2 := by
    rw [qMin_toReal dumh1 (qSub_den_pos d2aH dupl2), qSub_toReal d2aH dupl2, r2aH]
    exact le_min mumh1 (by linarith)
  set vpl2 := qMax vpl1 (qSub (qDouble sb.bLo) vmh1)
  have dvpl2 := qMax_den_pos dvpl1 (qSub_den_pos d2bL dvmh1)
  have mvpl2 : qToReal vpl2 ≤ vp := by
    rw [qMax_toReal dvpl1 (qSub_den_pos d2bL dvmh1), qSub_toReal d2bL dvmh1, r2bL]
    exact max_le mvpl1 (by linarith)
  set vml2 := qMax vml1 (qSub (qDouble sb.bLo) vph1)
  have dvml2 := qMax_den_pos dvml1 (qSub_den_pos d2bL dvph1)
  have mvml2 : qToReal vml2 ≤ vm := by
    rw [qMax_toReal dvml1 (qSub_den_pos d2bL dvph1), qSub_toReal d2bL dvph1, r2bL]
    exact max_le mvml1 (by linarith)
  set vph2 := qMin vph1 (qSub (qDouble sb.bHi) vml2)
  have dvph2 := qMin_den_pos dvph1 (qSub_den_pos d2bH dvml2)
  have mvph2 : vp ≤ qToReal vph2 := by
    rw [qMin_toReal dvph1 (qSub_den_pos d2bH dvml2), qSub_toReal d2bH dvml2, r2bH]
    exact le_min mvph1 (by linarith)
  set vmh2 := qMin vmh1 (qSub (qDouble sb.bHi) vpl2)
  have dvmh2 := qMin_den_pos dvmh1 (qSub_den_pos d2bH dvpl2)
  have mvmh2 : vm ≤ qToReal vmh2 := by
    rw [qMin_toReal dvmh1 (qSub_den_pos d2bH dvpl2), qSub_toReal d2bH dvpl2, r2bH]
    exact le_min mvmh1 (by linarith)
  -- Step 3: a ≤ b (`up + um ≤ vp + vm`) and a + b ≤ 1 (`up + um + vp + vm ≤ 2`)
  set vsumHi := qAdd vph2 vmh2
  have dvsumHi := qAdd_den_pos dvph2 dvmh2
  have rvsumHi : qToReal vsumHi = qToReal vph2 + qToReal vmh2 := qAdd_toReal dvph2 dvmh2
  set uph3 := qMin uph2 (qSub vsumHi uml2)
  have duph3 := qMin_den_pos duph2 (qSub_den_pos dvsumHi duml2)
  have muph3 : up ≤ qToReal uph3 := by
    rw [qMin_toReal duph2 (qSub_den_pos dvsumHi duml2), qSub_toReal dvsumHi duml2, rvsumHi]
    exact le_min muph2 (by linarith)
  set umh3 := qMin umh2 (qSub vsumHi upl2)
  have dumh3 := qMin_den_pos dumh2 (qSub_den_pos dvsumHi dupl2)
  have mumh3 : um ≤ qToReal umh3 := by
    rw [qMin_toReal dumh2 (qSub_den_pos dvsumHi dupl2), qSub_toReal dvsumHi dupl2, rvsumHi]
    exact le_min mumh2 (by linarith)
  set usumLo := qAdd upl2 uml2
  have dusumLo := qAdd_den_pos dupl2 duml2
  have rusumLo : qToReal usumLo = qToReal upl2 + qToReal uml2 := qAdd_toReal dupl2 duml2
  set vpl3 := qMax vpl2 (qSub usumLo vmh2)
  have dvpl3 := qMax_den_pos dvpl2 (qSub_den_pos dusumLo dvmh2)
  have mvpl3 : qToReal vpl3 ≤ vp := by
    rw [qMax_toReal dvpl2 (qSub_den_pos dusumLo dvmh2), qSub_toReal dusumLo dvmh2, rusumLo]
    exact max_le mvpl2 (by linarith)
  set vml3 := qMax vml2 (qSub usumLo vph2)
  have dvml3 := qMax_den_pos dvml2 (qSub_den_pos dusumLo dvph2)
  have mvml3 : qToReal vml3 ≤ vm := by
    rw [qMax_toReal dvml2 (qSub_den_pos dusumLo dvph2), qSub_toReal dusumLo dvph2, rusumLo]
    exact max_le mvml2 (by linarith)
  have muph4 : up ≤ qToReal (qMin uph3 (qSub (qSub (qSub (2, 1) uml2) vpl3) vml3)) := by
    have da := qSub_den_pos (by omega : 0 < ((2, 1) : QPair).2) duml2
    have db := qSub_den_pos da dvpl3
    have dc := qSub_den_pos db dvml3
    rw [qMin_toReal duph3 dc, qSub_toReal db dvml3, qSub_toReal da dvpl3, qSub_toReal (by omega) duml2, hq2]
    exact le_min muph3 (by linarith)
  have mumh4 : um ≤ qToReal (qMin umh3 (qSub (qSub (qSub (2, 1) upl2) vpl3) vml3)) := by
    have da := qSub_den_pos (by omega : 0 < ((2, 1) : QPair).2) dupl2
    have db := qSub_den_pos da dvpl3
    have dc := qSub_den_pos db dvml3
    rw [qMin_toReal dumh3 dc, qSub_toReal db dvml3, qSub_toReal da dvpl3, qSub_toReal (by omega) dupl2, hq2]
    exact le_min mumh3 (by linarith)
  have mvph4 : vp ≤ qToReal (qMin vph2 (qSub (qSub (2, 1) usumLo) vml3)) := by
    have da := qSub_den_pos (by omega : 0 < ((2, 1) : QPair).2) dusumLo
    have db := qSub_den_pos da dvml3
    rw [qMin_toReal dvph2 db, qSub_toReal da dvml3, qSub_toReal (by omega) dusumLo, hq2, rusumLo]
    exact le_min mvph2 (by linarith)
  have mvmh4 : vm ≤ qToReal (qMin vmh2 (qSub (qSub (2, 1) usumLo) vpl3)) := by
    have da := qSub_den_pos (by omega : 0 < ((2, 1) : QPair).2) dusumLo
    have db := qSub_den_pos da dvpl3
    rw [qMin_toReal dvmh2 db, qSub_toReal da dvpl3, qSub_toReal (by omega) dusumLo, hq2, rusumLo]
    exact le_min mvmh2 (by linarith)
  exact ⟨mupl2, muph4, muml2, mumh4, mvpl3, mvph4, mvml3, mvmh4⟩

lemma propBox4D_sound {sb : SlabBoundsQ} {b0 : Box4Q}
    (hsb_d : sb.denPos) (hb_d : b0.denPos)
    {a b h l : ℝ} (hslab : InSlab sb a b h l)
    (hmem : InBox4Q b0 (a + h) (a - h) (b + l) (b - l)) :
    InBox4Q (propBox4D sb b0) (a + h) (a - h) (b + l) (b - l) := by
  have hb1 := propBox4DStep_denPos hsb_d hb_d
  have hb2 := propBox4DStep_denPos hsb_d hb1
  exact propBox4DStep_sound hsb_d hb2 hslab
    (propBox4DStep_sound hsb_d hb1 hslab (propBox4DStep_sound hsb_d hb_d hslab hmem))

lemma Box4Q.isEmpty_sound {b : Box4Q} {up um vp vm : ℝ}
    (hempty : b.isEmpty = true) (hmem : InBox4Q b up um vp vm) : False := by
  unfold Box4Q.isEmpty at hempty
  simp only [Bool.or_eq_true] at hempty
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8⟩ := hmem
  rcases hempty with ((h | h) | h) | h
  · linarith [qLt_sound h]
  · linarith [qLt_sound h]
  · linarith [qLt_sound h]
  · linarith [qLt_sound h]

/-! ## 4. Rule 2 (`sbFast`, `sbMono`, `sbMVT`): Sheppard–Borell Dominance -/

/-- Whenever `Φ̂(a, b) - ε ≤ Λ_{-r_sb}(a, b)` at the center `(a, b)`, `twoPtOp ≥ 0` holds
automatically for ALL steps `(h, k)` by Lemma 6.3 (`sheppard_borell_two_point`)! -/
theorem twoPtOp_ellPhiTilde_nonneg_of_sb_dom {sp : EllSpec} (hsp : EllSpecValid sp)
    (hsb : Real.sin (Real.pi * sp.r / 2) ≤ sp.r_sb)
    {a b h k : ℝ} (hap : a + h ∈ Icc (0 : ℝ) 1) (ham : a - h ∈ Icc (0 : ℝ) 1)
    (hbp : b + k ∈ Icc (0 : ℝ) 1) (hbm : b - k ∈ Icc (0 : ℝ) 1)
    (hdom : ellPhiHat sp a b - sp.eps ≤ gaussLambda (-sp.r_sb) a b) :
    0 ≤ twoPtOp sp.r (ellPhiTilde sp) a b h k := by
  have hcenter : ellPhiTilde sp a b = gaussLambda (-sp.r_sb) a b := max_eq_right hdom
  have hsb_ineq := (sheppard_borell_two_point hsp.r_pos
    (lt_trans hsp.r_lt_r0 (lt_trans hsp.r0_lt_r1 hsp.r1_lt_one))
    hsb hsp.rsb_lt_one).twoPt_nonneg a b h k hap ham hbp hbm
  have hge : ∀ u v, gaussLambda (-sp.r_sb) u v ≤ ellPhiTilde sp u v := fun u v => le_max_right _ _
  have hw1 : 0 ≤ (1 + sp.r) / 4 := by linarith [hsp.r_pos]
  have hw2 : 0 ≤ (1 - sp.r) / 4 := by linarith [hsp.r_lt_r0, hsp.r0_lt_r1, hsp.r1_lt_one]
  unfold twoPtOp at hsb_ineq ⊢
  rw [hcenter]
  have h1 := hge (a + h) (b + k); have h2 := hge (a - h) (b - k)
  have h3 := hge (a + h) (b - k); have h4 := hge (a - h) (b + k)
  nlinarith

/-- Whenever `ellPhiTilde(a, b) = ellPhiHat(a, b) - eps` AND `0 ≤ twoPtOp r (ellPhiHat) a b h k`,
`0 ≤ twoPtOp r (ellPhiTilde) a b h k`; combined with `twoPtOp_ellPhiTilde_nonneg_of_sb_dom`,
proving `0 ≤ twoPtOp r (ellPhiHat) a b h k` ALWAYS suffices for `ellPhiTilde`! -/
theorem twoPtOp_ellPhiTilde_nonneg_of_phiHat {sp : EllSpec} (hsp : EllSpecValid sp)
    (hsb : Real.sin (Real.pi * sp.r / 2) ≤ sp.r_sb)
    {a b h k : ℝ} (hap : a + h ∈ Icc (0 : ℝ) 1) (ham : a - h ∈ Icc (0 : ℝ) 1)
    (hbp : b + k ∈ Icc (0 : ℝ) 1) (hbm : b - k ∈ Icc (0 : ℝ) 1)
    (hhat : 0 ≤ twoPtOp sp.r (ellPhiHat sp) a b h k) :
    0 ≤ twoPtOp sp.r (ellPhiTilde sp) a b h k := by
  by_cases hdom : ellPhiHat sp a b - sp.eps ≤ gaussLambda (-sp.r_sb) a b
  · exact twoPtOp_ellPhiTilde_nonneg_of_sb_dom hsp hsb hap ham hbp hbm hdom
  · push Not at hdom
    have hcenter : ellPhiTilde sp a b = ellPhiHat sp a b - sp.eps := max_eq_left hdom.le
    have hge : ∀ u v, ellPhiHat sp u v - sp.eps ≤ ellPhiTilde sp u v := fun u v => le_max_left _ _
    have hw1 : 0 ≤ (1 + sp.r) / 4 := by linarith [hsp.r_pos]
    have hw2 : 0 ≤ (1 - sp.r) / 4 := by linarith [hsp.r_lt_r0, hsp.r0_lt_r1, hsp.r1_lt_one]
    unfold twoPtOp at hhat ⊢
    rw [hcenter]
    have h1 := hge (a + h) (b + k); have h2 := hge (a - h) (b - k)
    have h3 := hge (a + h) (b - k); have h4 := hge (a - h) (b + k)
    nlinarith

theorem checkSBFast_sound {sb : EllSpecB} {sp : EllSpec} (hsp : EllSpecValid sp)
    (hsb : EllSpecBMem sb sp) {ah bh : QPair} (hah_d : 0 < ah.2) (hbh_d : 0 < bh.2)
    (hchk : checkSBFast sb ah bh = true)
    {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1)
    (hah : a ≤ qToReal ah) (hbh : b ≤ qToReal bh) :
    ellPhiHat sp a b - sp.eps ≤ gaussLambda (-sp.r_sb) a b := by
  unfold checkSBFast at hchk
  have hm0 : Bmem (qToB (qM0 ah bh)) (max 0 (qToReal ah + qToReal bh - 1)) := by
    rw [← qM0_toReal hah_d hbh_d]; exact Bmem_qToB (qM0 ah bh)
  have hval := B.nonpos_sound hchk (Bmem_sub (Bmem_add (Bmem_mul hsb.c (Bmem_qToB ah))
    (Bmem_mul hsb.c0 hm0)) hsb.eps)
  have hF : ellF sp a b ≤ a := (ellF_bounds hsp ha hb).2.2.1
  have hM : max (0 : ℝ) (a + b - 1) ≤ max 0 (qToReal ah + qToReal bh - 1) :=
    max_le_max_left 0 (by linarith)
  have hrsb : |-sp.r_sb| < 1 := by
    rw [abs_neg, abs_of_pos (lt_trans (lt_trans hsp.r0_pos hsp.r0_lt_r1) hsp.r1_lt_rsb)]
    exact hsp.rsb_lt_one
  have hL : 0 ≤ gaussLambda (-sp.r_sb) a b := (gaussLambda_mem_Icc hrsb ha hb).1
  unfold ellPhiHat
  nlinarith [hsp.c_pos, hsp.c_lt_one]

theorem checkSBMono_sound {ctx : EllCtx} {sp : EllSpec} {signKNeg : Bool}
    (hc : EllCtxValid ctx sp signKNeg)
    {al ah bl bh : QPair} (hdal : 0 < al.2) (hdah : 0 < ah.2) (hdbl : 0 < bl.2) (hdbh : 0 < bh.2)
    (hal0 : 0 ≤ qToReal al) (hah1 : qToReal ah ≤ 1)
    (hbl0 : 0 ≤ qToReal bl) (hbh1 : qToReal bh ≤ 1)
    {iah ibh ial ibl : Nat} {thAhBh : B} {nEx : Nat}
    (hchk : checkSBMono ctx al ah bl bh iah ibh ial ibl thAhBh nEx = true)
    {a b : ℝ} (ha : a ∈ Icc (qToReal al) (qToReal ah)) (hb : b ∈ Icc (qToReal bl) (qToReal bh)) :
    ellPhiHat sp a b - sp.eps ≤ gaussLambda (-sp.r_sb) a b := by
  have hal_mem : qToReal al ∈ Icc (0 : ℝ) 1 := ⟨hal0, le_trans (le_trans ha.1 ha.2) hah1⟩
  have hah_mem : qToReal ah ∈ Icc (0 : ℝ) 1 := ⟨le_trans hal0 (le_trans ha.1 ha.2), hah1⟩
  have hbl_mem : qToReal bl ∈ Icc (0 : ℝ) 1 := ⟨hbl0, le_trans (le_trans hb.1 hb.2) hbh1⟩
  have hbh_mem : qToReal bh ∈ Icc (0 : ℝ) 1 := ⟨le_trans hbl0 (le_trans hb.1 hb.2), hbh1⟩
  have ha01 : a ∈ Icc (0 : ℝ) 1 := ⟨le_trans hal0 ha.1, le_trans ha.2 hah1⟩
  have hb01 : b ∈ Icc (0 : ℝ) 1 := ⟨le_trans hbl0 hb.1, le_trans hb.2 hbh1⟩
  have hF_mono : ellF sp a b ≤ ellF sp (qToReal ah) (qToReal bh) := by
    have hlip := coordOneLipschitzOn01_ellF hc.hsp hc.hhess
    have h1 := (hlip.1 a (qToReal ah) b ha01 hah_mem ha.2 hb01).1
    have h2 := (hlip.2 (qToReal ah) b (qToReal bh) hah_mem hb01 hbh_mem hb.2).1
    linarith
  have hM_mono : max (0 : ℝ) (a + b - 1) ≤ max 0 (qToReal ah + qToReal bh - 1) :=
    max_le_max_left 0 (by linarith [ha.2, hb.2])
  have hrsb_0 : 0 < sp.r_sb := lt_trans (lt_trans hc.hsp.r0_pos hc.hsp.r0_lt_r1) hc.hsp.r1_lt_rsb
  have hrsb : |-sp.r_sb| < 1 := by rw [abs_neg, abs_of_pos hrsb_0]; exact hc.hsp.rsb_lt_one
  have hL_nn : 0 ≤ gaussLambda (-sp.r_sb) a b := (gaussLambda_mem_Icc hrsb ha01 hb01).1
  have hL_mono : gaussLambda (-sp.r_sb) (qToReal al) (qToReal bl) ≤ gaussLambda (-sp.r_sb) a b := by
    have hlip := coordOneLipschitzOn01_gaussLambda hrsb
    have h1 := (hlip.1 (qToReal al) a (qToReal bl) hal_mem ha01 ha.1 hbl_mem).1
    have h2 := (hlip.2 a (qToReal bl) b ha01 hbl_mem hb01 hb.1).1
    linarith
  have hphi_mono : ellPhiHat sp a b - sp.eps ≤ ellPhiHat sp (qToReal ah) (qToReal bh) - sp.eps := by
    unfold ellPhiHat; nlinarith [hc.hsp.c_pos, hc.hsp.c_lt_one]
  have hfHi : Bmem (evalEllFQ ctx.sb ctx.tblR0 ctx.ppfTbl ah bh iah ibh thAhBh nEx)
      (ellF sp (qToReal ah) (qToReal bh)) := by
    obtain ⟨th0B, nR0, htblR0, hth0⟩ := hc.htblR0
    rw [htblR0]
    exact Bmem_evalEllFQ hc.hsp hc.hsb nR0 hth0 hc.hppf hah_mem hbh_mem iah ibh thAhBh nEx
  have hm0Hi : Bmem (qToB (qM0 ah bh)) (max 0 (qToReal ah + qToReal bh - 1)) := by
    rw [← qM0_toReal hdah hdbh]; exact Bmem_qToB (qM0 ah bh)
  have hphiHi : Bmem (B.sub (B.add (B.mul ctx.sb.c (evalEllFQ ctx.sb ctx.tblR0 ctx.ppfTbl ah bh iah ibh thAhBh nEx))
      (B.mul ctx.sb.c0 (qToB (qM0 ah bh)))) ctx.sb.eps)
      (ellPhiHat sp (qToReal ah) (qToReal bh) - sp.eps) :=
    Bmem_sub (Bmem_add (Bmem_mul hc.hsb.c hfHi) (Bmem_mul hc.hsb.c0 hm0Hi)) hc.hsb.eps
  unfold checkSBMono at hchk; dsimp only at hchk
  split_ifs at hchk with hnp
  · have hle0 := B.nonpos_sound hnp hphiHi; linarith
  · have hlsbLo : Bmem (evalLsbQ ctx.tblSb ctx.ppfTbl al bl ial ibl)
        (gaussLambda (-sp.r_sb) (qToReal al) (qToReal bl)) := by
      obtain ⟨thSbB, nSb, htblSb, hthSb⟩ := hc.htblSb
      rw [htblSb]
      exact Bmem_evalLsbQ nSb hrsb_0.le hc.hsp.rsb_lt_one hthSb hc.hppf hal_mem hbl_mem ial ibl
    have hle := B.le_sound hchk hphiHi (Bmem_max Bmem_zero hlsbLo)
    have hmax : max 0 (gaussLambda (-sp.r_sb) (qToReal al) (qToReal bl)) ≤ gaussLambda (-sp.r_sb) a b :=
      max_le hL_nn hL_mono
    linarith

/-- Joint 1D MVT along a straight segment inside `([ul, uh] × [vl, vh]) ∩ [0, 1]²` for
`c * ellF` (handling all 4 boundary edges/corners cleanly!). -/
lemma mvt_cEllF_box {sb : EllSpecB} {sp : EllSpec} (hsp : EllSpecValid sp)
    (hh : EllGlobalHessPos sp) (hsb : EllSpecBMem sb sp)
    {ppfTbl : Array (QPair × B)} (htbl : checkPpfTable ppfTbl = true)
    {ul uh vl vh : QPair} (iul iuh ivl ivh : Nat)
    (hdul : 0 < ul.2) (hduh : 0 < uh.2) (hdvl : 0 < vl.2) (hdvh : 0 < vh.2)
    {u₀ u₁ v₀ v₁ : ℝ}
    (hu₀ : u₀ ∈ Icc (0 : ℝ) 1) (hu₁ : u₁ ∈ Icc (0 : ℝ) 1)
    (hv₀ : v₀ ∈ Icc (0 : ℝ) 1) (hv₁ : v₁ ∈ Icc (0 : ℝ) 1)
    (hu₀b : u₀ ∈ Icc (qToReal ul) (qToReal uh)) (hu₁b : u₁ ∈ Icc (qToReal ul) (qToReal uh))
    (hv₀b : v₀ ∈ Icc (qToReal vl) (qToReal vh)) (hv₁b : v₁ ∈ Icc (qToReal vl) (qToReal vh)) :
    let u := fun t : ℝ => u₀ + t * (u₁ - u₀)
    let v := fun t : ℝ => v₀ + t * (v₁ - v₀)
    ContinuousOn (fun t => sp.c_ell * ellF sp (u t) (v t)) (Icc 0 1) ∧
    ∀ t ∈ Ioo (0 : ℝ) 1, ∃ ga gb,
      Bmem (evalCGradBoxQ sb ppfTbl ul uh vl vh iul iuh ivl ivh).1 ga ∧
      Bmem (evalCGradBoxQ sb ppfTbl ul uh vl vh iul iuh ivl ivh).2 gb ∧
      HasDerivAt (fun τ => sp.c_ell * ellF sp (u τ) (v τ)) (ga * (u₁ - u₀) + gb * (v₁ - v₀)) t := by
  dsimp only
  set u := fun t : ℝ => u₀ + t * (u₁ - u₀)
  set v := fun t : ℝ => v₀ + t * (v₁ - v₀)
  have hu_mem : ∀ t ∈ Icc (0 : ℝ) 1, u t ∈ Icc (0 : ℝ) 1 := fun t ht =>
    ⟨by dsimp [u]; nlinarith [hu₀.1, hu₁.1, ht.1, ht.2], by dsimp [u]; nlinarith [hu₀.2, hu₁.2, ht.1, ht.2]⟩
  have hv_mem : ∀ t ∈ Icc (0 : ℝ) 1, v t ∈ Icc (0 : ℝ) 1 := fun t ht =>
    ⟨by dsimp [v]; nlinarith [hv₀.1, hv₁.1, ht.1, ht.2], by dsimp [v]; nlinarith [hv₀.2, hv₁.2, ht.1, ht.2]⟩
  have hcont : ContinuousOn (fun t => sp.c_ell * ellF sp (u t) (v t)) (Icc 0 1) := by
    refine continuousOn_const.mul ((continuousOn_ellF hsp hh).comp
      (Continuous.continuousOn (by fun_prop : Continuous fun t => (u t, v t))) fun t ht =>
      ⟨hu_mem t ht, hv_mem t ht⟩)
  refine ⟨hcont, fun t ht => ?_⟩
  have hub : u t ∈ Icc (qToReal ul) (qToReal uh) :=
    ⟨by dsimp [u]; nlinarith [hu₀b.1, hu₁b.1, ht.1, ht.2], by dsimp [u]; nlinarith [hu₀b.2, hu₁b.2, ht.1, ht.2]⟩
  have hvb : v t ∈ Icc (qToReal vl) (qToReal vh) :=
    ⟨by dsimp [v]; nlinarith [hv₀b.1, hv₁b.1, ht.1, ht.2], by dsimp [v]; nlinarith [hv₀b.2, hv₁b.2, ht.1, ht.2]⟩
  have hdu : HasDerivAt u (u₁ - u₀) t := by
    simpa [u] using ((hasDerivAt_id t).mul_const (u₁ - u₀)).const_add u₀
  have hdv : HasDerivAt v (v₁ - v₀) t := by
    simpa [v] using ((hasDerivAt_id t).mul_const (v₁ - v₀)).const_add v₀
  have hu01 := hu_mem t ⟨ht.1.le, ht.2.le⟩
  have hv01 := hv_mem t ⟨ht.1.le, ht.2.le⟩
  rcases eq_or_lt_of_le hu01.1 with hu_eq0 | hu_pos
  · -- `u t = 0` with `t ∈ (0, 1)` ⇒ `u₀ = u₁ = 0` ⇒ `u τ = 0` identically!
    have h0 : u₀ = 0 ∧ u₁ = 0 := by dsimp [u] at hu_eq0; constructor <;> nlinarith [hu₀.1, hu₁.1, ht.1, ht.2]
    have hfn : (fun τ => sp.c_ell * ellF sp (u τ) (v τ)) = fun _ => 0 := funext fun τ => by
      simp [u, h0.1, h0.2, ellF_zero_left]
    have hgz := Bmem_evalCGradBoxQ_zero hsp hh hsb htbl iul iuh ivl ivh hdul hduh hdvl hdvh
      (Or.inl (by linarith [hub.1]))
    refine ⟨0, 0, hgz.1, hgz.2, ?_⟩
    rw [hfn]; simpa [h0.1, h0.2] using hasDerivAt_const t (0 : ℝ)
  rcases eq_or_lt_of_le hv01.1 with hv_eq0 | hv_pos
  · have h0 : v₀ = 0 ∧ v₁ = 0 := by dsimp [v] at hv_eq0; constructor <;> nlinarith [hv₀.1, hv₁.1, ht.1, ht.2]
    have hfn : (fun τ => sp.c_ell * ellF sp (u τ) (v τ)) = fun _ => 0 := funext fun τ => by
      simp [v, h0.1, h0.2, ellF_zero_right]
    have hgz := Bmem_evalCGradBoxQ_zero hsp hh hsb htbl iul iuh ivl ivh hdul hduh hdvl hdvh
      (Or.inr (by linarith [hvb.1]))
    refine ⟨0, 0, hgz.1, hgz.2, ?_⟩
    rw [hfn]; simpa [h0.1, h0.2] using hasDerivAt_const t (0 : ℝ)
  rcases eq_or_lt_of_le hu01.2 with hu_eq1 | hu_lt1
  · have h1 : u₀ = 1 ∧ u₁ = 1 := by dsimp [u] at hu_eq1; constructor <;> nlinarith [hu₀.2, hu₁.2, ht.1, ht.2]
    have hgo := Bmem_evalCGradBoxQ_one hsp hh hsb htbl iul iuh ivl ivh hdul hduh hdvl hdvh
      (le_trans hub.1 hub.2) (le_trans hvb.1 hvb.2) (Or.inl (by linarith [hub.2]))
    refine ⟨sp.c_ell, sp.c_ell, hgo.1, hgo.2, ?_⟩
    have hloc : (fun τ => sp.c_ell * ellF sp (u τ) (v τ)) =ᶠ[𝓝 t] fun τ => sp.c_ell * v τ := by
      have hopen : Ioo (0 : ℝ) 1 ∈ 𝓝 t := Ioo_mem_nhds ht.1 ht.2
      filter_upwards [hopen] with τ hτ
      have huτ : u τ = 1 := by dsimp [u]; rw [h1.1, h1.2]; ring
      rw [huτ, ellF_one_left sp (hv_mem τ ⟨hτ.1.le, hτ.2.le⟩).1]
    exact ((hdv.const_mul sp.c_ell).congr_of_eventuallyEq hloc).congr_deriv (by rw [h1.1, h1.2]; ring)
  rcases eq_or_lt_of_le hv01.2 with hv_eq1 | hv_lt1
  · have h1 : v₀ = 1 ∧ v₁ = 1 := by dsimp [v] at hv_eq1; constructor <;> nlinarith [hv₀.2, hv₁.2, ht.1, ht.2]
    have hgo := Bmem_evalCGradBoxQ_one hsp hh hsb htbl iul iuh ivl ivh hdul hduh hdvl hdvh
      (le_trans hub.1 hub.2) (le_trans hvb.1 hvb.2) (Or.inr (by linarith [hvb.2]))
    refine ⟨sp.c_ell, sp.c_ell, hgo.1, hgo.2, ?_⟩
    have hloc : (fun τ => sp.c_ell * ellF sp (u τ) (v τ)) =ᶠ[𝓝 t] fun τ => sp.c_ell * u τ := by
      have hopen : Ioo (0 : ℝ) 1 ∈ 𝓝 t := Ioo_mem_nhds ht.1 ht.2
      filter_upwards [hopen] with τ hτ
      have hvτ : v τ = 1 := by dsimp [v]; rw [h1.1, h1.2]; ring
      rw [hvτ, ellF_one_right sp (hu_mem τ ⟨hτ.1.le, hτ.2.le⟩).1 (hu_mem τ ⟨hτ.1.le, hτ.2.le⟩).2]
    exact ((hdu.const_mul sp.c_ell).congr_of_eventuallyEq hloc).congr_deriv (by rw [h1.1, h1.2]; ring)
  · -- Strictly interior point `(u t, v t) ∈ (0, 1)²`!
    have hg := Bmem_evalCGradBoxQ hsp hh hsb htbl iul iuh ivl ivh hu_pos hu_lt1 hv_pos hv_lt1
      hub.1 hub.2 hvb.1 hvb.2
    refine ⟨sp.c_ell * ellFa sp (u t) (v t), sp.c_ell * ellFb sp (u t) (v t), hg.1, hg.2, ?_⟩
    exact ((hasDerivAt_ellF_comp hsp ⟨hu_pos, hu_lt1⟩ ⟨hv_pos, hv_lt1⟩ hdu hdv).const_mul sp.c_ell).congr_deriv (by ring)

/-- Matching edge-aware 1D derivative along a segment for `gaussLambda (-rsb)`. -/
lemma mvt_gaussLambda_box {rsbB ssbB : B} {rsb : ℝ}
    (hr0 : 0 < rsb) (hr1 : rsb < 1) (hrB : Bmem rsbB rsb)
    (hsB : Bmem ssbB (Real.sqrt (1 - rsb ^ 2)))
    {ppfTbl : Array (QPair × B)} (htbl : checkPpfTable ppfTbl = true)
    {ul uh vl vh : QPair} (iul iuh ivl ivh : Nat)
    (hdul : 0 < ul.2) (hduh : 0 < uh.2) (hdvl : 0 < vl.2) (hdvh : 0 < vh.2)
    {u₀ u₁ v₀ v₁ : ℝ}
    (hu₀ : u₀ ∈ Icc (0 : ℝ) 1) (hu₁ : u₁ ∈ Icc (0 : ℝ) 1)
    (hv₀ : v₀ ∈ Icc (0 : ℝ) 1) (hv₁ : v₁ ∈ Icc (0 : ℝ) 1)
    (hu₀b : u₀ ∈ Icc (qToReal ul) (qToReal uh)) (hu₁b : u₁ ∈ Icc (qToReal ul) (qToReal uh))
    (hv₀b : v₀ ∈ Icc (qToReal vl) (qToReal vh)) (hv₁b : v₁ ∈ Icc (qToReal vl) (qToReal vh)) :
    let u := fun t : ℝ => u₀ + t * (u₁ - u₀)
    let v := fun t : ℝ => v₀ + t * (v₁ - v₀)
    ContinuousOn (fun t => gaussLambda (-rsb) (u t) (v t)) (Icc 0 1) ∧
    ∀ t ∈ Ioo (0 : ℝ) 1, ∃ ga gb,
      Bmem (evalLsbGradBoxQ rsbB ssbB ppfTbl ul uh vl vh iul iuh ivl ivh).1 ga ∧
      Bmem (evalLsbGradBoxQ rsbB ssbB ppfTbl ul uh vl vh iul iuh ivl ivh).2 gb ∧
      HasDerivAt (fun τ => gaussLambda (-rsb) (u τ) (v τ)) (ga * (u₁ - u₀) + gb * (v₁ - v₀)) t := by
  dsimp only
  set u := fun t : ℝ => u₀ + t * (u₁ - u₀)
  set v := fun t : ℝ => v₀ + t * (v₁ - v₀)
  have hrsb : |-rsb| < 1 := by rw [abs_neg, abs_of_pos hr0]; exact hr1
  have hu_mem : ∀ t ∈ Icc (0 : ℝ) 1, u t ∈ Icc (0 : ℝ) 1 := fun t ht =>
    ⟨by dsimp [u]; nlinarith [hu₀.1, hu₁.1, ht.1, ht.2], by dsimp [u]; nlinarith [hu₀.2, hu₁.2, ht.1, ht.2]⟩
  have hv_mem : ∀ t ∈ Icc (0 : ℝ) 1, v t ∈ Icc (0 : ℝ) 1 := fun t ht =>
    ⟨by dsimp [v]; nlinarith [hv₀.1, hv₁.1, ht.1, ht.2], by dsimp [v]; nlinarith [hv₀.2, hv₁.2, ht.1, ht.2]⟩
  have hcont : ContinuousOn (fun t => gaussLambda (-rsb) (u t) (v t)) (Icc 0 1) :=
    (continuousOn_gaussLambda hrsb).comp
      (Continuous.continuousOn (by fun_prop : Continuous fun t => (u t, v t))) fun t ht =>
      ⟨hu_mem t ht, hv_mem t ht⟩
  refine ⟨hcont, fun t ht => ?_⟩
  have hub : u t ∈ Icc (qToReal ul) (qToReal uh) :=
    ⟨by dsimp [u]; nlinarith [hu₀b.1, hu₁b.1, ht.1, ht.2], by dsimp [u]; nlinarith [hu₀b.2, hu₁b.2, ht.1, ht.2]⟩
  have hvb : v t ∈ Icc (qToReal vl) (qToReal vh) :=
    ⟨by dsimp [v]; nlinarith [hv₀b.1, hv₁b.1, ht.1, ht.2], by dsimp [v]; nlinarith [hv₀b.2, hv₁b.2, ht.1, ht.2]⟩
  have hdu : HasDerivAt u (u₁ - u₀) t := by
    simpa [u] using ((hasDerivAt_id t).mul_const (u₁ - u₀)).const_add u₀
  have hdv : HasDerivAt v (v₁ - v₀) t := by
    simpa [v] using ((hasDerivAt_id t).mul_const (v₁ - v₀)).const_add v₀
  have hu01 := hu_mem t ⟨ht.1.le, ht.2.le⟩
  have hv01 := hv_mem t ⟨ht.1.le, ht.2.le⟩
  rcases eq_or_lt_of_le hu01.1 with hu_eq0 | hu_pos
  · have h0 : u₀ = 0 ∧ u₁ = 0 := by dsimp [u] at hu_eq0; constructor <;> nlinarith [hu₀.1, hu₁.1, ht.1, ht.2]
    have hfn : (fun τ => gaussLambda (-rsb) (u τ) (v τ)) = fun _ => 0 := funext fun τ => by
      simp [u, h0.1, h0.2, gaussLambda_zero_left]
    have hgz := Bmem_evalLsbGradBoxQ_zero (uh := uh) (vh := vh) hr0 hr1 hrB hsB htbl iul iuh ivl ivh hdul hdvl
      (Or.inl (by linarith [hub.1]))
    refine ⟨0, 0, hgz.1, hgz.2, ?_⟩
    rw [hfn]; simpa [h0.1, h0.2] using hasDerivAt_const t (0 : ℝ)
  rcases eq_or_lt_of_le hv01.1 with hv_eq0 | hv_pos
  · have h0 : v₀ = 0 ∧ v₁ = 0 := by dsimp [v] at hv_eq0; constructor <;> nlinarith [hv₀.1, hv₁.1, ht.1, ht.2]
    have hfn : (fun τ => gaussLambda (-rsb) (u τ) (v τ)) = fun _ => 0 := funext fun τ => by
      simp [v, h0.1, h0.2, gaussLambda_zero_right]
    have hgz := Bmem_evalLsbGradBoxQ_zero (uh := uh) (vh := vh) hr0 hr1 hrB hsB htbl iul iuh ivl ivh hdul hdvl
      (Or.inr (by linarith [hvb.1]))
    refine ⟨0, 0, hgz.1, hgz.2, ?_⟩
    rw [hfn]; simpa [h0.1, h0.2] using hasDerivAt_const t (0 : ℝ)
  rcases eq_or_lt_of_le hu01.2 with hu_eq1 | hu_lt1
  · have h1 : u₀ = 1 ∧ u₁ = 1 := by dsimp [u] at hu_eq1; constructor <;> nlinarith [hu₀.2, hu₁.2, ht.1, ht.2]
    have hgo := Bmem_evalLsbGradBoxQ_one hr0 hr1 hrB hsB htbl iul iuh ivl ivh hdul hduh hdvl hdvh
      (le_trans hub.1 hub.2) (le_trans hvb.1 hvb.2) (Or.inl (by linarith [hub.2]))
    refine ⟨1, 1, hgo.1, hgo.2, ?_⟩
    have hloc : (fun τ => gaussLambda (-rsb) (u τ) (v τ)) =ᶠ[𝓝 t] v := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with τ hτ
      have huτ : u τ = 1 := by dsimp [u]; rw [h1.1, h1.2]; ring
      rw [huτ, gaussLambda_one_left _ (hv_mem τ ⟨hτ.1.le, hτ.2.le⟩).1]
    exact (hdv.congr_of_eventuallyEq hloc).congr_deriv (by rw [h1.1, h1.2]; ring)
  rcases eq_or_lt_of_le hv01.2 with hv_eq1 | hv_lt1
  · have h1 : v₀ = 1 ∧ v₁ = 1 := by dsimp [v] at hv_eq1; constructor <;> nlinarith [hv₀.2, hv₁.2, ht.1, ht.2]
    have hgo := Bmem_evalLsbGradBoxQ_one hr0 hr1 hrB hsB htbl iul iuh ivl ivh hdul hduh hdvl hdvh
      (le_trans hub.1 hub.2) (le_trans hvb.1 hvb.2) (Or.inr (by linarith [hvb.2]))
    refine ⟨1, 1, hgo.1, hgo.2, ?_⟩
    have hloc : (fun τ => gaussLambda (-rsb) (u τ) (v τ)) =ᶠ[𝓝 t] u := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with τ hτ
      have hvτ : v τ = 1 := by dsimp [v]; rw [h1.1, h1.2]; ring
      rw [hvτ, gaussLambda_one_right _ (hu_mem τ ⟨hτ.1.le, hτ.2.le⟩).1 (hu_mem τ ⟨hτ.1.le, hτ.2.le⟩).2]
    exact (hdu.congr_of_eventuallyEq hloc).congr_deriv (by rw [h1.1, h1.2]; ring)
  · have hg := Bmem_evalLsbGradBoxQ hr0 hr1 hrB hsB htbl iul iuh ivl ivh hu_pos hu_lt1 hv_pos hv_lt1
      hub.1 hub.2 hvb.1 hvb.2
    refine ⟨_, _, hg.1, hg.2, hasDerivAt_gaussLambda_neg_comp' (by rwa [abs_of_pos hr0])
      ⟨hu_pos, hu_lt1⟩ ⟨hv_pos, hv_lt1⟩ hdu hdv⟩

/-- Soundness of Rule 2c (`checkSBMVT`): certifies `Φ̂(a, b) - ε ≤ Λ_{-r_sb}(a, b)` on `[al, ah] × [bl, bh]`. -/
theorem checkSBMVT_sound {ctx : EllCtx} {sp : EllSpec} {signKNeg : Bool}
    (hc : EllCtxValid ctx sp signKNeg)
    {al ah bl bh : QPair} (hdal : 0 < al.2) (hdah : 0 < ah.2) (hdbl : 0 < bl.2) (hdbh : 0 < bh.2)
    (hal0 : 0 ≤ qToReal al) (hah1 : qToReal ah ≤ 1)
    (hbl0 : 0 ≤ qToReal bl) (hbh1 : qToReal bh ≤ 1)
    {ial iah ibl ibh iam ibm : Nat} {thAmBm : B} {nEx : Nat}
    (hchk : checkSBMVT ctx al ah bl bh ial iah ibl ibh iam ibm thAmBm nEx = true)
    {a b : ℝ} (ha : a ∈ Icc (qToReal al) (qToReal ah)) (hb : b ∈ Icc (qToReal bl) (qToReal bh)) :
    ellPhiHat sp a b - sp.eps ≤ gaussLambda (-sp.r_sb) a b := by
  have hrsb_0 : 0 < sp.r_sb := lt_trans (lt_trans hc.hsp.r0_pos hc.hsp.r0_lt_r1) hc.hsp.r1_lt_rsb
  have hrsb : |-sp.r_sb| < 1 := by rw [abs_neg, abs_of_pos hrsb_0]; exact hc.hsp.rsb_lt_one
  have ha01 : a ∈ Icc (0 : ℝ) 1 := ⟨le_trans hal0 ha.1, le_trans ha.2 hah1⟩
  have hb01 : b ∈ Icc (0 : ℝ) 1 := ⟨le_trans hbl0 hb.1, le_trans hb.2 hbh1⟩
  set am := qMid al ah; set bm := qMid bl bh
  have hdam : 0 < am.2 := qMid_den_pos hdal hdah
  have hdbm : 0 < bm.2 := qMid_den_pos hdbl hdbh
  have ham_r : qToReal am = (qToReal al + qToReal ah) / 2 := qMid_toReal hdal hdah
  have hbm_r : qToReal bm = (qToReal bl + qToReal bh) / 2 := qMid_toReal hdbl hdbh
  have ham_box : qToReal am ∈ Icc (qToReal al) (qToReal ah) :=
    ⟨by linarith [ha.1, ha.2], by linarith [ha.1, ha.2]⟩
  have hbm_box : qToReal bm ∈ Icc (qToReal bl) (qToReal bh) :=
    ⟨by linarith [hb.1, hb.2], by linarith [hb.1, hb.2]⟩
  have ham01 : qToReal am ∈ Icc (0 : ℝ) 1 := ⟨le_trans hal0 ham_box.1, le_trans ham_box.2 hah1⟩
  have hbm01 : qToReal bm ∈ Icc (0 : ℝ) 1 := ⟨le_trans hbl0 hbm_box.1, le_trans hbm_box.2 hbh1⟩
  -- Smooth MVT for `S(u, v) = c * ellF(u, v) - gaussLambda(-r_sb, u, v)` between `(am, bm)` and `(a, b)`!
  obtain ⟨hcontF, hderivF⟩ := mvt_cEllF_box hc.hsp hc.hhess hc.hsb hc.hppf ial iah ibl ibh
    hdal hdah hdbl hdbh ham01 ha01 hbm01 hb01 ham_box ha hbm_box hb
  obtain ⟨hcontL, hderivL⟩ := mvt_gaussLambda_box hrsb_0 hc.hsp.rsb_lt_one hc.hsb.rsb hc.hssb
    hc.hppf ial iah ibl ibh hdal hdah hdbl hdbh ham01 ha01 hbm01 hb01 ham_box ha hbm_box hb
  set u := fun t : ℝ => qToReal am + t * (a - qToReal am)
  set v := fun t : ℝ => qToReal bm + t * (b - qToReal bm)
  let S : ℝ → ℝ := fun t => sp.c_ell * ellF sp (u t) (v t) - gaussLambda (-sp.r_sb) (u t) (v t)
  have hS_cont : ContinuousOn S (Icc 0 1) := hcontF.sub hcontL
  have hS_deriv : ∀ t ∈ Ioo (0 : ℝ) 1, ∃ d : ℝ, HasDerivAt S d t ∧
      ∃ gaF gbF gaL gbL,
        Bmem (evalCGradBoxQ ctx.sb ctx.ppfTbl al ah bl bh ial iah ibl ibh).1 gaF ∧
        Bmem (evalCGradBoxQ ctx.sb ctx.ppfTbl al ah bl bh ial iah ibl ibh).2 gbF ∧
        Bmem (evalLsbGradBoxQ ctx.sb.rsb ctx.ssb ctx.ppfTbl al ah bl bh ial iah ibl ibh).1 gaL ∧
        Bmem (evalLsbGradBoxQ ctx.sb.rsb ctx.ssb ctx.ppfTbl al ah bl bh ial iah ibl ibh).2 gbL ∧
        d = (gaF - gaL) * (a - qToReal am) + (gbF - gbL) * (b - qToReal bm) := by
    intro t ht
    obtain ⟨gaF, gbF, hgaF, hgbF, hdF⟩ := hderivF t ht
    obtain ⟨gaL, gbL, hgaL, hgbL, hdL⟩ := hderivL t ht
    exact ⟨_, (hdF.sub hdL).congr_deriv (by ring), gaF, gbF, gaL, gbL, hgaF, hgbF, hgaL, hgbL, rfl⟩
  have hex_S : ∃ gaF gbF gaL gbL,
      Bmem (evalCGradBoxQ ctx.sb ctx.ppfTbl al ah bl bh ial iah ibl ibh).1 gaF ∧
      Bmem (evalCGradBoxQ ctx.sb ctx.ppfTbl al ah bl bh ial iah ibl ibh).2 gbF ∧
      Bmem (evalLsbGradBoxQ ctx.sb.rsb ctx.ssb ctx.ppfTbl al ah bl bh ial iah ibl ibh).1 gaL ∧
      Bmem (evalLsbGradBoxQ ctx.sb.rsb ctx.ssb ctx.ppfTbl al ah bl bh ial iah ibl ibh).2 gbL ∧
      S 1 - S 0 = (gaF - gaL) * (a - qToReal am) + (gbF - gbL) * (b - qToReal bm) := by
    obtain ⟨t₀, ht₀, hmv⟩ := exists_deriv_eq_slope S (by norm_num : (0 : ℝ) < 1) hS_cont
      (fun t ht => by obtain ⟨d, hd, _⟩ := hS_deriv t ht; exact hd.differentiableAt.differentiableWithinAt)
    obtain ⟨d, hd, gaF, gbF, gaL, gbL, hgaF, hgbF, hgaL, hgbL, hdeq⟩ := hS_deriv t₀ ht₀
    rw [hd.deriv, sub_zero, div_one] at hmv
    exact ⟨gaF, gbF, gaL, gbL, hgaF, hgbF, hgaL, hgbL, by linarith⟩
  obtain ⟨gaF, gbF, gaL, gbL, hgaF, hgbF, hgaL, hgbL, hSmvt⟩ := hex_S
  -- Piecewise-linear `max 0 (u + v - 1)` slope `θ ∈ dm0`!
  unfold checkSBMVT at hchk; dsimp only at hchk
  set dm0 :=
    if qLe (qAdd ah bh) (1, 1) then B.zero
    else if qLe (1, 1) (qAdd al bl) then B.one
    else B.unitPos
  have hθ_ex : ∃ θ : ℝ, Bmem dm0 θ ∧
      max (0 : ℝ) (a + b - 1) - max 0 (qToReal am + qToReal bm - 1) =
        θ * ((a - qToReal am) + (b - qToReal bm)) := by
    dsimp [dm0]
    split_ifs with hle1 hge1
    · have h1 : qToReal ah + qToReal bh ≤ 1 := by
        have := qPairLe_sound hle1; rw [qAdd_toReal hdah hdbh] at this
        unfold qToReal at this; norm_num at this; exact this
      refine ⟨0, Bmem_zero, ?_⟩
      rw [max_eq_left (by linarith [ha.2, hb.2]), max_eq_left (by linarith [ham_box.2, hbm_box.2])]; ring
    · have h1 : 1 ≤ qToReal al + qToReal bl := by
        have := qPairLe_sound hge1; rw [qAdd_toReal hdal hdbl] at this
        unfold qToReal at this; norm_num at this; exact this
      refine ⟨1, Bmem_one, ?_⟩
      rw [max_eq_right (by linarith [ha.1, hb.1]), max_eq_right (by linarith [ham_box.1, hbm_box.1])]; ring
    · obtain ⟨θ, hθ, heq⟩ := exists_slope_max_zero (qToReal am + qToReal bm - 1) (a + b - 1)
      exact ⟨θ, Bmem_unitPos hθ.1 hθ.2, by linarith [show (a + b - 1) - (qToReal am + qToReal bm - 1) =
        (a - qToReal am) + (b - qToReal bm) by ring]⟩
  obtain ⟨θ, hθ_mem, hθ_eq⟩ := hθ_ex
  -- Combine `daDiff, dbDiff` and extract `ok = true` from `hchk`!
  set daSm := (evalCGradBoxQ ctx.sb ctx.ppfTbl al ah bl bh ial iah ibl ibh).1
  set dbSm := (evalCGradBoxQ ctx.sb ctx.ppfTbl al ah bl bh ial iah ibl ibh).2
  set daSb := (evalLsbGradBoxQ ctx.sb.rsb ctx.ssb ctx.ppfTbl al ah bl bh ial iah ibl ibh).1
  set dbSb := (evalLsbGradBoxQ ctx.sb.rsb ctx.ssb ctx.ppfTbl al ah bl bh ial iah ibl ibh).2
  set daDiff := B.sub (B.add daSm (B.mul ctx.sb.c0 dm0)) daSb
  set dbDiff := B.sub (B.add dbSm (B.mul ctx.sb.c0 dm0)) dbSb
  set raB := qToB (qHalf (qSub ah al))
  set rbB := qToB (qHalf (qSub bh bl))
  set errB := B.add (B.mul daDiff.absMax raB) (B.mul dbDiff.absMax rbB)
  have hval_ok := B.nonpos_ok hchk
  have herr_ok : errB.ok = true := (B.add_ok (B.sub_ok hval_ok).1).2
  have hdaDiff_ok : daDiff.ok = true := by
    have := (B.mul_ok (B.add_ok herr_ok).1).1; rwa [B.absMax_ok] at this
  have hdbDiff_ok : dbDiff.ok = true := by
    have := (B.mul_ok (B.add_ok herr_ok).2).1; rwa [B.absMax_ok] at this
  have hda_mem : Bmem daDiff (gaF + (1 - sp.c_ell) * θ - gaL) :=
    Bmem_sub (Bmem_add hgaF (Bmem_mul hc.hsb.c0 hθ_mem)) hgaL
  have hdb_mem : Bmem dbDiff (gbF + (1 - sp.c_ell) * θ - gbL) :=
    Bmem_sub (Bmem_add hgbF (Bmem_mul hc.hsb.c0 hθ_mem)) hgbL
  have hda_le : |gaF + (1 - sp.c_ell) * θ - gaL| ≤ daDiff.absMax.mid :=
    abs_le_absMax_mid hda_mem hdaDiff_ok
  have hdb_le : |gbF + (1 - sp.c_ell) * θ - gbL| ≤ dbDiff.absMax.mid :=
    abs_le_absMax_mid hdb_mem hdbDiff_ok
  have hra_r : qToReal (qHalf (qSub ah al)) = (qToReal ah - qToReal al) / 2 := by
    rw [qHalf_toReal (qSub_den_pos hdah hdal), qSub_toReal hdah hdal]
  have hrb_r : qToReal (qHalf (qSub bh bl)) = (qToReal bh - qToReal bl) / 2 := by
    rw [qHalf_toReal (qSub_den_pos hdbh hdbl), qSub_toReal hdbh hdbl]
  have hraB : Bmem raB ((qToReal ah - qToReal al) / 2) := by rw [← hra_r]; exact Bmem_qToB _
  have hrbB : Bmem rbB ((qToReal bh - qToReal bl) / 2) := by rw [← hrb_r]; exact Bmem_qToB _
  have herr_mem : Bmem errB
      (daDiff.absMax.mid * ((qToReal ah - qToReal al) / 2) +
       dbDiff.absMax.mid * ((qToReal bh - qToReal bl) / 2)) :=
    Bmem_add (Bmem_mul (Bmem_absMax_self daDiff) hraB) (Bmem_mul (Bmem_absMax_self dbDiff) hrbB)
  have hfM : Bmem (evalEllFQ ctx.sb ctx.tblR0 ctx.ppfTbl am bm iam ibm thAmBm nEx)
      (ellF sp (qToReal am) (qToReal bm)) := by
    obtain ⟨th0B, nR0, htblR0, hth0⟩ := hc.htblR0
    rw [htblR0]
    exact Bmem_evalEllFQ hc.hsp hc.hsb nR0 hth0 hc.hppf ham01 hbm01 iam ibm thAmBm nEx
  have hm0M : Bmem (qToB (qM0 am bm)) (max 0 (qToReal am + qToReal bm - 1)) := by
    rw [← qM0_toReal hdam hdbm]; exact Bmem_qToB _
  have hlsbM_raw : Bmem (evalLsbQ ctx.tblSb ctx.ppfTbl am bm iam ibm)
      (gaussLambda (-sp.r_sb) (qToReal am) (qToReal bm)) := by
    obtain ⟨thSbB, nSb, htblSb, hthSb⟩ := hc.htblSb
    rw [htblSb]
    exact Bmem_evalLsbQ nSb hrsb_0.le hc.hsp.rsb_lt_one hthSb hc.hppf ham01 hbm01 iam ibm
  have hlsbM : Bmem (B.max B.zero (evalLsbQ ctx.tblSb ctx.ppfTbl am bm iam ibm))
      (gaussLambda (-sp.r_sb) (qToReal am) (qToReal bm)) := by
    have hnn := (gaussLambda_mem_Icc hrsb ham01 hbm01).1
    have h := Bmem_max Bmem_zero hlsbM_raw
    rwa [max_eq_right hnn] at h
  have hval_le := B.nonpos_sound hchk (Bmem_sub (Bmem_add (Bmem_sub
    (Bmem_add (Bmem_mul hc.hsb.c hfM) (Bmem_mul hc.hsb.c0 hm0M)) hlsbM) herr_mem) hc.hsb.eps)
  have habs_a : |a - qToReal am| ≤ (qToReal ah - qToReal al) / 2 := by
    rw [abs_le]; constructor <;> linarith [ha.1, ha.2, ham_r]
  have habs_b : |b - qToReal bm| ≤ (qToReal bh - qToReal bl) / 2 := by
    rw [abs_le]; constructor <;> linarith [hb.1, hb.2, hbm_r]
  have hdiff_eq : (ellPhiHat sp a b - gaussLambda (-sp.r_sb) a b) -
      (ellPhiHat sp (qToReal am) (qToReal bm) - gaussLambda (-sp.r_sb) (qToReal am) (qToReal bm)) =
      (gaF + (1 - sp.c_ell) * θ - gaL) * (a - qToReal am) +
      (gbF + (1 - sp.c_ell) * θ - gbL) * (b - qToReal bm) := by
    have hS1 : S 1 = sp.c_ell * ellF sp a b - gaussLambda (-sp.r_sb) a b := by
      dsimp [S, u, v]; ring_nf
    have hS0 : S 0 = sp.c_ell * ellF sp (qToReal am) (qToReal bm) -
        gaussLambda (-sp.r_sb) (qToReal am) (qToReal bm) := by
      dsimp [S, u, v]; ring_nf
    unfold ellPhiHat
    linear_combination hSmvt - (hS1 - hS0) + (1 - sp.c_ell) * hθ_eq
  have hterm1 : (gaF + (1 - sp.c_ell) * θ - gaL) * (a - qToReal am) ≤
      daDiff.absMax.mid * ((qToReal ah - qToReal al) / 2) :=
    calc (gaF + (1 - sp.c_ell) * θ - gaL) * (a - qToReal am)
        ≤ |(gaF + (1 - sp.c_ell) * θ - gaL) * (a - qToReal am)| := le_abs_self _
      _ = |gaF + (1 - sp.c_ell) * θ - gaL| * |a - qToReal am| := abs_mul _ _
      _ ≤ daDiff.absMax.mid * ((qToReal ah - qToReal al) / 2) :=
          mul_le_mul hda_le habs_a (abs_nonneg _) (absMax_mid_nonneg daDiff)
  have hterm2 : (gbF + (1 - sp.c_ell) * θ - gbL) * (b - qToReal bm) ≤
      dbDiff.absMax.mid * ((qToReal bh - qToReal bl) / 2) :=
    calc (gbF + (1 - sp.c_ell) * θ - gbL) * (b - qToReal bm)
        ≤ |(gbF + (1 - sp.c_ell) * θ - gbL) * (b - qToReal bm)| := le_abs_self _
      _ = |gbF + (1 - sp.c_ell) * θ - gbL| * |b - qToReal bm| := abs_mul _ _
      _ ≤ dbDiff.absMax.mid * ((qToReal bh - qToReal bl) / 2) :=
          mul_le_mul hdb_le habs_b (abs_nonneg _) (absMax_mid_nonneg dbDiff)
  unfold ellPhiHat at hdiff_eq ⊢
  linarith

/-! ## 5. Rule 3 (`coneCS`, `collarCone`): Factored Cauchy–Schwarz Ray-Cone Positivity -/

/-- Exact `ellK` formula parameterized by arbitrary correlation `ρ ∈ (-1, 1)`. -/
noncomputable def ellKOfRho (x y ρ : ℝ) : ℝ :=
  (ρ * (1 - ρ ^ 2) - ρ * (x ^ 2 + y ^ 2) - (1 + ρ ^ 2) * x * y) / (1 - ρ ^ 2) ^ 2

/-- Normalized bivariate density ratio `β(x, y; ρ) = φ₂(x, y; -ρ) / (φ(x) φ(y))`. -/
noncomputable def ellBeta (x y ρ : ℝ) : ℝ :=
  gaussPdf2 (-ρ) x y / (gaussPdf x * gaussPdf y)

lemma ellBeta_pos {ρ : ℝ} (hρ : |ρ| < 1) (x y : ℝ) : 0 < ellBeta x y ρ := by
  unfold ellBeta
  exact div_pos (gaussPdf2_pos (by rwa [abs_neg]) x y) (mul_pos (gaussPdf_pos x) (gaussPdf_pos y))

lemma ellBeta_eq_exp {ρ : ℝ} (hρ : |ρ| < 1) (x y : ℝ) :
    ellBeta x y ρ = (1 / Real.sqrt (1 - ρ ^ 2)) *
      Real.exp (-(ρ ^ 2 * (x ^ 2 + y ^ 2) + 2 * ρ * x * y) / (2 * (1 - ρ ^ 2))) := by
  have hs := one_sub_sq_pos hρ
  have hsr : 0 < Real.sqrt (1 - ρ ^ 2) := Real.sqrt_pos.mpr hs
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsq2pi : Real.sqrt (2 * Real.pi) ^ 2 = 2 * Real.pi := Real.sq_sqrt (by positivity)
  unfold ellBeta gaussPdf2 gaussPdf
  have hmul : (1 / Real.sqrt (2 * Real.pi) * Real.exp (-(x ^ 2) / 2)) *
      (1 / Real.sqrt (2 * Real.pi) * Real.exp (-(y ^ 2) / 2)) =
      (1 / Real.sqrt (2 * Real.pi)) ^ 2 * Real.exp (-(x ^ 2) / 2 + -(y ^ 2) / 2) := by
    rw [Real.exp_add]; ring
  have hpref : (1 / (2 * Real.pi * Real.sqrt (1 - ρ ^ 2))) / (1 / Real.sqrt (2 * Real.pi)) ^ 2 =
      1 / Real.sqrt (1 - ρ ^ 2) := by
    rw [div_pow, one_pow, hsq2pi]; field_simp [hpi.ne', hsr.ne']
  rw [hmul, neg_sq, mul_div_mul_comm, hpref, ← Real.exp_sub]
  congr 2; field_simp [hs.ne']; ring

/-- Exact derivative `∂/∂ρ log β(x, y; ρ) = ellKOfRho x y ρ`. -/
lemma hasDerivAt_log_ellBeta {ρ : ℝ} (hρ : |ρ| < 1) (x y : ℝ) :
    HasDerivAt (fun r => Real.log (ellBeta x y r)) (ellKOfRho x y ρ) ρ := by
  have hβ_pos := ellBeta_pos hρ x y
  have hβ_d : HasDerivAt (fun r => ellBeta x y r) (ellKOfRho x y ρ * ellBeta x y ρ) ρ := by
    unfold ellBeta ellKOfRho
    exact ((hasDerivAt_gaussPdf2_neg_rho hρ x y).div_const _).congr_deriv (by ring)
  exact (hβ_d.log hβ_pos.ne').congr_deriv (by field_simp [hβ_pos.ne'])

/-- Exact `jb.K` enclosure holds for ANY `ρ_s ∈ jb.rho` (even off the `ellRho` surface!). -/
lemma Bmem_evalEllJetXY_K_of_rho {sb : EllSpecB} {sp : EllSpec} (hsb : EllSpecBMem sb sp)
    {xB yB : B} {x y ρ : ℝ} (hx : Bmem xB x) (hy : Bmem yB y)
    (hρ : Bmem (evalEllJetXY sb xB yB).rho ρ) :
    Bmem (evalEllJetXY sb xB yB).K (ellKOfRho x y ρ) := by
  unfold evalEllJetXY at hρ ⊢
  unfold ellKOfRho
  dsimp only at hρ ⊢
  have hr2 := Bmem_sq hρ
  have hs2 := Bmem_sub Bmem_one hr2
  have hinvS2 := Bmem_inv hs2
  have h := Bmem_mul
    (Bmem_sub (Bmem_sub (Bmem_mul hρ hs2) (Bmem_mul hρ (Bmem_add (Bmem_sq hx) (Bmem_sq hy))))
      (Bmem_mul (Bmem_add Bmem_one hr2) (Bmem_mul hx hy)))
    (Bmem_sq hinvS2)
  rwa [show (ρ * (1 - ρ ^ 2) - ρ * (x ^ 2 + y ^ 2) - (1 + ρ ^ 2) * (x * y)) * ((1 - ρ ^ 2)⁻¹) ^ 2 =
    (ρ * (1 - ρ ^ 2) - ρ * (x ^ 2 + y ^ 2) - (1 + ρ ^ 2) * x * y) / (1 - ρ ^ 2) ^ 2 by
    rw [inv_pow, ← div_eq_mul_inv]; ring] at h

/-- Exact hyperbolic ratio identity: `cosh(u + v) / cosh(u - v) = (1 + tanh u tanh v) / (1 - tanh u tanh v)`. -/
lemma cosh_add_div_cosh_sub (u v : ℝ) :
    Real.cosh (u + v) / Real.cosh (u - v) =
      (1 + Real.tanh u * Real.tanh v) / (1 - Real.tanh u * Real.tanh v) := by
  have hcu : 0 < Real.cosh u := Real.cosh_pos u
  have hcv : 0 < Real.cosh v := Real.cosh_pos v
  have hcsub : 0 < Real.cosh (u - v) := Real.cosh_pos (u - v)
  rw [Real.cosh_add, Real.cosh_sub, Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh]
  have hden : 1 - Real.sinh u / Real.cosh u * (Real.sinh v / Real.cosh v) ≠ 0 := by
    have h1 : Real.cosh u * Real.cosh v - Real.sinh u * Real.sinh v = Real.cosh (u - v) :=
      (Real.cosh_sub u v).symm
    intro hz
    have h2 : Real.cosh u * Real.cosh v - Real.sinh u * Real.sinh v = 0 := by
      have := congrArg (· * (Real.cosh u * Real.cosh v)) hz
      simp only [zero_mul] at this
      field_simp [hcu.ne', hcv.ne'] at this
      linarith
    linarith [hcsub]
  field_simp [hcu.ne', hcv.ne', hcsub.ne', hden]

/-- Exact fixed-`ρ_m` factored ratio of same-sign vs opposite-sign `β` sums. -/
lemma ellBeta_fixed_rho_ratio {ρ : ℝ} (hρ : |ρ| < 1) (xc yc dx dy : ℝ) :
    let pc := -(ρ * (ρ * xc + yc)) / (1 - ρ ^ 2)
    let qc := -(ρ * (ρ * yc + xc)) / (1 - ρ ^ 2)
    (ellBeta (xc + dx) (yc + dy) ρ + ellBeta (xc - dx) (yc - dy) ρ) /
    (ellBeta (xc + dx) (yc - dy) ρ + ellBeta (xc - dx) (yc + dy) ρ) =
      Real.exp (-(2 * ρ * dx * dy) / (1 - ρ ^ 2)) *
        (Real.cosh (pc * dx + qc * dy) / Real.cosh (pc * dx - qc * dy)) := by
  dsimp only
  have hs := one_sub_sq_pos hρ
  have hsr : 0 < Real.sqrt (1 - ρ ^ 2) := Real.sqrt_pos.mpr hs
  set Q0 := -(ρ ^ 2 * (xc ^ 2 + yc ^ 2 + dx ^ 2 + dy ^ 2) + 2 * ρ * xc * yc) / (2 * (1 - ρ ^ 2))
  set cr := ρ * dx * dy / (1 - ρ ^ 2)
  set pc := -(ρ * (ρ * xc + yc)) / (1 - ρ ^ 2)
  set qc := -(ρ * (ρ * yc + xc)) / (1 - ρ ^ 2)
  have hpp : -(ρ ^ 2 * ((xc + dx) ^ 2 + (yc + dy) ^ 2) + 2 * ρ * (xc + dx) * (yc + dy)) / (2 * (1 - ρ ^ 2)) =
      Q0 - cr + (pc * dx + qc * dy) := by dsimp [Q0, cr, pc, qc]; field_simp [hs.ne']; ring
  have hmm : -(ρ ^ 2 * ((xc - dx) ^ 2 + (yc - dy) ^ 2) + 2 * ρ * (xc - dx) * (yc - dy)) / (2 * (1 - ρ ^ 2)) =
      Q0 - cr - (pc * dx + qc * dy) := by dsimp [Q0, cr, pc, qc]; field_simp [hs.ne']; ring
  have hpm : -(ρ ^ 2 * ((xc + dx) ^ 2 + (yc - dy) ^ 2) + 2 * ρ * (xc + dx) * (yc - dy)) / (2 * (1 - ρ ^ 2)) =
      Q0 + cr + (pc * dx - qc * dy) := by dsimp [Q0, cr, pc, qc]; field_simp [hs.ne']; ring
  have hmp : -(ρ ^ 2 * ((xc - dx) ^ 2 + (yc + dy) ^ 2) + 2 * ρ * (xc - dx) * (yc + dy)) / (2 * (1 - ρ ^ 2)) =
      Q0 + cr - (pc * dx - qc * dy) := by dsimp [Q0, cr, pc, qc]; field_simp [hs.ne']; ring
  rw [ellBeta_eq_exp hρ, ellBeta_eq_exp hρ, ellBeta_eq_exp hρ, ellBeta_eq_exp hρ,
    hpp, hmm, hpm, hmp]
  have hsum_exp : ∀ u v : ℝ, Real.exp (u + v) + Real.exp (u - v) = 2 * Real.exp u * Real.cosh v := fun u v => by
    rw [Real.cosh_eq, Real.exp_add, Real.exp_sub, Real.exp_neg]
    field_simp [(Real.exp_pos v).ne']
  have hsum_sam := hsum_exp (Q0 - cr) (pc * dx + qc * dy)
  have hsum_opp := hsum_exp (Q0 + cr) (pc * dx - qc * dy)
  rw [← mul_add, ← mul_add, hsum_sam, hsum_opp]
  have h1 : Real.exp (Q0 - cr) / Real.exp (Q0 + cr) = Real.exp (-(2 * ρ * dx * dy) / (1 - ρ ^ 2)) := by
    rw [← Real.exp_sub]; congr 1; dsimp [cr]; field_simp [hs.ne']; ring
  have hpos1 : (1 / Real.sqrt (1 - ρ ^ 2)) ≠ 0 := by positivity
  have hpos2 : Real.exp (Q0 + cr) ≠ 0 := (Real.exp_pos _).ne'
  have hpos3 : Real.cosh (pc * dx - qc * dy) ≠ 0 := (Real.cosh_pos _).ne'
  rw [← h1]
  field_simp [hpos1, hpos2, hpos3]

/-- Helper: `0 ≤ tanh x` for `0 ≤ x`, `tanh` is strictly increasing, and `|tanh x| = tanh |x|`. -/
lemma tanh_mono {x y : ℝ} (hle : x ≤ y) : Real.tanh x ≤ Real.tanh y := by
  have heq : ∀ z : ℝ, Real.tanh z = 1 - 2 / (Real.exp (2 * z) + 1) := fun z => by
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
    have hp : Real.exp z ≠ 0 := (Real.exp_pos z).ne'
    have h2 : Real.exp (2 * z) = Real.exp z * Real.exp z := by rw [← Real.exp_add]; congr 1; ring
    rw [h2, Real.exp_neg]; field_simp [hp]; ring
  rw [heq x, heq y]
  have hexp : Real.exp (2 * x) ≤ Real.exp (2 * y) := Real.exp_le_exp.mpr (by linarith)
  have hd : 2 / (Real.exp (2 * y) + 1) ≤ 2 / (Real.exp (2 * x) + 1) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
  linarith

lemma abs_tanh_eq_tanh_abs (x : ℝ) : |Real.tanh x| = Real.tanh |x| := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx, abs_of_nonneg]
    have := tanh_mono hx; rwa [Real.tanh_zero] at this
  · rw [abs_of_nonpos hx, Real.tanh_neg, abs_of_nonpos]
    have := tanh_mono hx; rwa [Real.tanh_zero] at this

lemma tanh_lt_one (x : ℝ) : Real.tanh x < 1 := by
  rw [Real.tanh_eq_sinh_div_cosh, div_lt_one (Real.cosh_pos x), Real.sinh_eq, Real.cosh_eq]
  linarith [Real.exp_pos (-x)]

/-- 4-term Cauchy–Schwarz inequality: `(∑ w_i α_i) (∑ w_i / α_i) ≥ (∑ w_i)²`. -/
lemma cauchy_schwarz_4 {w1 w2 w3 w4 a1 a2 a3 a4 : ℝ}
    (hw1 : 0 ≤ w1) (hw2 : 0 ≤ w2) (hw3 : 0 ≤ w3) (hw4 : 0 ≤ w4)
    (ha1 : 0 < a1) (ha2 : 0 < a2) (ha3 : 0 < a3) (ha4 : 0 < a4) :
    (w1 + w2 + w3 + w4) ^ 2 ≤
      (w1 * a1 + w2 * a2 + w3 * a3 + w4 * a4) *
      (w1 / a1 + w2 / a2 + w3 / a3 + w4 / a4) := by
  have hpair : ∀ (u v a b : ℝ), 0 ≤ u → 0 ≤ v → 0 < a → 0 < b →
      2 * u * v ≤ u * v * (a / b + b / a) := fun u v a b hu hv ha hb => by
    have h1 : 2 ≤ a / b + b / a := by
      have : 0 ≤ (a - b) ^ 2 / (a * b) := div_nonneg (sq_nonneg _) (mul_pos ha hb).le
      have hid : a / b + b / a - 2 = (a - b) ^ 2 / (a * b) := by field_simp [ha.ne', hb.ne']; ring
      linarith
    nlinarith [mul_nonneg hu hv]
  have hid : (w1 * a1 + w2 * a2 + w3 * a3 + w4 * a4) *
      (w1 / a1 + w2 / a2 + w3 / a3 + w4 / a4) - (w1 + w2 + w3 + w4) ^ 2 =
      (w1 * w2 * (a1 / a2 + a2 / a1) - 2 * w1 * w2) +
      (w1 * w3 * (a1 / a3 + a3 / a1) - 2 * w1 * w3) +
      (w1 * w4 * (a1 / a4 + a4 / a1) - 2 * w1 * w4) +
      (w2 * w3 * (a2 / a3 + a3 / a2) - 2 * w2 * w3) +
      (w2 * w4 * (a2 / a4 + a4 / a2) - 2 * w2 * w4) +
      (w3 * w4 * (a3 / a4 + a4 / a3) - 2 * w3 * w4) := by
    field_simp [ha1.ne', ha2.ne', ha3.ne', ha4.ne']; ring
  linarith [hpair w1 w2 a1 a2 hw1 hw2 ha1 ha2, hpair w1 w3 a1 a3 hw1 hw3 ha1 ha3,
    hpair w1 w4 a1 a4 hw1 hw4 ha1 ha4, hpair w2 w3 a2 a3 hw2 hw3 ha2 ha3,
    hpair w2 w4 a2 a4 hw2 hw4 ha2 ha4, hpair w3 w4 a3 a4 hw3 hw4 ha3 ha4]

private inductive ConeCSUnpack (ctx : EllCtx) (xCone yCone dxHi dyHi xBox yBox : B) : Prop where
  | mk (rmB : B) (jb : EllJetXY) (drhoB logMHiB pcB qcB pMaxB coshRatioLoB expoB tLoB rhsB : B)
      (hrm : rmB = evalEllRho ctx.sb xCone yCone)
      (hjb : jb = evalEllJetXY ctx.sb xBox yBox)
      (hdrho : drhoB = B.min (B.add (B.mul jb.rx.absMax dxHi) (B.mul jb.ry.absMax dyHi))
        (B.sub jb.rho.upperBall jb.rho.lowerBall))
      (hlogM : logMHiB = (B.mul jb.K.absMax drhoB).upperBall)
      (hpc : pcB = B.neg (B.mul (B.mul rmB (B.add (B.mul rmB xCone) yCone)) (B.inv (B.sub B.one (B.sq rmB)))))
      (hqc : qcB = B.neg (B.mul (B.mul rmB (B.add (B.mul rmB yCone) xCone)) (B.inv (B.sub B.one (B.sq rmB)))))
      (hpMax : pMaxB = B.mul (tanhNonnegB (B.mul pcB.absMax dxHi)) (tanhNonnegB (B.mul qcB.absMax dyHi)))
      (hcosh : coshRatioLoB = (if B.nonneg (B.mul pcB qcB) then B.one else B.div (B.sub B.one pMaxB) (B.add B.one pMaxB)))
      (hexpo : expoB = B.sub (B.neg (B.mul (B.scalePow2 (B.mul rmB (B.mul dxHi dyHi)) 1)
        (B.inv (B.sub B.one (B.sq rmB))))) (B.scalePow2 logMHiB 1))
      (htLo : tLoB = B.mul (B.div ctx.wSam ctx.wOpp) (B.mul (exp16 expoB) coshRatioLoB))
      (hrhs : rhsB = B.sub jb.Ct.upperBall (B.mul jb.Ct.lowerBall tLoB.lowerBall))
      (hnn : B.nonneg dxHi = true ∧ B.nonneg dyHi = true)
      (hpos1 : B.pos jb.At = true ∧ B.pos jb.Bt = true ∧ B.nonneg jb.Ct = true)
      (hcoshPos : B.pos coshRatioLoB = true)
      (htLoPos : B.pos tLoB = true)
      (hfin : B.nonpos rhsB = true ∨
        B.lt (B.sq rhsB.upperBall)
          (B.mul (B.mul jb.At.lowerBall jb.Bt.lowerBall) (B.sq (B.add B.one tLoB.lowerBall))) = true) :
      ConeCSUnpack ctx xCone yCone dxHi dyHi xBox yBox

private lemma checkConeCSCore_unpack (ctx : EllCtx) (xCone yCone dxHi dyHi xBox yBox : B)
    (h : checkConeCSCore ctx xCone yCone dxHi dyHi xBox yBox = true) :
    ConeCSUnpack ctx xCone yCone dxHi dyHi xBox yBox := by
  unfold checkConeCSCore at h
  dsimp only at h
  generalize hrm_eq : evalEllRho ctx.sb xCone yCone = rmB at h
  generalize hjb_eq : evalEllJetXY ctx.sb xBox yBox = jb at h
  generalize hdrho_eq : B.min (B.add (B.mul jb.rx.absMax dxHi) (B.mul jb.ry.absMax dyHi))
    (B.sub jb.rho.upperBall jb.rho.lowerBall) = drhoB at h
  generalize hlogM_eq : (B.mul jb.K.absMax drhoB).upperBall = logMHiB at h
  generalize hpc_eq : B.neg (B.mul (B.mul rmB (B.add (B.mul rmB xCone) yCone)) (B.inv (B.sub B.one (B.sq rmB)))) = pcB at h
  generalize hqc_eq : B.neg (B.mul (B.mul rmB (B.add (B.mul rmB yCone) xCone)) (B.inv (B.sub B.one (B.sq rmB)))) = qcB at h
  generalize hpMax_eq : B.mul (tanhNonnegB (B.mul pcB.absMax dxHi)) (tanhNonnegB (B.mul qcB.absMax dyHi)) = pMaxB at h
  generalize hcosh_eq : (if B.nonneg (B.mul pcB qcB) then B.one else B.div (B.sub B.one pMaxB) (B.add B.one pMaxB)) = coshB at h
  generalize hexpo_eq : B.sub (B.neg (B.mul (B.scalePow2 (B.mul rmB (B.mul dxHi dyHi)) 1)
    (B.inv (B.sub B.one (B.sq rmB))))) (B.scalePow2 logMHiB 1) = expoB at h
  generalize htLo_eq : B.mul (B.div ctx.wSam ctx.wOpp) (B.mul (exp16 expoB) coshB) = tLoB at h
  generalize hrhs_eq : B.sub jb.Ct.upperBall (B.mul jb.Ct.lowerBall tLoB.lowerBall) = rhsB at h
  cases h1 : (B.nonneg dxHi && B.nonneg dyHi)
  · rw [h1] at h; cases h
  · rw [h1] at h; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    cases h2 : (B.pos jb.At && B.pos jb.Bt && B.nonneg jb.Ct)
    · rw [h2] at h; cases h
    · rw [h2] at h; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      cases h3 : B.pos coshB
      · rw [h3] at h; cases h
      · rw [h3] at h; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        cases h4 : B.pos tLoB
        · rw [h4] at h; cases h
        · rw [h4] at h; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
          simp only [Bool.and_eq_true] at h1 h2
          have hfin : B.nonpos rhsB = true ∨
              B.lt (B.sq rhsB.upperBall)
                (B.mul (B.mul jb.At.lowerBall jb.Bt.lowerBall) (B.sq (B.add B.one tLoB.lowerBall))) = true := by
            cases h5 : B.nonpos rhsB
            · rw [h5] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h; exact Or.inr h
            · exact Or.inl rfl
          exact .mk rmB jb drhoB logMHiB pcB qcB pMaxB coshB expoB tLoB rhsB
            hrm_eq.symm hjb_eq.symm hdrho_eq.symm hlogM_eq.symm hpc_eq.symm hqc_eq.symm
            hpMax_eq.symm hcosh_eq.symm hexpo_eq.symm htLo_eq.symm hrhs_eq.symm
            h1 ⟨h2.1.1, h2.1.2, h2.2⟩ h3 h4 hfin

private lemma exp_neg_div_exp (x : ℝ) : Real.exp (-x) / Real.exp x = Real.exp (-2 * x) := by
  rw [← Real.exp_sub]; congr 1; ring

/-- Pure real-algebraic core of Rule 3 (`checkConeCSCore`): given lower bounds `AtLo, BtLo, CtLo`,
upper bound `CtHi`, positive densities & weights, and `tLo ≤ Wsam / Wopp`, proves
`0 ≤ A_t h² - 2 B_t h l + C_t l²` with ZERO `B` expressions in scope! -/
private lemma cone_quad_nonneg
    {h l wO wS β1 β2 β3 β4 pxp pxm pyp pym
     At1 At2 At3 At4 Bt1 Bt2 Bt3 Bt4 Ct1 Ct2 Ct3 Ct4 AtLo BtLo CtLo CtHi tLo rhsUb : ℝ}
    (hh0 : 0 ≤ h) (hl0 : 0 ≤ l) (hwO : 0 < wO) (hwS : 0 < wS)
    (hβ1 : 0 < β1) (hβ2 : 0 < β2) (hβ3 : 0 < β3) (hβ4 : 0 < β4)
    (hpxp : 0 < pxp) (hpxm : 0 < pxm) (hpyp : 0 < pyp) (hpym : 0 < pym)
    (hAtLo : 0 < AtLo) (hBtLo : 0 < BtLo) (hCtLo : 0 ≤ CtLo) (htLo : 0 < tLo)
    (hAt1 : AtLo ≤ At1) (hAt2 : AtLo ≤ At2) (hAt3 : AtLo ≤ At3) (hAt4 : AtLo ≤ At4)
    (hBt1 : BtLo ≤ Bt1) (hBt2 : BtLo ≤ Bt2) (hBt3 : BtLo ≤ Bt3) (hBt4 : BtLo ≤ Bt4)
    (hCt1 : Ct1 ≤ CtHi) (hCt2 : Ct2 ≤ CtHi) (hCt3 : CtLo ≤ Ct3) (hCt4 : CtLo ≤ Ct4)
    (htLo_le : tLo ≤ (wS * (β3 + β4)) / (wO * (β1 + β2)))
    (hbranch : CtHi - CtLo * tLo ≤ 0 ∨
      (CtHi - CtLo * tLo ≤ rhsUb ∧ rhsUb ^ 2 < AtLo * BtLo * (1 + tLo) ^ 2)) :
    let A_t := wO * (β1 * (pym / pxp) * At1 + β2 * (pyp / pxm) * At2) +
               wS * (β3 * (pyp / pxp) * At3 + β4 * (pym / pxm) * At4)
    let C_t := wO * (β1 * (pxp / pym) * Bt1 + β2 * (pxm / pyp) * Bt2) +
               wS * (β3 * (pxp / pyp) * Bt3 + β4 * (pxm / pym) * Bt4)
    let B_t := wO * (β1 * Ct1 + β2 * Ct2) - wS * (β3 * Ct3 + β4 * Ct4)
    0 ≤ A_t * h ^ 2 - 2 * B_t * h * l + C_t * l ^ 2 := by
  dsimp only
  set Wopp := wO * (β1 + β2)
  set Wsam := wS * (β3 + β4)
  have hWopp_pos : 0 < Wopp := mul_pos hwO (add_pos hβ1 hβ2)
  have hWsam_pos : 0 < Wsam := mul_pos hwS (add_pos hβ3 hβ4)
  set A_t := wO * (β1 * (pym / pxp) * At1 + β2 * (pyp / pxm) * At2) +
             wS * (β3 * (pyp / pxp) * At3 + β4 * (pym / pxm) * At4)
  set C_t := wO * (β1 * (pxp / pym) * Bt1 + β2 * (pxm / pyp) * Bt2) +
             wS * (β3 * (pxp / pyp) * Bt3 + β4 * (pxm / pym) * Bt4)
  set B_t := wO * (β1 * Ct1 + β2 * Ct2) - wS * (β3 * Ct3 + β4 * Ct4)
  have hA_ge : AtLo * (wO * β1 * (pym / pxp) + wO * β2 * (pyp / pxm) +
      wS * β3 * (pyp / pxp) + wS * β4 * (pym / pxm)) ≤ A_t := by
    have p1 := mul_pos hwO (mul_pos hβ1 (div_pos hpym hpxp))
    have p2 := mul_pos hwO (mul_pos hβ2 (div_pos hpyp hpxm))
    have p3 := mul_pos hwS (mul_pos hβ3 (div_pos hpyp hpxp))
    have p4 := mul_pos hwS (mul_pos hβ4 (div_pos hpym hpxm))
    dsimp [A_t]
    nlinarith only [p1, p2, p3, p4, hAt1, hAt2, hAt3, hAt4]
  have hC_ge : BtLo * (wO * β1 / (pym / pxp) + wO * β2 / (pyp / pxm) +
      wS * β3 / (pyp / pxp) + wS * β4 / (pym / pxm)) ≤ C_t := by
    have h1 : pxp / pym = 1 / (pym / pxp) := by field_simp [hpxp.ne', hpym.ne']
    have h2 : pxm / pyp = 1 / (pyp / pxm) := by field_simp [hpxm.ne', hpyp.ne']
    have h3 : pxp / pyp = 1 / (pyp / pxp) := by field_simp [hpxp.ne', hpyp.ne']
    have h4 : pxm / pym = 1 / (pym / pxm) := by field_simp [hpxm.ne', hpym.ne']
    dsimp [C_t]; rw [h1, h2, h3, h4]
    have hrew : ∀ (w β a x : ℝ), w * (β * (1 / a) * x) = (w * β / a) * x := fun w β a x => by ring
    simp_rw [mul_add, hrew]
    have p1 := div_pos (mul_pos hwO hβ1) (div_pos hpym hpxp)
    have p2 := div_pos (mul_pos hwO hβ2) (div_pos hpyp hpxm)
    have p3 := div_pos (mul_pos hwS hβ3) (div_pos hpyp hpxp)
    have p4 := div_pos (mul_pos hwS hβ4) (div_pos hpym hpxm)
    nlinarith only [p1, p2, p3, p4, hBt1, hBt2, hBt3, hBt4]
  have hCS := cauchy_schwarz_4 (mul_pos hwO hβ1).le (mul_pos hwO hβ2).le
    (mul_pos hwS hβ3).le (mul_pos hwS hβ4).le
    (div_pos hpym hpxp) (div_pos hpyp hpxm) (div_pos hpyp hpxp) (div_pos hpym hpxm)
  have hWsum : wO * β1 + wO * β2 + wS * β3 + wS * β4 = Wopp + Wsam := by dsimp [Wopp, Wsam]; ring
  rw [hWsum] at hCS
  have hA_pos : 0 < A_t := lt_of_lt_of_le (mul_pos hAtLo (by positivity)) hA_ge
  have hC_pos : 0 < C_t := lt_of_lt_of_le (mul_pos hBtLo (by positivity)) hC_ge
  have hAC_ge : AtLo * BtLo * (Wopp + Wsam) ^ 2 ≤ A_t * C_t := by
    have hmul := mul_le_mul hA_ge hC_ge (by positivity) hA_pos.le
    calc AtLo * BtLo * (Wopp + Wsam) ^ 2
        ≤ AtLo * BtLo * ((wO * β1 * (pym / pxp) + wO * β2 * (pyp / pxm) +
            wS * β3 * (pyp / pxp) + wS * β4 * (pym / pxm)) *
            (wO * β1 / (pym / pxp) + wO * β2 / (pyp / pxm) +
            wS * β3 / (pyp / pxp) + wS * β4 / (pym / pxm))) :=
          mul_le_mul_of_nonneg_left hCS (mul_pos hAtLo hBtLo).le
      _ = _ := by ring
      _ ≤ A_t * C_t := hmul
  have hW_t : Wopp * tLo ≤ Wsam := by rwa [le_div_iff₀ hWopp_pos, mul_comm] at htLo_le
  have hB_le : B_t ≤ Wopp * (CtHi - CtLo * tLo) := by
    have h1 : B_t ≤ CtHi * Wopp - CtLo * Wsam := by
      have p1 := mul_pos hwO hβ1; have p2 := mul_pos hwO hβ2
      have p3 := mul_pos hwS hβ3; have p4 := mul_pos hwS hβ4
      dsimp [B_t, Wopp, Wsam]
      nlinarith only [p1, p2, p3, p4, hCt1, hCt2, hCt3, hCt4]
    nlinarith only [h1, hW_t, hCtLo]
  by_cases hB_neg : B_t ≤ 0
  · nlinarith only [hB_neg, hA_pos, hC_pos, sq_nonneg h, sq_nonneg l, mul_nonneg hh0 hl0]
  · push Not at hB_neg
    rcases hbranch with hle0 | ⟨hrhs_ub, hlt⟩
    · nlinarith only [hB_neg, hB_le, hle0, hWopp_pos]
    · have hpos_r : 0 < CtHi - CtLo * tLo := by nlinarith only [hB_neg, hB_le, hWopp_pos]
      have hB2_le : B_t ^ 2 ≤ Wopp ^ 2 * (CtHi - CtLo * tLo) ^ 2 := by
        nlinarith only [hB_neg, hB_le, hWopp_pos, hpos_r]
      have hsq_le : (CtHi - CtLo * tLo) ^ 2 ≤ rhsUb ^ 2 := by nlinarith only [hpos_r, hrhs_ub]
      have hW_ge : Wopp * (1 + tLo) ≤ Wopp + Wsam := by linarith
      have hB2_lt_AC : B_t ^ 2 < A_t * C_t := by
        have h1 : Wopp ^ 2 * (AtLo * BtLo * (1 + tLo) ^ 2) ≤ AtLo * BtLo * (Wopp + Wsam) ^ 2 := by
          have hsqW : (Wopp * (1 + tLo)) ^ 2 ≤ (Wopp + Wsam) ^ 2 :=
            sq_le_sq.mpr (by rw [abs_of_pos (mul_pos hWopp_pos (by linarith)), abs_of_pos (add_pos hWopp_pos hWsam_pos)]; exact hW_ge)
          have hmul := mul_le_mul_of_nonneg_left hsqW (mul_pos hAtLo hBtLo).le
          linarith [show Wopp ^ 2 * (AtLo * BtLo * (1 + tLo) ^ 2) = AtLo * BtLo * (Wopp * (1 + tLo)) ^ 2 by ring]
        have h2 : Wopp ^ 2 * (CtHi - CtLo * tLo) ^ 2 < Wopp ^ 2 * (AtLo * BtLo * (1 + tLo) ^ 2) :=
          mul_lt_mul_of_pos_left (lt_of_le_of_lt hsq_le hlt) (sq_pos_of_pos hWopp_pos)
        linarith
      have hB_le_sqrt : B_t ≤ Real.sqrt (A_t * C_t) := by
        rw [← Real.sqrt_sq hB_neg.le]; exact Real.sqrt_le_sqrt hB2_lt_AC.le
      have hsq_id : A_t * h ^ 2 - 2 * B_t * h * l + C_t * l ^ 2 =
          (Real.sqrt A_t * h - Real.sqrt C_t * l) ^ 2 +
          2 * (Real.sqrt (A_t * C_t) - B_t) * h * l := by
        rw [Real.sqrt_mul hA_pos.le]
        have hA2 := Real.sq_sqrt hA_pos.le
        have hC2 := Real.sq_sqrt hC_pos.le
        linear_combination h ^ 2 * (-hA2) + l ^ 2 * (-hC2)
      rw [hsq_id]; nlinarith only [hB_le_sqrt, sq_nonneg (Real.sqrt A_t * h - Real.sqrt C_t * l), mul_nonneg hh0 hl0]

private lemma cone_deriv2_quad_eq
    {h l wO wS g1 g2 g3 g4 pxp pxm pyp pym
     A1 A2 A3 A4 B1 B2 B3 B4 C1 C2 C3 C4 : ℝ}
    (hpxp : pxp ≠ 0) (hpxm : pxm ≠ 0) (hpyp : pyp ≠ 0) (hpym : pym ≠ 0) :
    let β1 := g1 / (pxp * pym)
    let β2 := g2 / (pxm * pyp)
    let β3 := g3 / (pxp * pyp)
    let β4 := g4 / (pxm * pym)
    let A_t := wO * (β1 * (pym / pxp) * A1 + β2 * (pyp / pxm) * A2) +
               wS * (β3 * (pyp / pxp) * A3 + β4 * (pym / pxm) * A4)
    let C_t := wO * (β1 * (pxp / pym) * B1 + β2 * (pxm / pyp) * B2) +
               wS * (β3 * (pxp / pyp) * B3 + β4 * (pxm / pym) * B4)
    let B_t := wO * (β1 * C1 + β2 * C2) - wS * (β3 * C3 + β4 * C4)
    wO * (h * ((g1 / pxp ^ 2 * A1) * h + (g1 / (pxp * pym) * C1) * -l) -
          l * ((g1 / (pxp * pym) * C1) * h + (g1 / pym ^ 2 * B1) * -l) -
          h * ((g2 / pxm ^ 2 * A2) * -h + (g2 / (pxm * pyp) * C2) * l) +
          l * ((g2 / (pxm * pyp) * C2) * -h + (g2 / pyp ^ 2 * B2) * l)) +
    wS * (h * ((g3 / pxp ^ 2 * A3) * h + (g3 / (pxp * pyp) * C3) * l) +
          l * ((g3 / (pxp * pyp) * C3) * h + (g3 / pyp ^ 2 * B3) * l) -
          h * ((g4 / pxm ^ 2 * A4) * -h + (g4 / (pxm * pym) * C4) * -l) -
          l * ((g4 / (pxm * pym) * C4) * -h + (g4 / pym ^ 2 * B4) * -l)) =
    A_t * h ^ 2 - 2 * B_t * h * l + C_t * l ^ 2 := by
  dsimp only
  field_simp [hpxp, hpxm, hpyp, hpym]
  ring

private lemma cone_logBeta_corner_bound {sp : EllSpec} {sb : EllSpecB}
    (hsp : EllSpecValid sp) (hsb : EllSpecBMem sb sp)
    {xBox yBox dxHi dyHi drhoB logMHiB : B} {jb : EllJetXY}
    {dxHiR dyHiR xc yc dx dy x y : ℝ}
    (hjb_eq : jb = evalEllJetXY sb xBox yBox)
    (hdrho_eq : drhoB = B.min (B.add (B.mul jb.rx.absMax dxHi) (B.mul jb.ry.absMax dyHi))
      (B.sub jb.rho.upperBall jb.rho.lowerBall))
    (hlogM_eq : logMHiB = (B.mul jb.K.absMax drhoB).upperBall)
    (hlogM_raw_ok : (B.mul jb.K.absMax drhoB).ok = true)
    (hK_ok : jb.K.ok = true) (hrx_ok : jb.rx.ok = true) (hry_ok : jb.ry.ok = true) (hrho_ok : jb.rho.ok = true)
    (hdxHi : Bmem dxHi dxHiR) (hdyHi : Bmem dyHi dyHiR)
    (hdx_bd : dx ≤ dxHiR) (hdy_bd : dy ≤ dyHiR)
    (hxc_box : Bmem xBox xc) (hyc_box : Bmem yBox yc)
    (hxb : Bmem xBox x) (hyb : Bmem yBox y)
    (hxd : |x - xc| ≤ dx) (hyd : |y - yc| ≤ dy) :
    |Real.log (ellBeta x y (ellRho sp x y)) - Real.log (ellBeta x y (ellRho sp xc yc))| ≤ logMHiB.ubOf := by
  set rm := ellRho sp xc yc
  have hrm_lt : |rm| < 1 := hsp.abs_ellRho_lt_one xc yc
  have hjb_of : ∀ {u v : ℝ}, Bmem xBox u → Bmem yBox v →
      Bmem jb.rho (ellRho sp u v) ∧
      Bmem jb.rx (-(ellDex sp u v * ellSx sp u v)) ∧
      Bmem jb.ry (-(ellDex sp u v * ellSy sp u v)) ∧
      Bmem jb.At (ellAtilde sp u v) ∧
      Bmem jb.Bt (ellBtilde sp u v) ∧
      Bmem jb.Ct (ellCtilde sp u v) ∧
      Bmem jb.K (ellK sp u v) := fun hu hv => by rw [hjb_eq]; exact Bmem_evalEllJetXY hsp hsb hu hv
  have hjb_K_of : ∀ {u v ρ : ℝ}, Bmem xBox u → Bmem yBox v → Bmem jb.rho ρ →
      Bmem jb.K (ellKOfRho u v ρ) := fun hu hv hρ => by
    rw [hjb_eq] at hρ ⊢; exact Bmem_evalEllJetXY_K_of_rho hsb hu hv hρ
  have hrm_jbox : Bmem jb.rho rm := (hjb_of hxc_box hyc_box).1
  set rx_f := fun s : ℝ => xc + s * (x - xc)
  set ry_f := fun s : ℝ => yc + s * (y - yc)
  have hρ_d : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt (fun τ => ellRho sp (rx_f τ) (ry_f τ))
      (-(ellDex sp (rx_f s) (ry_f s) * ellSx sp (rx_f s) (ry_f s)) * (x - xc) +
       -(ellDex sp (rx_f s) (ry_f s) * ellSy sp (rx_f s) (ry_f s)) * (y - yc)) s := fun s _ =>
    hasDerivAt_ellRho_comp hsp
      (by simpa [rx_f] using ((hasDerivAt_id s).mul_const (x - xc)).const_add xc)
      (by simpa [ry_f] using ((hasDerivAt_id s).mul_const (y - yc)).const_add yc)
  obtain ⟨s₀, hs₀, hmvρ⟩ := exists_hasDerivAt_eq_slope (fun τ => ellRho sp (rx_f τ) (ry_f τ)) _
    (by norm_num : (0 : ℝ) < 1)
    (fun s hs => (hρ_d s hs).continuousAt.continuousWithinAt)
    (fun s hs => hρ_d s ⟨hs.1.le, hs.2.le⟩)
  have hx_s0 : Bmem xBox (rx_f s₀) := fun hok =>
    (Bin_iff_Icc xBox _).mpr
      ⟨by dsimp [rx_f]; nlinarith only [((Bin_iff_Icc xBox _).mp (hxc_box hok)).1,
          ((Bin_iff_Icc xBox _).mp (hxb hok)).1, hs₀.1, hs₀.2],
       by dsimp [rx_f]; nlinarith only [((Bin_iff_Icc xBox _).mp (hxc_box hok)).2,
          ((Bin_iff_Icc xBox _).mp (hxb hok)).2, hs₀.1, hs₀.2]⟩
  have hy_s0 : Bmem yBox (ry_f s₀) := fun hok =>
    (Bin_iff_Icc yBox _).mpr
      ⟨by dsimp [ry_f]; nlinarith only [((Bin_iff_Icc yBox _).mp (hyc_box hok)).1,
          ((Bin_iff_Icc yBox _).mp (hyb hok)).1, hs₀.1, hs₀.2],
       by dsimp [ry_f]; nlinarith only [((Bin_iff_Icc yBox _).mp (hyc_box hok)).2,
          ((Bin_iff_Icc yBox _).mp (hyb hok)).2, hs₀.1, hs₀.2]⟩
  have hjet_s0 := hjb_of hx_s0 hy_s0
  have hdrho_1 : |ellRho sp x y - rm| ≤ jb.rx.absMax.mid * dxHiR + jb.ry.absMax.mid * dyHiR := by
    have heq : ellRho sp x y - rm =
        -(ellDex sp (rx_f s₀) (ry_f s₀) * ellSx sp (rx_f s₀) (ry_f s₀)) * (x - xc) +
        -(ellDex sp (rx_f s₀) (ry_f s₀) * ellSy sp (rx_f s₀) (ry_f s₀)) * (y - yc) := by
      have h1 : rx_f 1 = x := by dsimp [rx_f]; ring
      have h0 : rx_f 0 = xc := by dsimp [rx_f]; ring
      have k1 : ry_f 1 = y := by dsimp [ry_f]; ring
      have k0 : ry_f 0 = yc := by dsimp [ry_f]; ring
      rw [h1, h0, k1, k0, sub_zero, div_one] at hmvρ; exact hmvρ.symm
    rw [heq]
    have hr1 := abs_le_absMax_mid hjet_s0.2.1 hrx_ok
    have hr2 := abs_le_absMax_mid hjet_s0.2.2.1 hry_ok
    calc |_ + _| ≤ |_| + |_| := abs_add_le _ _
      _ = |_| * |x - xc| + |_| * |y - yc| := by rw [abs_mul, abs_mul]
      _ ≤ jb.rx.absMax.mid * dxHiR + jb.ry.absMax.mid * dyHiR :=
          add_le_add (mul_le_mul hr1 (le_trans hxd hdx_bd) (abs_nonneg _) (absMax_mid_nonneg _))
            (mul_le_mul hr2 (le_trans hyd hdy_bd) (abs_nonneg _) (absMax_mid_nonneg _))
  have hdrho_2 : |ellRho sp x y - rm| ≤ jb.rho.ubOf - jb.rho.lbOf := by
    have h1 := (Bin_iff_Icc jb.rho _).mp ((hjb_of hxb hyb).1 hrho_ok)
    have h2 := (Bin_iff_Icc jb.rho _).mp (hrm_jbox hrho_ok)
    rw [abs_le]; constructor <;> linarith
  have hdrho_min : |ellRho sp x y - rm| ≤
      min (jb.rx.absMax.mid * dxHiR + jb.ry.absMax.mid * dyHiR) (jb.rho.ubOf - jb.rho.lbOf) :=
    le_min hdrho_1 hdrho_2
  have hlog_mv : |Real.log (ellBeta x y (ellRho sp x y)) - Real.log (ellBeta x y rm)| ≤
      jb.K.absMax.mid * |ellRho sp x y - rm| := by
    rcases lt_trichotomy rm (ellRho sp x y) with hlt | heq | hgt
    · have hlt1 : ∀ r ∈ Icc rm (ellRho sp x y), |r| < 1 := fun r hr => by
        have h1 := abs_lt.mp hrm_lt; have h2 := abs_lt.mp (hsp.abs_ellRho_lt_one x y)
        exact abs_lt.mpr ⟨by linarith [hr.1], by linarith [hr.2]⟩
      obtain ⟨r₀, hr₀, hmvr⟩ := exists_hasDerivAt_eq_slope (fun r => Real.log (ellBeta x y r))
        (fun r => ellKOfRho x y r) hlt
        (fun r hr => (hasDerivAt_log_ellBeta (hlt1 r hr) x y).continuousAt.continuousWithinAt)
        (fun r hr => hasDerivAt_log_ellBeta (hlt1 r ⟨hr.1.le, hr.2.le⟩) x y)
      have hr0_mem : Bmem jb.rho r₀ := fun hok =>
        (Bin_iff_Icc jb.rho r₀).mpr
          ⟨le_trans ((Bin_iff_Icc jb.rho _).mp (hrm_jbox hok)).1 hr₀.1.le,
           le_trans hr₀.2.le ((Bin_iff_Icc jb.rho _).mp ((hjb_of hxb hyb).1 hok)).2⟩
      have hK_bd := abs_le_absMax_mid (hjb_K_of hxb hyb hr0_mem) hK_ok
      have heq' : Real.log (ellBeta x y (ellRho sp x y)) - Real.log (ellBeta x y rm) =
          ellKOfRho x y r₀ * (ellRho sp x y - rm) := by
        rw [eq_div_iff (sub_ne_zero.mpr hlt.ne')] at hmvr; linarith
      rw [heq', abs_mul]; exact mul_le_mul_of_nonneg_right hK_bd (abs_nonneg _)
    · rw [← heq, sub_self, sub_self, abs_zero, mul_zero]
    · have hlt1 : ∀ r ∈ Icc (ellRho sp x y) rm, |r| < 1 := fun r hr => by
        have h1 := abs_lt.mp hrm_lt; have h2 := abs_lt.mp (hsp.abs_ellRho_lt_one x y)
        exact abs_lt.mpr ⟨by linarith [hr.1], by linarith [hr.2]⟩
      obtain ⟨r₀, hr₀, hmvr⟩ := exists_hasDerivAt_eq_slope (fun r => Real.log (ellBeta x y r))
        (fun r => ellKOfRho x y r) hgt
        (fun r hr => (hasDerivAt_log_ellBeta (hlt1 r hr) x y).continuousAt.continuousWithinAt)
        (fun r hr => hasDerivAt_log_ellBeta (hlt1 r ⟨hr.1.le, hr.2.le⟩) x y)
      have hr0_mem : Bmem jb.rho r₀ := fun hok =>
        (Bin_iff_Icc jb.rho r₀).mpr
          ⟨le_trans ((Bin_iff_Icc jb.rho _).mp ((hjb_of hxb hyb).1 hok)).1 hr₀.1.le,
           le_trans hr₀.2.le ((Bin_iff_Icc jb.rho _).mp (hrm_jbox hok)).2⟩
      have hK_bd := abs_le_absMax_mid (hjb_K_of hxb hyb hr0_mem) hK_ok
      have heq' : Real.log (ellBeta x y (ellRho sp x y)) - Real.log (ellBeta x y rm) =
          -(ellKOfRho x y r₀ * (rm - ellRho sp x y)) := by
        rw [eq_div_iff (sub_ne_zero.mpr hgt.ne')] at hmvr; linarith
      rw [heq', abs_neg, abs_mul, abs_sub_comm]
      exact mul_le_mul_of_nonneg_right hK_bd (abs_nonneg _)
  have hdrho_mem : Bmem drhoB
      (min (jb.rx.absMax.mid * dxHiR + jb.ry.absMax.mid * dyHiR) (jb.rho.ubOf - jb.rho.lbOf)) := by
    rw [hdrho_eq]
    exact Bmem_min (Bmem_add (Bmem_mul (Bmem_absMax_self _) hdxHi) (Bmem_mul (Bmem_absMax_self _) hdyHi))
      (Bmem_sub (Bmem_upperBall_ubOf _) (Bmem_lowerBall_lbOf _))
  have hlogM_mem := Bmem_mul (Bmem_absMax_self jb.K) hdrho_mem
  have hlogM_le : jb.K.absMax.mid *
      min (jb.rx.absMax.mid * dxHiR + jb.ry.absMax.mid * dyHiR) (jb.rho.ubOf - jb.rho.lbOf) ≤
      logMHiB.ubOf := by
    have h1 := le_ubOf_of_Bmem hlogM_mem hlogM_raw_ok
    have h2 : logMHiB.ubOf = (B.mul jb.K.absMax drhoB).ubOf := by rw [hlogM_eq]; exact B.upperBall_ubOf _
    linarith
  exact le_trans (le_trans hlog_mv (mul_le_mul_of_nonneg_left hdrho_min (absMax_mid_nonneg _))) hlogM_le

private lemma cone_tLo_ratio_bound {ctx : EllCtx} {sp : EllSpec} {signKNeg : Bool}
    (hc : EllCtxValid ctx sp signKNeg)
    {xCone yCone dxHi dyHi xBox yBox rmB drhoB logMHiB pcB qcB pMaxB coshRatioLoB expoB tLoB : B}
    {jb : EllJetXY}
    {dxHiR dyHiR xp xm yp ym : ℝ}
    (hrm_eq : rmB = evalEllRho ctx.sb xCone yCone)
    (hlogM_eq : logMHiB = (B.mul jb.K.absMax drhoB).upperBall)
    (hpc_eq : pcB = B.neg (B.mul (B.mul rmB (B.add (B.mul rmB xCone) yCone)) (B.inv (B.sub B.one (B.sq rmB)))))
    (hqc_eq : qcB = B.neg (B.mul (B.mul rmB (B.add (B.mul rmB yCone) xCone)) (B.inv (B.sub B.one (B.sq rmB)))))
    (hpMax_eq : pMaxB = B.mul (tanhNonnegB (B.mul pcB.absMax dxHi)) (tanhNonnegB (B.mul qcB.absMax dyHi)))
    (hcosh_eq : coshRatioLoB = (if B.nonneg (B.mul pcB qcB) then B.one else B.div (B.sub B.one pMaxB) (B.add B.one pMaxB)))
    (hexpo_eq : expoB = B.sub (B.neg (B.mul (B.scalePow2 (B.mul rmB (B.mul dxHi dyHi)) 1)
      (B.inv (B.sub B.one (B.sq rmB))))) (B.scalePow2 logMHiB 1))
    (htLo_eq : tLoB = B.mul (B.div ctx.wSam ctx.wOpp) (B.mul (exp16 expoB) coshRatioLoB))
    (hcosh_pos_b : B.pos coshRatioLoB = true) (htLo_ok : tLoB.ok = true)
    (hdxHi : Bmem dxHi dxHiR) (hdyHi : Bmem dyHi dyHiR)
    (hxm_le_xp : xm ≤ xp) (hym_le_yp : ym ≤ yp)
    (hdx_bd : (xp - xm) / 2 ≤ dxHiR) (hdy_bd : (yp - ym) / 2 ≤ dyHiR)
    (hxc_cone : Bmem xCone ((xp + xm) / 2)) (hyc_cone : Bmem yCone ((yp + ym) / 2))
    (hxp_box : Bmem xBox xp) (hxm_box : Bmem xBox xm)
    (hyp_box : Bmem yBox yp) (hym_box : Bmem yBox ym)
    (hlogM_corner : ∀ x y : ℝ, Bmem xBox x → Bmem yBox y →
      |x - (xp + xm) / 2| ≤ (xp - xm) / 2 → |y - (yp + ym) / 2| ≤ (yp - ym) / 2 →
      |Real.log (ellBeta x y (ellRho sp x y)) - Real.log (ellBeta x y (ellRho sp ((xp + xm) / 2) ((yp + ym) / 2)))| ≤ logMHiB.ubOf) :
    tLoB.lbOf ≤ (wSamVal sp.r signKNeg * (ellBeta xp yp (ellRho sp xp yp) + ellBeta xm ym (ellRho sp xm ym))) /
      (wOppVal sp.r signKNeg * (ellBeta xp ym (ellRho sp xp ym) + ellBeta xm yp (ellRho sp xm yp))) := by
  set wO := wOppVal sp.r signKNeg; set wS := wSamVal sp.r signKNeg
  have hr1 : sp.r < 1 := lt_trans hc.hsp.r_lt_r0 (lt_trans hc.hsp.r0_lt_r1 hc.hsp.r1_lt_one)
  have hwOpp_pos : 0 < wO := wOppVal_pos hc.hsp.r_pos hr1 signKNeg
  have hwSam_pos : 0 < wS := wSamVal_pos hc.hsp.r_pos hr1 signKNeg
  set xc := (xp + xm) / 2; set yc := (yp + ym) / 2
  set dx := (xp - xm) / 2; set dy := (yp - ym) / 2
  have hdx_nn : 0 ≤ dx := by dsimp [dx]; linarith
  have hdy_nn : 0 ≤ dy := by dsimp [dy]; linarith
  set rm := ellRho sp xc yc
  have hrm_lt : |rm| < 1 := hc.hsp.abs_ellRho_lt_one xc yc
  have hrm_pos : 0 < rm := lt_of_lt_of_le hc.hsp.r0_pos
    (ellRho_mem_Icc hc.hsp.r0_lt_r1.le hc.hsp.au_pos.le hc.hsp.av_pos.le hc.hsp.d_pos.le xc yc).1
  have hsm2_pos : 0 < 1 - rm ^ 2 := one_sub_sq_pos hrm_lt
  have hrmB : Bmem rmB rm := by rw [hrm_eq]; exact Bmem_evalEllRho hc.hsb hxc_cone hyc_cone
  set M := logMHiB.ubOf
  have hβ_lo : ∀ x y : ℝ, Bmem xBox x → Bmem yBox y → |x - xc| ≤ dx → |y - yc| ≤ dy →
      Real.exp (-M) * ellBeta x y rm ≤ ellBeta x y (ellRho sp x y) := fun x y hxb hyb hxd hyd => by
    have h1 := (abs_le.mp (hlogM_corner x y hxb hyb hxd hyd)).1
    have h2 := Real.exp_le_exp.mpr (show Real.log (ellBeta x y rm) - M ≤ Real.log (ellBeta x y (ellRho sp x y)) by linarith)
    rw [Real.exp_log (ellBeta_pos (hc.hsp.abs_ellRho_lt_one x y) x y), sub_eq_add_neg,
      Real.exp_add, Real.exp_log (ellBeta_pos hrm_lt x y)] at h2
    linarith
  have hβ_hi : ∀ x y : ℝ, Bmem xBox x → Bmem yBox y → |x - xc| ≤ dx → |y - yc| ≤ dy →
      ellBeta x y (ellRho sp x y) ≤ Real.exp M * ellBeta x y rm := fun x y hxb hyb hxd hyd => by
    have h1 := (abs_le.mp (hlogM_corner x y hxb hyb hxd hyd)).2
    have h2 := Real.exp_le_exp.mpr (show Real.log (ellBeta x y (ellRho sp x y)) ≤ Real.log (ellBeta x y rm) + M by linarith)
    rw [Real.exp_log (ellBeta_pos (hc.hsp.abs_ellRho_lt_one x y) x y), Real.exp_add,
      Real.exp_log (ellBeta_pos hrm_lt x y)] at h2
    linarith
  have hxp_d : |xp - xc| ≤ dx := by rw [show xp - xc = dx by dsimp [xc, dx]; ring, abs_of_nonneg hdx_nn]
  have hxm_d : |xm - xc| ≤ dx := by rw [show xm - xc = -dx by dsimp [xc, dx]; ring, abs_neg, abs_of_nonneg hdx_nn]
  have hyp_d : |yp - yc| ≤ dy := by rw [show yp - yc = dy by dsimp [yc, dy]; ring, abs_of_nonneg hdy_nn]
  have hym_d : |ym - yc| ≤ dy := by rw [show ym - yc = -dy by dsimp [yc, dy]; ring, abs_neg, abs_of_nonneg hdy_nn]
  set pc := -(rm * (rm * xc + yc)) / (1 - rm ^ 2)
  set qc := -(rm * (rm * yc + xc)) / (1 - rm ^ 2)
  have hpcB : Bmem pcB pc := by
    rw [hpc_eq]
    have h := Bmem_neg (Bmem_mul (Bmem_mul hrmB (Bmem_add (Bmem_mul hrmB hxc_cone) hyc_cone))
      (Bmem_inv (Bmem_sub Bmem_one (Bmem_sq hrmB))))
    rwa [← div_eq_mul_inv, ← neg_div] at h
  have hqcB : Bmem qcB qc := by
    rw [hqc_eq]
    have h := Bmem_neg (Bmem_mul (Bmem_mul hrmB (Bmem_add (Bmem_mul hrmB hyc_cone) hxc_cone))
      (Bmem_inv (Bmem_sub Bmem_one (Bmem_sq hrmB))))
    rwa [← div_eq_mul_inv, ← neg_div] at h
  have hcosh_ex : ∃ cRatR : ℝ, Bmem coshRatioLoB cRatR ∧
      cRatR ≤ Real.cosh (pc * dx + qc * dy) / Real.cosh (pc * dx - qc * dy) := by
    rw [hcosh_eq]
    split_ifs with hpcqc
    · refine ⟨1, Bmem_one, ?_⟩
      rw [cosh_add_div_cosh_sub]
      have hprod : 0 ≤ pc * qc := B.nonneg_sound hpcqc (Bmem_mul hpcB hqcB)
      have hth_nn : 0 ≤ Real.tanh (pc * dx) * Real.tanh (qc * dy) := by
        have huv : 0 ≤ (pc * dx) * (qc * dy) := by
          rw [show (pc * dx) * (qc * dy) = (pc * qc) * (dx * dy) by ring]
          exact mul_nonneg hprod (mul_nonneg hdx_nn hdy_nn)
        rcases le_total 0 (pc * dx) with hu | hu
        · rcases eq_or_lt_of_le hu with hu0 | hu_pos
          · simp [← hu0]
          · have hv : 0 ≤ qc * dy := nonneg_of_mul_nonneg_right huv hu_pos
            exact mul_nonneg (by have := tanh_mono hu; rwa [Real.tanh_zero] at this)
              (by have := tanh_mono hv; rwa [Real.tanh_zero] at this)
        · rcases eq_or_lt_of_le hu with hu0 | hu_neg
          · simp [hu0]
          · have hv : qc * dy ≤ 0 := nonpos_of_mul_nonneg_right huv hu_neg
            exact mul_nonneg_of_nonpos_of_nonpos
              (by have := tanh_mono hu; rwa [Real.tanh_zero] at this)
              (by have := tanh_mono hv; rwa [Real.tanh_zero] at this)
      have hlt1 : Real.tanh (pc * dx) * Real.tanh (qc * dy) < 1 := by
        have h1 : |Real.tanh (pc * dx)| < 1 := by rw [abs_tanh_eq_tanh_abs]; exact tanh_lt_one _
        have h2 : |Real.tanh (qc * dy)| < 1 := by rw [abs_tanh_eq_tanh_abs]; exact tanh_lt_one _
        have h3 : |Real.tanh (pc * dx) * Real.tanh (qc * dy)| < 1 := by
          rw [abs_mul]; nlinarith only [h1, h2, abs_nonneg (Real.tanh (pc * dx)), abs_nonneg (Real.tanh (qc * dy))]
        exact (abs_lt.mp h3).2
      rw [le_div_iff₀ (by linarith)]; linarith
    · set pMaxR := Real.tanh (pcB.absMax.mid * dxHiR) * Real.tanh (qcB.absMax.mid * dyHiR)
      have hpMaxB : Bmem pMaxB pMaxR := by
        rw [hpMax_eq]
        exact Bmem_mul (Bmem_tanhNonnegB (Bmem_mul (Bmem_absMax_self _) hdxHi))
          (Bmem_tanhNonnegB (Bmem_mul (Bmem_absMax_self _) hdyHi))
      refine ⟨(1 - pMaxR) / (1 + pMaxR), Bmem_div (Bmem_sub Bmem_one hpMaxB) (Bmem_add Bmem_one hpMaxB), ?_⟩
      rw [cosh_add_div_cosh_sub]
      have hcosh_ok : (B.div (B.sub B.one pMaxB) (B.add B.one pMaxB)).ok = true := by
        have := B.pos_ok hcosh_pos_b; rw [hcosh_eq, if_neg hpcqc] at this; exact this
      have hpMax_ok : pMaxB.ok = true := (B.sub_ok (B.div_ok hcosh_ok).1).2
      have hpc_ok : pcB.ok = true := by
        have h1 := hpMax_ok; rw [hpMax_eq] at h1
        have h2 := (B.mul_ok (B.tanhNonnegB_ok (B.mul_ok h1).1)).1
        rwa [B.absMax_ok] at h2
      have hqc_ok : qcB.ok = true := by
        have h1 := hpMax_ok; rw [hpMax_eq] at h1
        have h2 := (B.mul_ok (B.tanhNonnegB_ok (B.mul_ok h1).2)).1
        rwa [B.absMax_ok] at h2
      have hth_u : |Real.tanh (pc * dx)| ≤ Real.tanh (pcB.absMax.mid * dxHiR) := by
        rw [abs_tanh_eq_tanh_abs, abs_mul, abs_of_nonneg hdx_nn]
        exact tanh_mono (mul_le_mul (abs_le_absMax_mid hpcB hpc_ok) hdx_bd hdx_nn (absMax_mid_nonneg _))
      have hth_v : |Real.tanh (qc * dy)| ≤ Real.tanh (qcB.absMax.mid * dyHiR) := by
        rw [abs_tanh_eq_tanh_abs, abs_mul, abs_of_nonneg hdy_nn]
        exact tanh_mono (mul_le_mul (abs_le_absMax_mid hqcB hqc_ok) hdy_bd hdy_nn (absMax_mid_nonneg _))
      have hpMax_ge : |Real.tanh (pc * dx) * Real.tanh (qc * dy)| ≤ pMaxR := by
        rw [abs_mul]
        exact mul_le_mul hth_u hth_v (abs_nonneg _) (le_trans (abs_nonneg _) hth_u)
      have hpMax_lt1 : pMaxR < 1 := by
        have h1 : 0 ≤ Real.tanh (pcB.absMax.mid * dxHiR) := le_trans (abs_nonneg _) hth_u
        have h2 : 0 ≤ Real.tanh (qcB.absMax.mid * dyHiR) := le_trans (abs_nonneg _) hth_v
        have h3 := tanh_lt_one (pcB.absMax.mid * dxHiR)
        have h4 := tanh_lt_one (qcB.absMax.mid * dyHiR)
        nlinarith only [h1, h2, h3, h4]
      have htv_lo : -pMaxR ≤ Real.tanh (pc * dx) * Real.tanh (qc * dy) := (abs_le.mp hpMax_ge).1
      have htv_lt1 : Real.tanh (pc * dx) * Real.tanh (qc * dy) < 1 :=
        lt_of_le_of_lt (abs_le.mp hpMax_ge).2 hpMax_lt1
      rw [div_le_div_iff₀ (by linarith [le_trans (abs_nonneg _) hpMax_ge]) (by linarith)]
      nlinarith only [htv_lo, htv_lt1, hpMax_lt1, le_trans (abs_nonneg _) hpMax_ge]
  obtain ⟨cRatR, hcRatB, hcRat_le⟩ := hcosh_ex
  have hexpoR_mem : Bmem expoB (-(2 * rm * (dxHiR * dyHiR)) / (1 - rm ^ 2) - 2 * M) := by
    rw [hexpo_eq]
    have h1 := Bmem_scalePow2 (Bmem_mul hrmB (Bmem_mul hdxHi hdyHi)) 1
    rw [show rm * (dxHiR * dyHiR) * (2 : ℝ) ^ (1 : Int) = 2 * rm * (dxHiR * dyHiR) by norm_num; ring] at h1
    have h2 := Bmem_neg (Bmem_mul h1 (Bmem_inv (Bmem_sub Bmem_one (Bmem_sq hrmB))))
    rw [← div_eq_mul_inv, ← neg_div] at h2
    have h3 := Bmem_scalePow2 (Bmem_upperBall_ubOf (B.mul jb.K.absMax drhoB)) 1
    rw [← hlogM_eq] at h3
    have hM_eq : (B.mul jb.K.absMax drhoB).ubOf = M := by
      dsimp [M]; rw [hlogM_eq]; exact (B.upperBall_ubOf _).symm
    rw [hM_eq, show (2 : ℝ) ^ (1 : Int) = 2 by norm_num, mul_comm M 2] at h3
    exact Bmem_sub h2 h3
  have htLoR_mem : Bmem tLoB ((wS / wO) * (Real.exp (-(2 * rm * (dxHiR * dyHiR)) / (1 - rm ^ 2) - 2 * M) * cRatR)) := by
    rw [htLo_eq]; exact Bmem_mul (Bmem_div hc.hwSam hc.hwOpp) (Bmem_mul (Bmem_exp16 hexpoR_mem) hcRatB)
  have h1 := lbOf_le_of_Bmem htLoR_mem htLo_ok
  have hcRat_pos : 0 < cRatR := B.pos_sound hcosh_pos_b hcRatB
  have hxp_eq : xp = xc + dx := by dsimp [xc, dx]; ring
  have hxm_eq : xm = xc - dx := by dsimp [xc, dx]; ring
  have hyp_eq : yp = yc + dy := by dsimp [yc, dy]; ring
  have hym_eq : ym = yc - dy := by dsimp [yc, dy]; ring
  have hfixed := ellBeta_fixed_rho_ratio hrm_lt xc yc dx dy
  rw [← hxp_eq, ← hxm_eq, ← hyp_eq, ← hym_eq] at hfixed
  have hnum_ge : Real.exp (-M) * (ellBeta xp yp rm + ellBeta xm ym rm) ≤
      ellBeta xp yp (ellRho sp xp yp) + ellBeta xm ym (ellRho sp xm ym) := by
    linarith [hβ_lo xp yp hxp_box hyp_box hxp_d hyp_d, hβ_lo xm ym hxm_box hym_box hxm_d hym_d]
  have hden_le : ellBeta xp ym (ellRho sp xp ym) + ellBeta xm yp (ellRho sp xm yp) ≤
      Real.exp M * (ellBeta xp ym rm + ellBeta xm yp rm) := by
    linarith [hβ_hi xp ym hxp_box hym_box hxp_d hym_d, hβ_hi xm yp hxm_box hyp_box hxm_d hyp_d]
  have hden_r_pos : 0 < ellBeta xp ym (ellRho sp xp ym) + ellBeta xm yp (ellRho sp xm yp) :=
    add_pos (ellBeta_pos (hc.hsp.abs_ellRho_lt_one xp ym) xp ym)
      (ellBeta_pos (hc.hsp.abs_ellRho_lt_one xm yp) xm yp)
  have hrat_β : Real.exp (-2 * M) * ((ellBeta xp yp rm + ellBeta xm ym rm) /
      (ellBeta xp ym rm + ellBeta xm yp rm)) ≤
      (ellBeta xp yp (ellRho sp xp yp) + ellBeta xm ym (ellRho sp xm ym)) /
      (ellBeta xp ym (ellRho sp xp ym) + ellBeta xm yp (ellRho sp xm yp)) := by
    have hex : Real.exp (-M) / Real.exp M = Real.exp (-2 * M) := exp_neg_div_exp M
    calc Real.exp (-2 * M) * ((ellBeta xp yp rm + ellBeta xm ym rm) / (ellBeta xp ym rm + ellBeta xm yp rm))
        = (Real.exp (-M) * (ellBeta xp yp rm + ellBeta xm ym rm)) /
            (Real.exp M * (ellBeta xp ym rm + ellBeta xm yp rm)) := by
            rw [← hex, mul_div_mul_comm]
      _ ≤ (ellBeta xp yp (ellRho sp xp yp) + ellBeta xm ym (ellRho sp xm ym)) /
            (ellBeta xp ym (ellRho sp xp ym) + ellBeta xm yp (ellRho sp xm yp)) :=
            div_le_div₀ (add_pos (ellBeta_pos (hc.hsp.abs_ellRho_lt_one xp yp) xp yp)
              (ellBeta_pos (hc.hsp.abs_ellRho_lt_one xm ym) xm ym)).le hnum_ge hden_r_pos hden_le
  have hexp_le : Real.exp (-(2 * rm * (dxHiR * dyHiR)) / (1 - rm ^ 2) - 2 * M) ≤
      Real.exp (-2 * M) * Real.exp (-(2 * rm * dx * dy) / (1 - rm ^ 2)) := by
    rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
    have hxy : dx * dy ≤ dxHiR * dyHiR := mul_le_mul hdx_bd hdy_bd hdy_nn (le_trans hdx_nn hdx_bd)
    have hdiv : 2 * rm * (dx * dy) / (1 - rm ^ 2) ≤ 2 * rm * (dxHiR * dyHiR) / (1 - rm ^ 2) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hxy (mul_nonneg (by norm_num) hrm_pos.le)) hsm2_pos.le
    linarith [show -(2 * rm * dx * dy) / (1 - rm ^ 2) = -(2 * rm * (dx * dy) / (1 - rm ^ 2)) by ring,
      show -(2 * rm * (dxHiR * dyHiR)) / (1 - rm ^ 2) = -(2 * rm * (dxHiR * dyHiR) / (1 - rm ^ 2)) by ring]
  have hWrat : (wS * (ellBeta xp yp (ellRho sp xp yp) + ellBeta xm ym (ellRho sp xm ym))) /
      (wO * (ellBeta xp ym (ellRho sp xp ym) + ellBeta xm yp (ellRho sp xm yp))) =
      (wS / wO) * ((ellBeta xp yp (ellRho sp xp yp) + ellBeta xm ym (ellRho sp xm ym)) /
      (ellBeta xp ym (ellRho sp xp ym) + ellBeta xm yp (ellRho sp xm yp))) := by
    field_simp [hwOpp_pos.ne', hden_r_pos.ne']
  rw [hWrat]
  refine le_trans h1 (mul_le_mul_of_nonneg_left ?_ (div_nonneg hwSam_pos.le hwOpp_pos.le))
  calc Real.exp (-(2 * rm * (dxHiR * dyHiR)) / (1 - rm ^ 2) - 2 * M) * cRatR
      ≤ (Real.exp (-2 * M) * Real.exp (-(2 * rm * dx * dy) / (1 - rm ^ 2))) *
          (Real.cosh (pc * dx + qc * dy) / Real.cosh (pc * dx - qc * dy)) :=
        mul_le_mul hexp_le hcRat_le hcRat_pos.le (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
    _ = Real.exp (-2 * M) * ((ellBeta xp yp rm + ellBeta xm ym rm) /
          (ellBeta xp ym rm + ellBeta xm yp rm)) := by rw [mul_assoc, hfixed]
    _ ≤ _ := hrat_β

set_option maxHeartbeats 800000 in
/-- **Soundness of Rule 3 (`checkConeCSCore`)**: certifies `0 ≤ twoPtOp sp.r (ellPhiTilde sp)`
on any point `(a, b, h, l)` with `a + b ≤ 1`, `h, l ≥ 0`, and all ray quantiles inside `(xBox, yBox)`
with half-widths bounded by `(dxHi, dyHi)`. -/
theorem checkConeCSCore_sound {ctx : EllCtx} {sp : EllSpec} {signKNeg : Bool}
    (hc : EllCtxValid ctx sp signKNeg)
    {xCone yCone dxHi dyHi xBox yBox : B} {dxHiR dyHiR : ℝ}
    (hdxHi : Bmem dxHi dxHiR) (hdyHi : Bmem dyHi dyHiR)
    (hchk : checkConeCSCore ctx xCone yCone dxHi dyHi xBox yBox = true)
    {a b h l : ℝ} (hh0 : 0 ≤ h) (hl0 : 0 ≤ l) (hsum : a + b ≤ 1)
    (hap : a + h ∈ Ioo (0 : ℝ) 1) (ham : a - h ∈ Ioo (0 : ℝ) 1)
    (hbp : b + l ∈ Ioo (0 : ℝ) 1) (hbm : b - l ∈ Ioo (0 : ℝ) 1)
    (hxBox_lo : Bmem xBox (gaussInv (a - h))) (hxBox_hi : Bmem xBox (gaussInv (a + h)))
    (hyBox_lo : Bmem yBox (gaussInv (b - l))) (hyBox_hi : Bmem yBox (gaussInv (b + l)))
    (hxCone_eq : ∀ x, Bmem xBox x → Bmem xCone x)
    (hyCone_eq : ∀ y, Bmem yBox y → Bmem yCone y)
    (hdx_le : (gaussInv (a + h) - gaussInv (a - h)) / 2 ≤ dxHiR)
    (hdy_le : (gaussInv (b + l) - gaussInv (b - l)) / 2 ≤ dyHiR) :
    0 ≤ twoPtOp sp.r (ellPhiTilde sp) a b h (if signKNeg then -l else l) := by
  -- Reduce to `0 ≤ twoPtOp sp.r (ellF sp) a b h k` (since `M_0(a, b) = 0` when `a + b ≤ 1`!).
  have hapI : a + h ∈ Icc (0 : ℝ) 1 := ⟨hap.1.le, hap.2.le⟩
  have hamI : a - h ∈ Icc (0 : ℝ) 1 := ⟨ham.1.le, ham.2.le⟩
  have hbpI : b + l ∈ Icc (0 : ℝ) 1 := ⟨hbp.1.le, hbp.2.le⟩
  have hbmI : b - l ∈ Icc (0 : ℝ) 1 := ⟨hbm.1.le, hbm.2.le⟩
  have hk_bp : b + (if signKNeg then -l else l) ∈ Icc (0 : ℝ) 1 := by
    cases signKNeg <;> simp only [Bool.false_eq_true, ↓reduceIte, ← sub_eq_add_neg] <;> assumption
  have hk_bm : b - (if signKNeg then -l else l) ∈ Icc (0 : ℝ) 1 := by
    cases signKNeg <;> simp only [Bool.false_eq_true, ↓reduceIte, sub_neg_eq_add] <;> assumption
  apply twoPtOp_ellPhiTilde_nonneg_of_phiHat hc.hsp hc.hsb_sin hapI hamI hk_bp hk_bm
  have hr1 : sp.r < 1 := lt_trans hc.hsp.r_lt_r0 (lt_trans hc.hsp.r0_lt_r1 hc.hsp.r1_lt_one)
  have hwOpp_pos : 0 < wOppVal sp.r signKNeg := wOppVal_pos hc.hsp.r_pos hr1 signKNeg
  have hwSam_pos : 0 < wSamVal sp.r signKNeg := wSamVal_pos hc.hsp.r_pos hr1 signKNeg
  suffices hF_nn : 0 ≤ twoPtOp sp.r (ellF sp) a b h (if signKNeg then -l else l) by
    rw [twoPtOp_eq_wOpp_wSam] at hF_nn ⊢
    unfold ellPhiHat
    have hm0_ab : max (0 : ℝ) (a + b - 1) = 0 := max_eq_left (by linarith)
    have hM_nn : 0 ≤ wOppVal sp.r signKNeg * (max 0 (a + h + (b - l) - 1) + max 0 (a - h + (b + l) - 1)) +
        wSamVal sp.r signKNeg * (max 0 (a + h + (b + l) - 1) + max 0 (a - h + (b - l) - 1)) -
        max 0 (a + b - 1) := by
      rw [hm0_ab, sub_zero]
      have h1 : 0 ≤ max (0 : ℝ) (a + h + (b - l) - 1) := le_max_left _ _
      have h2 : 0 ≤ max (0 : ℝ) (a - h + (b + l) - 1) := le_max_left _ _
      have h3 : 0 ≤ max (0 : ℝ) (a + h + (b + l) - 1) := le_max_left _ _
      have h4 : 0 ≤ max (0 : ℝ) (a - h + (b - l) - 1) := le_max_left _ _
      nlinarith
    have hid : wOppVal sp.r signKNeg * (sp.c_ell * ellF sp (a + h) (b - l) + (1 - sp.c_ell) * max 0 (a + h + (b - l) - 1) +
        (sp.c_ell * ellF sp (a - h) (b + l) + (1 - sp.c_ell) * max 0 (a - h + (b + l) - 1))) +
        wSamVal sp.r signKNeg * (sp.c_ell * ellF sp (a + h) (b + l) + (1 - sp.c_ell) * max 0 (a + h + (b + l) - 1) +
        (sp.c_ell * ellF sp (a - h) (b - l) + (1 - sp.c_ell) * max 0 (a - h + (b - l) - 1))) -
        (sp.c_ell * ellF sp a b + (1 - sp.c_ell) * max 0 (a + b - 1)) =
        sp.c_ell * (wOppVal sp.r signKNeg * (ellF sp (a + h) (b - l) + ellF sp (a - h) (b + l)) +
          wSamVal sp.r signKNeg * (ellF sp (a + h) (b + l) + ellF sp (a - h) (b - l)) - ellF sp a b) +
        (1 - sp.c_ell) * (wOppVal sp.r signKNeg * (max 0 (a + h + (b - l) - 1) + max 0 (a - h + (b + l) - 1)) +
          wSamVal sp.r signKNeg * (max 0 (a + h + (b + l) - 1) + max 0 (a - h + (b - l) - 1)) -
          max 0 (a + b - 1)) := by ring
    rw [hid]; nlinarith [hc.hsp.c_pos, hc.hsp.c_lt_one]
  -- Now prove `0 ≤ twoPtOp sp.r (ellF sp) a b h k` by integrating `g_F''(t) ≥ 0` twice from `t = 0` to `1`!
  rw [twoPtOp_eq_wOpp_wSam]
  set wO := wOppVal sp.r signKNeg
  set wS := wSamVal sp.r signKNeg
  let gF : ℝ → ℝ := fun t =>
    wO * (ellF sp (a + t * h) (b - t * l) + ellF sp (a - t * h) (b + t * l)) +
    wS * (ellF sp (a + t * h) (b + t * l) + ellF sp (a - t * h) (b - t * l)) - ellF sp a b
  let gF' : ℝ → ℝ := fun t =>
    wO * (h * ellFa sp (a + t * h) (b - t * l) - l * ellFb sp (a + t * h) (b - t * l) -
          h * ellFa sp (a - t * h) (b + t * l) + l * ellFb sp (a - t * h) (b + t * l)) +
    wS * (h * ellFa sp (a + t * h) (b + t * l) + l * ellFb sp (a + t * h) (b + t * l) -
          h * ellFa sp (a - t * h) (b - t * l) - l * ellFb sp (a - t * h) (b - t * l))
  have hmem_t : ∀ t ∈ Icc (0 : ℝ) 1,
      a + t * h ∈ Ioo (0 : ℝ) 1 ∧ a - t * h ∈ Ioo (0 : ℝ) 1 ∧
      b + t * l ∈ Ioo (0 : ℝ) 1 ∧ b - t * l ∈ Ioo (0 : ℝ) 1 := fun t ht =>
    ⟨⟨by nlinarith [hap.1, ham.1, ht.1, ht.2], by nlinarith [hap.2, ham.2, ht.1, ht.2]⟩,
     ⟨by nlinarith [hap.1, ham.1, ht.1, ht.2], by nlinarith [hap.2, ham.2, ht.1, ht.2]⟩,
     ⟨by nlinarith [hbp.1, hbm.1, ht.1, ht.2], by nlinarith [hbp.2, hbm.2, ht.1, ht.2]⟩,
     ⟨by nlinarith [hbp.1, hbm.1, ht.1, ht.2], by nlinarith [hbp.2, hbm.2, ht.1, ht.2]⟩⟩
  have hgF0 : gF 0 = 0 := by
    dsimp [gF]; simp only [zero_mul, add_zero, sub_zero]
    linear_combination ellF sp a b * wOppVal_add_wSamVal sp.r signKNeg
  have hgF'0 : gF' 0 = 0 := by dsimp [gF']; simp only [zero_mul, add_zero, sub_zero]; ring
  have hgF_d : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt gF (gF' t) t := fun t ht => by
    obtain ⟨hap_t, ham_t, hbp_t, hbm_t⟩ := hmem_t t ht
    have hdp : HasDerivAt (fun τ => a + τ * h) h t := by
      simpa using ((hasDerivAt_id t).mul_const h).const_add a
    have hdm : HasDerivAt (fun τ => a - τ * h) (-h) t := by
      simpa using ((hasDerivAt_id t).mul_const h).const_sub a
    have hep : HasDerivAt (fun τ => b + τ * l) l t := by
      simpa using ((hasDerivAt_id t).mul_const l).const_add b
    have hem : HasDerivAt (fun τ => b - τ * l) (-l) t := by
      simpa using ((hasDerivAt_id t).mul_const l).const_sub b
    have h1 := hasDerivAt_ellF_comp hc.hsp (u := fun τ => a + τ * h) (v := fun τ => b - τ * l) hap_t hbm_t hdp hem
    have h2 := hasDerivAt_ellF_comp hc.hsp (u := fun τ => a - τ * h) (v := fun τ => b + τ * l) ham_t hbp_t hdm hep
    have h3 := hasDerivAt_ellF_comp hc.hsp (u := fun τ => a + τ * h) (v := fun τ => b + τ * l) hap_t hbp_t hdp hep
    have h4 := hasDerivAt_ellF_comp hc.hsp (u := fun τ => a - τ * h) (v := fun τ => b - τ * l) ham_t hbm_t hdm hem
    exact ((((h1.add h2).const_mul wO).add ((h3.add h4).const_mul wS)).sub_const (ellF sp a b)).congr_deriv
      (by dsimp [gF']; ring)
  -- Unpack `checkConeCSCore` checks once as opaque existential fvars (ZERO kernel recursion!).
  obtain ⟨rmB, jb, drhoB, logMHiB, pcB, qcB, pMaxB, coshRatioLoB, expoB, tLoB, rhsB,
    hrm_eq, hjb_eq, hdrho_eq, hlogM_eq, hpc_eq, hqc_eq, hpMax_eq, hcosh_eq, hexpo_eq, htLo_eq, hrhs_eq,
    hnn', hpos1', hcosh_pos_b, htLo_pos_b, hfinal⟩ :=
    checkConeCSCore_unpack ctx xCone yCone dxHi dyHi xBox yBox hchk
  suffices hgoal : 0 ≤ wO * (ellF sp (a + h) (b - l) + ellF sp (a - h) (b + l)) +
      wS * (ellF sp (a + h) (b + l) + ellF sp (a - h) (b - l)) - ellF sp a b by exact hgoal
  ·
      have htLo_ok : tLoB.ok = true := B.pos_ok htLo_pos_b
      have hexpo_ok : expoB.ok = true := by
        have h1 := htLo_ok; rw [htLo_eq] at h1
        exact B.exp16_ok (B.mul_ok (B.mul_ok h1).2).1
      have hlogM_ok : logMHiB.ok = true := by
        have h1 := hexpo_ok; rw [hexpo_eq] at h1
        exact B.scalePow2_ok' (B.sub_ok h1).2
      have hlogM_raw_ok : (B.mul jb.K.absMax drhoB).ok = true := by
        have h1 := hlogM_ok; rw [hlogM_eq, B.upperBall_ok] at h1; exact h1
      have hK_ok : jb.K.ok = true := by
        have := (B.mul_ok hlogM_raw_ok).1; rwa [B.absMax_ok] at this
      have hdrho_ok : drhoB.ok = true := (B.mul_ok hlogM_raw_ok).2
      have hdrho1_ok : (B.add (B.mul jb.rx.absMax dxHi) (B.mul jb.ry.absMax dyHi)).ok = true := by
        have h1 := hdrho_ok; rw [hdrho_eq] at h1; exact (B.min_ok h1).1
      have hdrho2_ok : (B.sub jb.rho.upperBall jb.rho.lowerBall).ok = true := by
        have h1 := hdrho_ok; rw [hdrho_eq] at h1; exact (B.min_ok h1).2
      have hrx_ok : jb.rx.ok = true := by
        have := (B.mul_ok (B.add_ok hdrho1_ok).1).1; rwa [B.absMax_ok] at this
      have hry_ok : jb.ry.ok = true := by
        have := (B.mul_ok (B.add_ok hdrho1_ok).2).1; rwa [B.absMax_ok] at this
      have hrho_ok : jb.rho.ok = true := by
        have := (B.sub_ok hdrho2_ok).1; rwa [B.upperBall_ok] at this
      have hAt_ok : jb.At.ok = true := B.pos_ok hpos1'.1
      have hBt_ok : jb.Bt.ok = true := B.pos_ok hpos1'.2.1
      have hCt_ok : jb.Ct.ok = true := B.nonneg_ok hpos1'.2.2
      have hlb_mem : ∀ x : B, Bmem x x.lbOf := fun x _ => (Bin_iff_Icc x x.lbOf).mpr ⟨le_rfl, lbOf_le_ubOf x⟩
      have hAt_lo_pos : 0 < jb.At.lbOf := B.pos_sound hpos1'.1 (hlb_mem jb.At)
      have hBt_lo_pos : 0 < jb.Bt.lbOf := B.pos_sound hpos1'.2.1 (hlb_mem jb.Bt)
      have hCt_lo_nn : 0 ≤ jb.Ct.lbOf := B.nonneg_sound hpos1'.2.2 (hlb_mem jb.Ct)
      have htLo_lb_pos : 0 < tLoB.lbOf := B.pos_sound htLo_pos_b (hlb_mem tLoB)
      -- Prove `gF''(t) ≥ 0` for every `t ∈ [0, 1]`!
      have hgF'_mono : MonotoneOn gF' (Icc 0 1) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) ?_ ?_ ?_
        · -- `gF'` is continuous on `[0, 1]` because every term is differentiable on `[0, 1]`!
          intro t ht
          obtain ⟨hap_t, ham_t, hbp_t, hbm_t⟩ := hmem_t t ht
          have hdp : HasDerivAt (fun τ => a + τ * h) h t := by simpa using ((hasDerivAt_id t).mul_const h).const_add a
          have hdm : HasDerivAt (fun τ => a - τ * h) (-h) t := by simpa using ((hasDerivAt_id t).mul_const h).const_sub a
          have hep : HasDerivAt (fun τ => b + τ * l) l t := by simpa using ((hasDerivAt_id t).mul_const l).const_add b
          have hem : HasDerivAt (fun τ => b - τ * l) (-l) t := by simpa using ((hasDerivAt_id t).mul_const l).const_sub b
          have h1 := (hasDerivAt_ellFa_comp (u := fun τ => a + τ * h) (v := fun τ => b - τ * l) hc.hsp hap_t hbm_t hdp hem).continuousAt
          have h2 := (hasDerivAt_ellFb_comp (u := fun τ => a + τ * h) (v := fun τ => b - τ * l) hc.hsp hap_t hbm_t hdp hem).continuousAt
          have h3 := (hasDerivAt_ellFa_comp (u := fun τ => a - τ * h) (v := fun τ => b + τ * l) hc.hsp ham_t hbp_t hdm hep).continuousAt
          have h4 := (hasDerivAt_ellFb_comp (u := fun τ => a - τ * h) (v := fun τ => b + τ * l) hc.hsp ham_t hbp_t hdm hep).continuousAt
          have h5 := (hasDerivAt_ellFa_comp (u := fun τ => a + τ * h) (v := fun τ => b + τ * l) hc.hsp hap_t hbp_t hdp hep).continuousAt
          have h6 := (hasDerivAt_ellFb_comp (u := fun τ => a + τ * h) (v := fun τ => b + τ * l) hc.hsp hap_t hbp_t hdp hep).continuousAt
          have h7 := (hasDerivAt_ellFa_comp (u := fun τ => a - τ * h) (v := fun τ => b - τ * l) hc.hsp ham_t hbm_t hdm hem).continuousAt
          have h8 := (hasDerivAt_ellFb_comp (u := fun τ => a - τ * h) (v := fun τ => b - τ * l) hc.hsp ham_t hbm_t hdm hem).continuousAt
          dsimp [gF']; fun_prop
        · intro t ht
          obtain ⟨hap_t, ham_t, hbp_t, hbm_t⟩ := hmem_t t (interior_subset ht)
          have hdp : HasDerivAt (fun τ => a + τ * h) h t := by simpa using ((hasDerivAt_id t).mul_const h).const_add a
          have hdm : HasDerivAt (fun τ => a - τ * h) (-h) t := by simpa using ((hasDerivAt_id t).mul_const h).const_sub a
          have hep : HasDerivAt (fun τ => b + τ * l) l t := by simpa using ((hasDerivAt_id t).mul_const l).const_add b
          have hem : HasDerivAt (fun τ => b - τ * l) (-l) t := by simpa using ((hasDerivAt_id t).mul_const l).const_sub b
          have h1 := (hasDerivAt_ellFa_comp (u := fun τ => a + τ * h) (v := fun τ => b - τ * l) hc.hsp hap_t hbm_t hdp hem).const_mul h
          have h2 := (hasDerivAt_ellFb_comp (u := fun τ => a + τ * h) (v := fun τ => b - τ * l) hc.hsp hap_t hbm_t hdp hem).const_mul l
          have h3 := (hasDerivAt_ellFa_comp (u := fun τ => a - τ * h) (v := fun τ => b + τ * l) hc.hsp ham_t hbp_t hdm hep).const_mul h
          have h4 := (hasDerivAt_ellFb_comp (u := fun τ => a - τ * h) (v := fun τ => b + τ * l) hc.hsp ham_t hbp_t hdm hep).const_mul l
          have h5 := (hasDerivAt_ellFa_comp (u := fun τ => a + τ * h) (v := fun τ => b + τ * l) hc.hsp hap_t hbp_t hdp hep).const_mul h
          have h6 := (hasDerivAt_ellFb_comp (u := fun τ => a + τ * h) (v := fun τ => b + τ * l) hc.hsp hap_t hbp_t hdp hep).const_mul l
          have h7 := (hasDerivAt_ellFa_comp (u := fun τ => a - τ * h) (v := fun τ => b - τ * l) hc.hsp ham_t hbm_t hdm hem).const_mul h
          have h8 := (hasDerivAt_ellFb_comp (u := fun τ => a - τ * h) (v := fun τ => b - τ * l) hc.hsp ham_t hbm_t hdm hem).const_mul l
          exact (((((h1.sub h2).sub h3).add h4).const_mul wO).add
            ((((h5.add h6).sub h7).sub h8).const_mul wS)).differentiableAt.differentiableWithinAt
        · intro t ht
          have htI : t ∈ Icc (0 : ℝ) 1 := interior_subset ht
          obtain ⟨hap_t, ham_t, hbp_t, hbm_t⟩ := hmem_t t htI
          have hdp : HasDerivAt (fun τ => a + τ * h) h t := by simpa using ((hasDerivAt_id t).mul_const h).const_add a
          have hdm : HasDerivAt (fun τ => a - τ * h) (-h) t := by simpa using ((hasDerivAt_id t).mul_const h).const_sub a
          have hep : HasDerivAt (fun τ => b + τ * l) l t := by simpa using ((hasDerivAt_id t).mul_const l).const_add b
          have hem : HasDerivAt (fun τ => b - τ * l) (-l) t := by simpa using ((hasDerivAt_id t).mul_const l).const_sub b
          set xp := gaussInv (a + t * h); set xm := gaussInv (a - t * h)
          set yp := gaussInv (b + t * l); set ym := gaussInv (b - t * l)
          have h1 := (hasDerivAt_ellFa_comp (u := fun τ => a + τ * h) (v := fun τ => b - τ * l) hc.hsp hap_t hbm_t hdp hem).const_mul h
          have h2 := (hasDerivAt_ellFb_comp (u := fun τ => a + τ * h) (v := fun τ => b - τ * l) hc.hsp hap_t hbm_t hdp hem).const_mul l
          have h3 := (hasDerivAt_ellFa_comp (u := fun τ => a - τ * h) (v := fun τ => b + τ * l) hc.hsp ham_t hbp_t hdm hep).const_mul h
          have h4 := (hasDerivAt_ellFb_comp (u := fun τ => a - τ * h) (v := fun τ => b + τ * l) hc.hsp ham_t hbp_t hdm hep).const_mul l
          have h5 := (hasDerivAt_ellFa_comp (u := fun τ => a + τ * h) (v := fun τ => b + τ * l) hc.hsp hap_t hbp_t hdp hep).const_mul h
          have h6 := (hasDerivAt_ellFb_comp (u := fun τ => a + τ * h) (v := fun τ => b + τ * l) hc.hsp hap_t hbp_t hdp hep).const_mul l
          have h7 := (hasDerivAt_ellFa_comp (u := fun τ => a - τ * h) (v := fun τ => b - τ * l) hc.hsp ham_t hbm_t hdm hem).const_mul h
          have h8 := (hasDerivAt_ellFb_comp (u := fun τ => a - τ * h) (v := fun τ => b - τ * l) hc.hsp ham_t hbm_t hdm hem).const_mul l
          have hgF'' : HasDerivAt gF' _ t := ((((h1.sub h2).sub h3).add h4).const_mul wO).add
            ((((h5.add h6).sub h7).sub h8).const_mul wS)
          rw [hgF''.deriv]
          clear h1 h2 h3 h4 h5 h6 h7 h8 hgF'' hdp hdm hep hem
          -- Quantile interval containment for `xp, xm ∈ xBox` and `yp, ym ∈ yBox`!
          have hth_nn : 0 ≤ t * h := mul_nonneg htI.1 hh0
          have hth_le : t * h ≤ h := mul_le_of_le_one_left hh0 htI.2
          have htl_nn : 0 ≤ t * l := mul_nonneg htI.1 hl0
          have htl_le : t * l ≤ l := mul_le_of_le_one_left hl0 htI.2
          have hinv_mono : ∀ {u₁ u₂ : ℝ}, 0 < u₁ → u₂ < 1 → u₁ ≤ u₂ → gaussInv u₁ ≤ gaussInv u₂ :=
            fun hu₁ hu₂ hle => strictMonoOn_gaussInv.monotoneOn ⟨hu₁, lt_of_le_of_lt hle hu₂⟩
              ⟨lt_of_lt_of_le hu₁ hle, hu₂⟩ hle
          have hxm_le_xp : xm ≤ xp := hinv_mono ham_t.1 hap_t.2 (by linarith)
          have hym_le_yp : ym ≤ yp := hinv_mono hbm_t.1 hbp_t.2 (by linarith)
          have hmem_xBox : ∀ x : ℝ, gaussInv (a - h) ≤ x → x ≤ gaussInv (a + h) → Bmem xBox x := fun x h1 h2 hok =>
            (Bin_iff_Icc xBox x).mpr ⟨le_trans ((Bin_iff_Icc xBox _).mp (hxBox_lo hok)).1 h1,
              le_trans h2 ((Bin_iff_Icc xBox _).mp (hxBox_hi hok)).2⟩
          have hmem_yBox : ∀ y : ℝ, gaussInv (b - l) ≤ y → y ≤ gaussInv (b + l) → Bmem yBox y := fun y h1 h2 hok =>
            (Bin_iff_Icc yBox y).mpr ⟨le_trans ((Bin_iff_Icc yBox _).mp (hyBox_lo hok)).1 h1,
              le_trans h2 ((Bin_iff_Icc yBox _).mp (hyBox_hi hok)).2⟩
          have hxp_box : Bmem xBox xp := hmem_xBox xp (hinv_mono ham.1 hap_t.2 (by linarith))
            (hinv_mono hap_t.1 hap.2 (by linarith))
          have hxm_box : Bmem xBox xm := hmem_xBox xm (hinv_mono ham.1 ham_t.2 (by linarith))
            (hinv_mono ham_t.1 hap.2 (by linarith))
          have hyp_box : Bmem yBox yp := hmem_yBox yp (hinv_mono hbm.1 hbp_t.2 (by linarith))
            (hinv_mono hbp_t.1 hbp.2 (by linarith))
          have hym_box : Bmem yBox ym := hmem_yBox ym (hinv_mono hbm.1 hbm_t.2 (by linarith))
            (hinv_mono hbm_t.1 hbp.2 (by linarith))
          set xc := (xp + xm) / 2; set yc := (yp + ym) / 2
          set dx := (xp - xm) / 2; set dy := (yp - ym) / 2
          have hdx_nn : 0 ≤ dx := by dsimp [dx]; linarith
          have hdy_nn : 0 ≤ dy := by dsimp [dy]; linarith
          have hdx_bd : dx ≤ dxHiR := by
            have h1 := hinv_mono ham.1 ham_t.2 (by linarith)
            have h2 := hinv_mono hap_t.1 hap.2 (by linarith)
            dsimp [dx]; linarith
          have hdy_bd : dy ≤ dyHiR := by
            have h1 := hinv_mono hbm.1 hbm_t.2 (by linarith)
            have h2 := hinv_mono hbp_t.1 hbp.2 (by linarith)
            dsimp [dy]; linarith
          have hxc_box : Bmem xBox xc := hmem_xBox xc
            (by have := hinv_mono ham.1 ham_t.2 (by linarith); dsimp [xc]; linarith)
            (by have := hinv_mono hap_t.1 hap.2 (by linarith); dsimp [xc]; linarith)
          have hyc_box : Bmem yBox yc := hmem_yBox yc
            (by have := hinv_mono hbm.1 hbm_t.2 (by linarith); dsimp [yc]; linarith)
            (by have := hinv_mono hbp_t.1 hbp.2 (by linarith); dsimp [yc]; linarith)
          have hxc_cone : Bmem xCone xc := hxCone_eq xc hxc_box
          have hyc_cone : Bmem yCone yc := hyCone_eq yc hyc_box
          have hjb_of : ∀ {x y : ℝ}, Bmem xBox x → Bmem yBox y →
              Bmem jb.rho (ellRho sp x y) ∧
              Bmem jb.rx (-(ellDex sp x y * ellSx sp x y)) ∧
              Bmem jb.ry (-(ellDex sp x y * ellSy sp x y)) ∧
              Bmem jb.At (ellAtilde sp x y) ∧
              Bmem jb.Bt (ellBtilde sp x y) ∧
              Bmem jb.Ct (ellCtilde sp x y) ∧
              Bmem jb.K (ellK sp x y) := fun hx hy => by
            rw [hjb_eq]; exact Bmem_evalEllJetXY hc.hsp hc.hsb hx hy
          have htLo_le_τ := cone_tLo_ratio_bound hc hrm_eq hlogM_eq hpc_eq hqc_eq hpMax_eq hcosh_eq hexpo_eq htLo_eq
            hcosh_pos_b htLo_ok hdxHi hdyHi hxm_le_xp hym_le_yp hdx_bd hdy_bd hxc_cone hyc_cone
            hxp_box hxm_box hyp_box hym_box (fun x y hxb hyb hxd hyd =>
              cone_logBeta_corner_bound hc.hsp hc.hsb hjb_eq hdrho_eq hlogM_eq
                hlogM_raw_ok hK_ok hrx_ok hry_ok hrho_ok hdxHi hdyHi hdx_bd hdy_bd
                hxc_box hyc_box hxb hyb hxd hyd)
          have hpxp := gaussPdf_pos xp; have hpxm := gaussPdf_pos xm
          have hpyp := gaussPdf_pos yp; have hpym := gaussPdf_pos ym
          have hAt1 := lbOf_le_of_Bmem (hjb_of hxp_box hym_box).2.2.2.1 hAt_ok
          have hAt2 := lbOf_le_of_Bmem (hjb_of hxm_box hyp_box).2.2.2.1 hAt_ok
          have hAt3 := lbOf_le_of_Bmem (hjb_of hxp_box hyp_box).2.2.2.1 hAt_ok
          have hAt4 := lbOf_le_of_Bmem (hjb_of hxm_box hym_box).2.2.2.1 hAt_ok
          have hBt1 := lbOf_le_of_Bmem (hjb_of hxp_box hym_box).2.2.2.2.1 hBt_ok
          have hBt2 := lbOf_le_of_Bmem (hjb_of hxm_box hyp_box).2.2.2.2.1 hBt_ok
          have hBt3 := lbOf_le_of_Bmem (hjb_of hxp_box hyp_box).2.2.2.2.1 hBt_ok
          have hBt4 := lbOf_le_of_Bmem (hjb_of hxm_box hym_box).2.2.2.2.1 hBt_ok
          have hCt1 := le_ubOf_of_Bmem (hjb_of hxp_box hym_box).2.2.2.2.2.1 hCt_ok
          have hCt2 := le_ubOf_of_Bmem (hjb_of hxm_box hyp_box).2.2.2.2.2.1 hCt_ok
          have hCt3 := lbOf_le_of_Bmem (hjb_of hxp_box hyp_box).2.2.2.2.2.1 hCt_ok
          have hCt4 := lbOf_le_of_Bmem (hjb_of hxm_box hym_box).2.2.2.2.2.1 hCt_ok
          rw [cone_deriv2_quad_eq hpxp.ne' hpxm.ne' hpyp.ne' hpym.ne']
          have hβ1p : 0 < ellBeta xp ym (ellRho sp xp ym) := ellBeta_pos (hc.hsp.abs_ellRho_lt_one xp ym) xp ym
          have hβ2p : 0 < ellBeta xm yp (ellRho sp xm yp) := ellBeta_pos (hc.hsp.abs_ellRho_lt_one xm yp) xm yp
          have hβ3p : 0 < ellBeta xp yp (ellRho sp xp yp) := ellBeta_pos (hc.hsp.abs_ellRho_lt_one xp yp) xp yp
          have hβ4p : 0 < ellBeta xm ym (ellRho sp xm ym) := ellBeta_pos (hc.hsp.abs_ellRho_lt_one xm ym) xm ym
          have hrhs_mem : Bmem rhsB (jb.Ct.ubOf - jb.Ct.lbOf * tLoB.lbOf) := by
            rw [hrhs_eq]
            exact Bmem_sub (Bmem_upperBall_ubOf _) (Bmem_mul (Bmem_lowerBall_lbOf _) (Bmem_lowerBall_lbOf _))
          have hbranch : jb.Ct.ubOf - jb.Ct.lbOf * tLoB.lbOf ≤ 0 ∨
              (jb.Ct.ubOf - jb.Ct.lbOf * tLoB.lbOf ≤ rhsB.ubOf ∧
               rhsB.ubOf ^ 2 < jb.At.lbOf * jb.Bt.lbOf * (1 + tLoB.lbOf) ^ 2) := by
            rcases hfinal with hnp | hlt_chk
            · exact Or.inl (B.nonpos_sound hnp hrhs_mem)
            · refine Or.inr ⟨le_ubOf_of_Bmem hrhs_mem (by
                  have := B.sq_ok (B.lt_ok hlt_chk).1; rwa [B.upperBall_ok] at this), ?_⟩
              exact B.lt_sound hlt_chk
                (Bmem_sq (Bmem_upperBall_ubOf _))
                (Bmem_mul (Bmem_mul (Bmem_lowerBall_lbOf _) (Bmem_lowerBall_lbOf _))
                  (Bmem_sq (Bmem_add Bmem_one (Bmem_lowerBall_lbOf _))))
          exact cone_quad_nonneg hh0 hl0 hwOpp_pos hwSam_pos hβ1p hβ2p hβ3p hβ4p
            hpxp hpxm hpyp hpym hAt_lo_pos hBt_lo_pos hCt_lo_nn htLo_lb_pos
            hAt1 hAt2 hAt3 hAt4 hBt1 hBt2 hBt3 hBt4 hCt1 hCt2 hCt3 hCt4 htLo_le_τ hbranch
      -- Integrate `gF'(t) ≥ gF'(0) = 0` from `t = 0` to `1`!
      have hgF_mono : MonotoneOn gF (Icc 0 1) :=
        monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
          (fun t ht => (hgF_d t ht).continuousAt.continuousWithinAt)
          (fun t ht => (hgF_d t (interior_subset ht)).differentiableAt.differentiableWithinAt)
          (fun t ht => by
            have htI := interior_subset ht
            rw [(hgF_d t htI).deriv, ← hgF'0]
            exact hgF'_mono ⟨le_rfl, zero_le_one⟩ htI htI.1)
      have hge := hgF_mono ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
      rw [hgF0] at hge
      simpa [gF] using hge

/-- Soundness of Rule 3 wrapper (`checkLeafConeCS`) on an interior 4D box `b ⊂ (0, 1)⁴`. -/
theorem checkLeafConeCS_sound {ctx : EllCtx} {sp : EllSpec} {signKNeg : Bool}
    (hc : EllCtxValid ctx sp signKNeg)
    {b : Box4Q} {iuml iuph ivml ivph : Nat}
    (hchk : checkLeafConeCS ctx b iuml iuph ivml ivph = true)
    {a b_ h l : ℝ} (hh0 : 0 ≤ h) (hl0 : 0 ≤ l) (hsum : a + b_ ≤ 1)
    (hmem : InBox4Q b (a + h) (a - h) (b_ + l) (b_ - l)) :
    0 ≤ twoPtOp sp.r (ellPhiTilde sp) a b_ h (if signKNeg then -l else l) := by
  unfold checkLeafConeCS at hchk
  cases hbd : (qLt (0, 1) b.uml && qLt b.uph (1, 1) && qLt (0, 1) b.vml && qLt b.vph (1, 1))
  · simp [hbd] at hchk
  · rw [hbd] at hchk; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
    cases h1 : lookupPpf ctx.ppfTbl iuml b.uml with
    | none => simp [h1] at hchk
    | some xLo =>
      cases h2 : lookupPpf ctx.ppfTbl iuph b.uph with
      | none => simp [h1, h2] at hchk
      | some xHi =>
        cases h3 : lookupPpf ctx.ppfTbl ivml b.vml with
        | none => simp [h1, h2, h3] at hchk
        | some yLo =>
          cases h4 : lookupPpf ctx.ppfTbl ivph b.vph with
          | none => simp [h1, h2, h3, h4] at hchk
          | some yHi =>
            simp only [h1, h2, h3, h4] at hchk
            obtain ⟨huml0, huml1, hxLo⟩ := lookupPpf_sound hc.hppf h1
            obtain ⟨huph0, huph1, hxHi⟩ := lookupPpf_sound hc.hppf h2
            obtain ⟨hvml0, hvml1, hyLo⟩ := lookupPpf_sound hc.hppf h3
            obtain ⟨hvph0, hvph1, hyHi⟩ := lookupPpf_sound hc.hppf h4
            obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8⟩ := hmem
            have hap : a + h ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_lt_of_le huml0 (by linarith), lt_of_le_of_lt m2 huph1⟩
            have ham : a - h ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_lt_of_le huml0 m3, lt_of_le_of_lt (by linarith) huph1⟩
            have hbp : b_ + l ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_lt_of_le hvml0 (by linarith), lt_of_le_of_lt m6 hvph1⟩
            have hbm : b_ - l ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_lt_of_le hvml0 m7, lt_of_le_of_lt (by linarith) hvph1⟩
            have hinv_mono : ∀ {u₁ u₂ : ℝ}, 0 < u₁ → u₂ < 1 → u₁ ≤ u₂ → gaussInv u₁ ≤ gaussInv u₂ :=
              fun hu₁ hu₂ hle => strictMonoOn_gaussInv.monotoneOn ⟨hu₁, lt_of_le_of_lt hle hu₂⟩
                ⟨lt_of_lt_of_le hu₁ hle, hu₂⟩ hle
            have hx_lo_le : gaussInv (qToReal b.uml) ≤ gaussInv (a - h) := hinv_mono huml0 ham.2 m3
            have hx_hi_le : gaussInv (a + h) ≤ gaussInv (qToReal b.uph) := hinv_mono hap.1 huph1 m2
            have hx_mid : gaussInv (a - h) ≤ gaussInv (a + h) := hinv_mono ham.1 hap.2 (by linarith)
            have hy_lo_le : gaussInv (qToReal b.vml) ≤ gaussInv (b_ - l) := hinv_mono hvml0 hbm.2 m7
            have hy_hi_le : gaussInv (b_ + l) ≤ gaussInv (qToReal b.vph) := hinv_mono hbp.1 hvph1 m6
            have hy_mid : gaussInv (b_ - l) ≤ gaussInv (b_ + l) := hinv_mono hbm.1 hbp.2 (by linarith)
            have hxBox_lo := Bmem_hull hxLo hxHi ⟨le_trans (min_le_left _ _) hx_lo_le,
              le_trans (le_trans hx_mid hx_hi_le) (le_max_right _ _)⟩
            have hxBox_hi := Bmem_hull hxLo hxHi ⟨le_trans (min_le_left _ _) (le_trans hx_lo_le hx_mid),
              le_trans hx_hi_le (le_max_right _ _)⟩
            have hyBox_lo := Bmem_hull hyLo hyHi ⟨le_trans (min_le_left _ _) hy_lo_le,
              le_trans (le_trans hy_mid hy_hi_le) (le_max_right _ _)⟩
            have hyBox_hi := Bmem_hull hyLo hyHi ⟨le_trans (min_le_left _ _) (le_trans hy_lo_le hy_mid),
              le_trans hy_hi_le (le_max_right _ _)⟩
            set dxB := (B.scalePow2 (B.sub xHi.upperBall xLo.lowerBall) (-1))
            set dyB := (B.scalePow2 (B.sub yHi.upperBall yLo.lowerBall) (-1))
            have hnn_xy : B.nonneg dxB.upperBall = true ∧ B.nonneg dyB.upperBall = true := by
              unfold checkConeCSCore at hchk; dsimp only at hchk
              cases h : (B.nonneg dxB.upperBall && B.nonneg dyB.upperBall)
              · simp [dxB, dyB, h] at hchk
              · exact Bool.and_eq_true_iff.mp h
            have hdx_ok : dxB.ok = true := by
              have h := B.nonneg_ok hnn_xy.1; rwa [B.upperBall_ok] at h
            have hdy_ok : dyB.ok = true := by
              have h := B.nonneg_ok hnn_xy.2; rwa [B.upperBall_ok] at h
            have hxHi_ok : xHi.ok = true := (B.sub_ok (B.scalePow2_ok' hdx_ok)).1
            have hxLo_ok : xLo.ok = true := (B.sub_ok (B.scalePow2_ok' hdx_ok)).2
            have hyHi_ok : yHi.ok = true := (B.sub_ok (B.scalePow2_ok' hdy_ok)).1
            have hyLo_ok : yLo.ok = true := (B.sub_ok (B.scalePow2_ok' hdy_ok)).2
            have hdx_mem : Bmem dxB ((xHi.ubOf - xLo.lbOf) / 2) := by
              have h := Bmem_scalePow2 (Bmem_sub (Bmem_upperBall_ubOf xHi) (Bmem_lowerBall_lbOf xLo)) (-1)
              rwa [show (xHi.ubOf - xLo.lbOf) * (2 : ℝ) ^ (-1 : Int) = (xHi.ubOf - xLo.lbOf) / 2 by
                norm_num; ring] at h
            have hdy_mem : Bmem dyB ((yHi.ubOf - yLo.lbOf) / 2) := by
              have h := Bmem_scalePow2 (Bmem_sub (Bmem_upperBall_ubOf yHi) (Bmem_lowerBall_lbOf yLo)) (-1)
              rwa [show (yHi.ubOf - yLo.lbOf) * (2 : ℝ) ^ (-1 : Int) = (yHi.ubOf - yLo.lbOf) / 2 by
                norm_num; ring] at h
            have hdx_ub : (gaussInv (a + h) - gaussInv (a - h)) / 2 ≤ dxB.ubOf := by
              have h1 := le_ubOf_of_Bmem hdx_mem hdx_ok
              have h2 := le_ubOf_of_Bmem hxHi hxHi_ok
              have h3 := lbOf_le_of_Bmem hxLo hxLo_ok
              linarith
            have hdy_ub : (gaussInv (b_ + l) - gaussInv (b_ - l)) / 2 ≤ dyB.ubOf := by
              have h1 := le_ubOf_of_Bmem hdy_mem hdy_ok
              have h2 := le_ubOf_of_Bmem hyHi hyHi_ok
              have h3 := lbOf_le_of_Bmem hyLo hyLo_ok
              linarith
            exact checkConeCSCore_sound hc (Bmem_upperBall_ubOf dxB) (Bmem_upperBall_ubOf dyB) hchk
              hh0 hl0 hsum hap ham hbp hbm hxBox_lo hxBox_hi hyBox_lo hyBox_hi
              (fun _ hx => hx) (fun _ hy => hy) hdx_ub hdy_ub

end YuQ9.Ell
