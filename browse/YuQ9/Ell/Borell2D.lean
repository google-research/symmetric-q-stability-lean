/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/
import YuQ9.Ell.Borell2DHeat

/-!
# `YuQ9.Ell.Borell2D`: Lemma 6.3 — Sheppard–Borell 2D Sufficiency

Proves **Lemma 6.3 (`sheppard_borell_two_point`)** of `refs/yu_q9_end_to_end_proof.tex`:
for every `r ∈ (0, 1)` and every `γ ∈ [sin(π r / 2), 1)`, the 2D Gaussian noise stability
`Λ_{-γ}^{Gauss}(a, b) = gaussLambda (-γ) a b` satisfies `TwoPointValid r (gaussLambda (-γ))`, i.e.,
`((1 + r) / 4) * (Λ_{-γ}(a + h, b + k) + Λ_{-γ}(a - h, b - k)) + ((1 - r) / 4) * (Λ_{-γ}(a + h, b - k) + Λ_{-γ}(a - h, b + k)) ≥ Λ_{-γ}(a, b)`
for all `a, b, h, k ∈ ℝ` with `a ± h, b ± k ∈ [0, 1]`.

Proof architecture (Ornstein–Uhlenbeck semigroup interpolation + Sheppard's formula):
1. `hasDerivAt_gaussLambda_neg_comp`: 2D chain rule for `t ↦ Λ_{-γ}(u t, v t)` on `(0, 1)²`.
2. `borell_J_deriv_nonneg`: for `s ∈ (0, 1)`, the OU interpolation functional
   `J(s) = ∫_{ℝ²} Λ_{-γ}(u(s, x), v(s, y)) φ₂(x, y; γ)` is differentiable with
   `J'(s) = (1 / s) ∫_{ℝ²} γ φ₂(Φ⁻¹ u, Φ⁻¹ v; -γ) (u_x/φ(Φ⁻¹ u) + v_y/φ(Φ⁻¹ v))² φ₂(x, y; γ) ≥ 0`.
3. `borell_sheppard_interior`: monotonicity `J(0) ≤ lim_{s → 1⁻} J(s)` gives the 4-corner
   inequality at the exact Sheppard threshold `r' = (2 / π) arcsin γ` for interior corners `(0, 1)⁴`.
4. `twoPointValid_gaussLambda_sheppard`, `sheppard_borell_two_point`, `sheppard_borell_ineq`:
   continuity extends `(0, 1)⁴` to `[0, 1]⁴`, and supermodularity transfers `r' ≥ r` down to `r`.
-/

namespace YuQ9.Ell

open Set Filter MeasureTheory
open scoped Topology

/-! ## 1. 2D Chain Rule for `Λ_{-γ}` and Nonnegativity of `J'(s)` -/

/-- 2D chain rule for `τ ↦ gaussLambda (-γ) (u τ) (v τ)` whenever `u, v` take values in `(0, 1)`
and are differentiable at `t`. -/
private lemma hasDerivAt_gaussLambda_neg_comp {γ : ℝ} (hγ : |γ| < 1) {u v : ℝ → ℝ} {t u' v' : ℝ}
    (hu_mem : ∀ τ, u τ ∈ Ioo (0 : ℝ) 1) (hv_mem : ∀ τ, v τ ∈ Ioo (0 : ℝ) 1)
    (hdu : HasDerivAt u u' t) (hdv : HasDerivAt v v' t) :
    HasDerivAt (fun τ => gaussLambda (-γ) (u τ) (v τ))
      (lamNegA γ (u t) (v t) * u' + lamNegB γ (u t) (v t) * v') t := by
  have hdb := (hasDerivAt_gaussLambda_neg_b hγ (hu_mem t).1 (hu_mem t).2 (hv_mem t).1 (hv_mem t).2).comp t hdv
  rw [hasDerivAt_iff_tendsto_slope]
  have hslope_b := hasDerivAt_iff_tendsto_slope.mp hdb
  have hslope_a : Tendsto (slope (fun τ => gaussLambda (-γ) (u τ) (v τ) - gaussLambda (-γ) (u t) (v τ)) t)
      (𝓝[≠] t) (𝓝 (lamNegA γ (u t) (v t) * u')) := by
    have hcont_lA := Metric.continuousAt_iff.mp
      (continuousAt_lamNegA γ (hu_mem t).1 (hu_mem t).2 (hv_mem t).1 (hv_mem t).2)
    have hslope_u := hasDerivAt_iff_tendsto_slope.mp hdu
    rw [Metric.tendsto_nhds]
    intro η hη
    set A0 := lamNegA γ (u t) (v t)
    set ε1 : ℝ := η / (2 * (|u'| + 1))
    have hε1 : 0 < ε1 := by dsimp [ε1]; positivity
    obtain ⟨δ1, hδ1, hA_close⟩ := hcont_lA ε1 hε1
    have h1 : ∀ᶠ τ in 𝓝[≠] t, dist (u τ) (u t) < δ1 :=
      (hdu.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) (Metric.ball_mem_nhds _ hδ1)
    have h2 : ∀ᶠ τ in 𝓝[≠] t, dist (v τ) (v t) < δ1 :=
      (hdv.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) (Metric.ball_mem_nhds _ hδ1)
    have h3 : ∀ᶠ τ in 𝓝[≠] t, dist (slope u t τ) u' < min 1 (η / (2 * (|A0| + 1))) :=
      hslope_u (Metric.ball_mem_nhds _ (lt_min one_pos (by positivity)))
    filter_upwards [h1, h2, h3, self_mem_nhdsWithin] with τ hτ1 hτ2 hτ3 _
    have hmvt : ∃ ξ : ℝ, dist ξ (u t) < δ1 ∧
        gaussLambda (-γ) (u τ) (v τ) - gaussLambda (-γ) (u t) (v τ) = lamNegA γ ξ (v τ) * (u τ - u t) := by
      rcases lt_trichotomy (u t) (u τ) with hlt | heq | hgt
      · have hd : ∀ z ∈ Icc (u t) (u τ), HasDerivAt (fun w => gaussLambda (-γ) w (v τ)) (lamNegA γ z (v τ)) z :=
          fun z hz => hasDerivAt_gaussLambda_neg_a γ (lt_of_lt_of_le (hu_mem t).1 hz.1)
            (lt_of_le_of_lt hz.2 (hu_mem τ).2) (hv_mem τ).1 (hv_mem τ).2
        obtain ⟨ξ, hξ, hmv⟩ := exists_hasDerivAt_eq_slope (fun w => gaussLambda (-γ) w (v τ))
          (fun z => lamNegA γ z (v τ)) hlt
          (fun z hz => (hd z hz).continuousAt.continuousWithinAt)
          (fun z hz => hd z ⟨hz.1.le, hz.2.le⟩)
        refine ⟨ξ, ?_, ?_⟩
        · rw [Real.dist_eq] at hτ1 ⊢
          rw [abs_of_pos (by linarith [hξ.1])]
          rw [abs_of_pos (by linarith)] at hτ1
          linarith [hξ.2]
        · rw [eq_div_iff (sub_ne_zero.mpr hlt.ne')] at hmv; linarith
      · exact ⟨u t, by simpa using hδ1, by rw [heq]; ring⟩
      · have hd : ∀ z ∈ Icc (u τ) (u t), HasDerivAt (fun w => gaussLambda (-γ) w (v τ)) (lamNegA γ z (v τ)) z :=
          fun z hz => hasDerivAt_gaussLambda_neg_a γ (lt_of_lt_of_le (hu_mem τ).1 hz.1)
            (lt_of_le_of_lt hz.2 (hu_mem t).2) (hv_mem τ).1 (hv_mem τ).2
        obtain ⟨ξ, hξ, hmv⟩ := exists_hasDerivAt_eq_slope (fun w => gaussLambda (-γ) w (v τ))
          (fun z => lamNegA γ z (v τ)) hgt
          (fun z hz => (hd z hz).continuousAt.continuousWithinAt)
          (fun z hz => hd z ⟨hz.1.le, hz.2.le⟩)
        refine ⟨ξ, ?_, ?_⟩
        · rw [Real.dist_eq] at hτ1 ⊢
          rw [abs_of_neg (by linarith [hξ.2])]
          rw [abs_of_neg (by linarith)] at hτ1
          linarith [hξ.1]
        · rw [eq_div_iff (sub_ne_zero.mpr hgt.ne')] at hmv; linarith
    obtain ⟨ξ, hξd, hξeq⟩ := hmvt
    have hξA : dist (lamNegA γ ξ (v τ)) A0 < ε1 :=
      hA_close (x := (ξ, v τ)) (by rw [Prod.dist_eq]; exact max_lt hξd hτ2)
    have hslope_eq : slope (fun τ => gaussLambda (-γ) (u τ) (v τ) - gaussLambda (-γ) (u t) (v τ)) t τ =
        lamNegA γ ξ (v τ) * slope u t τ := by
      simp only [slope_def_field, sub_self, sub_zero, hξeq]; ring
    rw [hslope_eq, Real.dist_eq]
    set su := slope u t τ
    rw [Real.dist_eq] at hξA hτ3
    have hsu_bd : |su| ≤ |u'| + 1 := by
      linarith [abs_sub_abs_le_abs_sub su u', lt_of_lt_of_le hτ3 (min_le_left _ _)]
    have hsu_close : |su - u'| < η / (2 * (|A0| + 1)) := lt_of_lt_of_le hτ3 (min_le_right _ _)
    have htri := abs_add_le ((lamNegA γ ξ (v τ) - A0) * su) (A0 * (su - u'))
    rw [show lamNegA γ ξ (v τ) * su - A0 * u' = (lamNegA γ ξ (v τ) - A0) * su + A0 * (su - u') by ring]
    rw [abs_mul, abs_mul] at htri
    have ht1 : |lamNegA γ ξ (v τ) - A0| * |su| < η / 2 := by
      have hlt1 := mul_le_mul_of_nonneg_left hsu_bd (abs_nonneg (lamNegA γ ξ (v τ) - A0))
      have hlt2 := mul_lt_mul_of_pos_right hξA (by positivity : 0 < |u'| + 1)
      have heq1 : ε1 * (|u'| + 1) = η / 2 := by
        dsimp [ε1]
        have hne' : |u'| + 1 ≠ 0 := by positivity
        field_simp [hne']
      linarith
    have ht2 : |A0| * |su - u'| < η / 2 := by
      have hlt1 : |A0| * |su - u'| ≤ (|A0| + 1) * |su - u'| := by nlinarith [abs_nonneg (su - u')]
      have hlt2 := mul_lt_mul_of_pos_left hsu_close (by positivity : 0 < |A0| + 1)
      have heq2 : (|A0| + 1) * (η / (2 * (|A0| + 1))) = η / 2 := by
        have hne' : |A0| + 1 ≠ 0 := by positivity
        field_simp [hne']
      linarith
    linarith
  refine (hslope_a.add hslope_b).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with τ _
  simp only [slope_def_field, sub_self, sub_zero, Function.comp_apply]; ring

/-- Helper: `F s p = Λ_{-γ}(u(s, x), v(s, y)) * φ₂(x, y; γ)` is measurable and bounded by `φ₂`. -/
private lemma ou_integrand_meas_and_bd {γ a_m a_p b_m b_p : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (ham0 : 0 < a_m) (ham1 : a_m < 1) (hap0 : 0 < a_p) (hap1 : a_p < 1)
    (hbm0 : 0 < b_m) (hbm1 : b_m < 1) (hbp0 : 0 < b_p) (hbp1 : b_p < 1) (s : ℝ) :
    AEStronglyMeasurable
      (fun p : ℝ × ℝ => gaussLambda (-γ) (ouStep a_m a_p s p.1) (ouStep b_m b_p s p.2) * gaussPdf2 γ p.1 p.2)
      (volume.prod volume) ∧
    ∀ p : ℝ × ℝ, ‖gaussLambda (-γ) (ouStep a_m a_p s p.1) (ouStep b_m b_p s p.2) * gaussPdf2 γ p.1 p.2‖ ≤
      gaussPdf2 γ p.1 p.2 := by
  have hγ : |γ| < 1 := by rw [abs_of_pos hγ0]; exact hγ1
  have hγ_neg : |-γ| < 1 := by rwa [abs_neg]
  constructor
  · have hc1 : Continuous (fun p : ℝ × ℝ => (ouStep a_m a_p s p.1, ouStep b_m b_p s p.2)) :=
      ((continuous_ouStep a_m a_p s).comp continuous_fst).prodMk
        ((continuous_ouStep b_m b_p s).comp continuous_snd)
    have hcomp : Continuous (fun p : ℝ × ℝ => gaussLambda (-γ) (ouStep a_m a_p s p.1) (ouStep b_m b_p s p.2)) :=
      (continuousOn_gaussLambda hγ_neg).comp_continuous hc1 fun p =>
        ⟨⟨(ouStep_mem_Ioo ham0 ham1 hap0 hap1 s p.1).1.le, (ouStep_mem_Ioo ham0 ham1 hap0 hap1 s p.1).2.le⟩,
         ⟨(ouStep_mem_Ioo hbm0 hbm1 hbp0 hbp1 s p.2).1.le, (ouStep_mem_Ioo hbm0 hbm1 hbp0 hbp1 s p.2).2.le⟩⟩
    exact (hcomp.mul (continuous_gaussPdf2_prod γ)).aestronglyMeasurable
  · intro p
    have hu := ouStep_mem_Ioo ham0 ham1 hap0 hap1 s p.1
    have hv := ouStep_mem_Ioo hbm0 hbm1 hbp0 hbp1 s p.2
    have hmem := gaussLambda_mem_Icc hγ_neg ⟨hu.1.le, hu.2.le⟩ ⟨hv.1.le, hv.2.le⟩
    rw [Real.norm_of_nonneg (mul_nonneg hmem.1 (gaussPdf2_pos hγ p.1 p.2).le)]
    exact mul_le_of_le_one_left (gaussPdf2_pos hγ p.1 p.2).le hmem.2

/-- **Key Borell Monotonicity Step**: for `s ∈ (0, 1)`, the OU interpolation functional
`J(s) = ∫_{ℝ²} Λ_{-γ}(u(s, x), v(s, y)) φ₂(x, y; γ)` has a nonnegative derivative `J'(s) ≥ 0`. -/
private lemma borell_J_deriv_nonneg {γ a_m a_p b_m b_p s : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (ham0 : 0 < a_m) (ham1 : a_m < 1) (hap0 : 0 < a_p) (hap1 : a_p < 1)
    (hbm0 : 0 < b_m) (hbm1 : b_m < 1) (hbp0 : 0 < b_p) (hbp1 : b_p < 1)
    (hs : s ∈ Ioo (0 : ℝ) 1) :
    ∃ d : ℝ, HasDerivAt
      (fun t => ∫ p : ℝ × ℝ, gaussLambda (-γ) (ouStep a_m a_p t p.1) (ouStep b_m b_p t p.2) * gaussPdf2 γ p.1 p.2)
      d s ∧ 0 ≤ d := by
  have hγ : |γ| < 1 := by rw [abs_of_pos hγ0]; exact hγ1
  have hγ_neg : |-γ| < 1 := by rwa [abs_neg]
  let F : ℝ → ℝ × ℝ → ℝ := fun t p =>
    gaussLambda (-γ) (ouStep a_m a_p t p.1) (ouStep b_m b_p t p.2) * gaussPdf2 γ p.1 p.2
  let F' : ℝ → ℝ × ℝ → ℝ := fun t p =>
    (lamNegA γ (ouStep a_m a_p t p.1) (ouStep b_m b_p t p.2) * ouStepS a_m a_p t p.1 +
     lamNegB γ (ouStep a_m a_p t p.1) (ouStep b_m b_p t p.2) * ouStepS b_m b_p t p.2) *
      gaussPdf2 γ p.1 p.2
  set ε : ℝ := min s (1 - s) / 2
  have hε : 0 < ε := by dsimp [ε]; have := lt_min hs.1 (sub_pos.mpr hs.2); linarith
  set smax : ℝ := (1 + s) / 2
  have hsmax_lt1 : smax < 1 := by dsimp [smax]; linarith [hs.2]
  have hball_mem : ∀ t ∈ Metric.ball s ε, 0 < t ∧ t ≤ smax := by
    intro t ht
    rw [Metric.mem_ball, Real.dist_eq] at ht
    have hab := abs_lt.mp ht
    dsimp [ε, smax] at hab ⊢
    exact ⟨by linarith [min_le_left s (1 - s)], by linarith [min_le_right s (1 - s)]⟩
  set smin2 : ℝ := 1 - smax ^ 2
  have hsmin2_pos : 0 < smin2 := by dsimp [smin2, smax]; nlinarith [hs.1, hs.2]
  set C_s : ℝ := (|a_p - a_m| + |b_p - b_m|) / (smin2 * Real.sqrt smin2)
  let bnd : ℝ × ℝ → ℝ := fun p => C_s * ((|p.1| + |p.2|) * gaussPdf2 γ p.1 p.2)
  have hbnd_int : Integrable bnd (volume.prod volume) :=
    (((integrable_abs_fst_mul_gaussPdf2 hγ).add (integrable_abs_snd_mul_gaussPdf2 hγ)).const_mul C_s).congr
      (Eventually.of_forall fun p => by dsimp [bnd]; ring)
  have hpt_deriv : ∀ t ∈ Metric.ball s ε, ∀ p : ℝ × ℝ, HasDerivAt (fun τ => F τ p) (F' t p) t := by
    intro t ht p
    have ht_b := hball_mem t ht
    have ht_abs : |t| < 1 := by rw [abs_of_pos ht_b.1]; exact lt_of_le_of_lt ht_b.2 hsmax_lt1
    exact (hasDerivAt_gaussLambda_neg_comp hγ
      (fun τ => ouStep_mem_Ioo ham0 ham1 hap0 hap1 τ p.1)
      (fun τ => ouStep_mem_Ioo hbm0 hbm1 hbp0 hbp1 τ p.2)
      (hasDerivAt_ouStep_s ht_abs a_m a_p p.1)
      (hasDerivAt_ouStep_s ht_abs b_m b_p p.2)).mul_const (gaussPdf2 γ p.1 p.2)
  have hF'_meas : AEStronglyMeasurable (F' s) (volume.prod volume) := by
    dsimp [F']
    have hcA := continuous_lamNegA_ouStep (γ := γ) ham0 ham1 hap0 hap1 hbm0 hbm1 hbp0 hbp1 s
    have hcB := continuous_lamNegB_ouStep (γ := γ) ham0 ham1 hap0 hap1 hbm0 hbm1 hbp0 hbp1 s
    exact (((hcA.mul ((continuous_ouStepS a_m a_p s).comp continuous_fst)).add
      (hcB.mul ((continuous_ouStepS b_m b_p s).comp continuous_snd))).mul
      (continuous_gaussPdf2_prod γ)).aestronglyMeasurable
  have hdom := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.prod volume)
    (Metric.ball_mem_nhds s hε)
    (Eventually.of_forall fun t => (ou_integrand_meas_and_bd hγ0 hγ1 ham0 ham1 hap0 hap1 hbm0 hbm1 hbp0 hbp1 t).1)
    ((integrable_gaussPdf2_prod hγ).mono'
      (ou_integrand_meas_and_bd hγ0 hγ1 ham0 ham1 hap0 hap1 hbm0 hbm1 hbp0 hbp1 s).1
      (Eventually.of_forall (ou_integrand_meas_and_bd hγ0 hγ1 ham0 ham1 hap0 hap1 hbm0 hbm1 hbp0 hbp1 s).2))
    hF'_meas
    (Eventually.of_forall fun p t ht => by
      have ht_b := hball_mem t ht
      have ht1 : 0 < 1 - t ^ 2 := by nlinarith [ht_b.1, ht_b.2, hsmax_lt1]
      have htsge : smin2 ≤ 1 - t ^ 2 := by dsimp [smin2]; nlinarith [ht_b.1, ht_b.2]
      have hden_ge : smin2 * Real.sqrt smin2 ≤ (1 - t ^ 2) * Real.sqrt (1 - t ^ 2) :=
        mul_le_mul htsge (Real.sqrt_le_sqrt htsge) (Real.sqrt_nonneg _) ht1.le
      have hden_pos : 0 < smin2 * Real.sqrt smin2 := mul_pos hsmin2_pos (Real.sqrt_pos.mpr hsmin2_pos)
      have hinv_le : 1 / ((1 - t ^ 2) * Real.sqrt (1 - t ^ 2)) ≤ 1 / (smin2 * Real.sqrt smin2) :=
        one_div_le_one_div_of_le hden_pos hden_ge
      dsimp [F', bnd, C_s]
      rw [abs_mul, abs_of_pos (gaussPdf2_pos hγ p.1 p.2)]
      have hA1 : |lamNegA γ (ouStep a_m a_p t p.1) (ouStep b_m b_p t p.2)| ≤ 1 := by
        unfold lamNegA; rw [abs_of_pos (gaussCdf_pos _)]; exact (gaussCdf_lt_one _).le
      have hB1 : |lamNegB γ (ouStep a_m a_p t p.1) (ouStep b_m b_p t p.2)| ≤ 1 := by
        unfold lamNegB; rw [abs_of_pos (gaussCdf_pos _)]; exact (gaussCdf_lt_one _).le
      have hus : |ouStepS a_m a_p t p.1| ≤ |a_p - a_m| / (smin2 * Real.sqrt smin2) * |p.1| := by
        unfold ouStepS
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 1 / ((1 - t ^ 2) * Real.sqrt (1 - t ^ 2))),
          abs_of_pos (gaussPdf_pos _)]
        calc _ ≤ |a_p - a_m| * (1 / (smin2 * Real.sqrt smin2)) * |p.1| * 1 :=
              mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinv_le (abs_nonneg _)) (abs_nonneg _))
                (gaussPdf_le_one _) (gaussPdf_pos _).le (by positivity)
          _ = |a_p - a_m| / (smin2 * Real.sqrt smin2) * |p.1| := by ring
      have hvs : |ouStepS b_m b_p t p.2| ≤ |b_p - b_m| / (smin2 * Real.sqrt smin2) * |p.2| := by
        unfold ouStepS
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 1 / ((1 - t ^ 2) * Real.sqrt (1 - t ^ 2))),
          abs_of_pos (gaussPdf_pos _)]
        calc _ ≤ |b_p - b_m| * (1 / (smin2 * Real.sqrt smin2)) * |p.2| * 1 :=
              mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinv_le (abs_nonneg _)) (abs_nonneg _))
                (gaussPdf_le_one _) (gaussPdf_pos _).le (by positivity)
          _ = |b_p - b_m| / (smin2 * Real.sqrt smin2) * |p.2| := by ring
      have hbr : |lamNegA γ (ouStep a_m a_p t p.1) (ouStep b_m b_p t p.2) * ouStepS a_m a_p t p.1 +
            lamNegB γ (ouStep a_m a_p t p.1) (ouStep b_m b_p t p.2) * ouStepS b_m b_p t p.2| ≤
          (|a_p - a_m| + |b_p - b_m|) / (smin2 * Real.sqrt smin2) * (|p.1| + |p.2|) := by
        have ht1' := abs_add_le
          (lamNegA γ (ouStep a_m a_p t p.1) (ouStep b_m b_p t p.2) * ouStepS a_m a_p t p.1)
          (lamNegB γ (ouStep a_m a_p t p.1) (ouStep b_m b_p t p.2) * ouStepS b_m b_p t p.2)
        rw [abs_mul, abs_mul] at ht1'
        have ha := le_trans (mul_le_of_le_one_left (abs_nonneg _) hA1) hus
        have hb := le_trans (mul_le_of_le_one_left (abs_nonneg _) hB1) hvs
        have hnn1 : 0 ≤ |a_p - a_m| / (smin2 * Real.sqrt smin2) := by positivity
        have hnn2 : 0 ≤ |b_p - b_m| / (smin2 * Real.sqrt smin2) := by positivity
        have hrew : (|a_p - a_m| + |b_p - b_m|) / (smin2 * Real.sqrt smin2) * (|p.1| + |p.2|) =
            |a_p - a_m| / (smin2 * Real.sqrt smin2) * |p.1| + |b_p - b_m| / (smin2 * Real.sqrt smin2) * |p.2| +
            |a_p - a_m| / (smin2 * Real.sqrt smin2) * |p.2| + |b_p - b_m| / (smin2 * Real.sqrt smin2) * |p.1| := by ring
        rw [hrew]; nlinarith [abs_nonneg p.1, abs_nonneg p.2]
      calc _ ≤ (|a_p - a_m| + |b_p - b_m|) / (smin2 * Real.sqrt smin2) * (|p.1| + |p.2|) *
            gaussPdf2 γ p.1 p.2 := mul_le_mul_of_nonneg_right hbr (gaussPdf2_pos hγ p.1 p.2).le
        _ = (|a_p - a_m| + |b_p - b_m|) / (smin2 * Real.sqrt smin2) *
            ((|p.1| + |p.2|) * gaussPdf2 γ p.1 p.2) := by ring)
    hbnd_int
    (Eventually.of_forall fun p t ht => hpt_deriv t ht p)
  refine ⟨∫ p : ℝ × ℝ, F' s p, hdom.2, ?_⟩
  have hpde_eq : ∀ p : ℝ × ℝ, F' s p =
      -(1 / s) * ((ouStepXX a_m a_p s p.1 - p.1 * ouStepX a_m a_p s p.1) *
          lamNegA γ (ouStep a_m a_p s p.1) (ouStep b_m b_p s p.2) * gaussPdf2 γ p.1 p.2) +
      -(1 / s) * ((ouStepXX b_m b_p s p.2 - p.2 * ouStepX b_m b_p s p.2) *
          lamNegB γ (ouStep a_m a_p s p.1) (ouStep b_m b_p s p.2) * gaussPdf2 γ p.1 p.2) := fun p => by
    dsimp [F']; rw [ouStep_pde hs.1 hs.2 a_m a_p p.1, ouStep_pde hs.1 hs.2 b_m b_p p.2]; ring
  have hint1 : Integrable (fun p : ℝ × ℝ =>
      (ouStepXX a_m a_p s p.1 - p.1 * ouStepX a_m a_p s p.1) *
        lamNegA γ (ouStep a_m a_p s p.1) (ouStep b_m b_p s p.2) * gaussPdf2 γ p.1 p.2)
      (volume.prod volume) := by
    have heq : (fun p : ℝ × ℝ =>
        (ouStepXX a_m a_p s p.1 - p.1 * ouStepX a_m a_p s p.1) *
          lamNegA γ (ouStep a_m a_p s p.1) (ouStep b_m b_p s p.2) * gaussPdf2 γ p.1 p.2) =
        fun p => (-s) * (lamNegA γ (ouStep a_m a_p s p.1) (ouStep b_m b_p s p.2) *
          ouStepS a_m a_p s p.1 * gaussPdf2 γ p.1 p.2) := by
      ext p; rw [ouStep_pde hs.1 hs.2 a_m a_p p.1]; field_simp [hs.1.ne']
    rw [heq]
    refine ((integrable_abs_fst_mul_gaussPdf2 hγ).const_mul
      (|-s| * (|a_p - a_m| / ((1 - s ^ 2) * Real.sqrt (1 - s ^ 2))))).mono'
      (continuous_const.mul
        (((continuous_lamNegA_ouStep ham0 ham1 hap0 hap1 hbm0 hbm1 hbp0 hbp1 s).mul
          ((continuous_ouStepS a_m a_p s).comp continuous_fst)).mul
          (continuous_gaussPdf2_prod γ))).aestronglyMeasurable
      (Eventually.of_forall fun p => ?_)
    have h1s : 0 < 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos (gaussPdf2_pos hγ p.1 p.2)]
    have hA1 : |lamNegA γ (ouStep a_m a_p s p.1) (ouStep b_m b_p s p.2)| ≤ 1 := by
      unfold lamNegA; rw [abs_of_pos (gaussCdf_pos _)]; exact (gaussCdf_lt_one _).le
    have hus : |ouStepS a_m a_p s p.1| ≤ |a_p - a_m| / ((1 - s ^ 2) * Real.sqrt (1 - s ^ 2)) * |p.1| := by
      unfold ouStepS
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 1 / ((1 - s ^ 2) * Real.sqrt (1 - s ^ 2))),
        abs_of_pos (gaussPdf_pos _)]
      calc _ ≤ |a_p - a_m| * (1 / ((1 - s ^ 2) * Real.sqrt (1 - s ^ 2))) * |p.1| * 1 :=
            mul_le_mul_of_nonneg_left (gaussPdf_le_one _) (by positivity)
        _ = |a_p - a_m| / ((1 - s ^ 2) * Real.sqrt (1 - s ^ 2)) * |p.1| := by ring
    have h2 := le_trans (mul_le_of_le_one_left (abs_nonneg _) hA1) hus
    linarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 (gaussPdf2_pos hγ p.1 p.2).le)
      (abs_nonneg (-s))]
  have hint2 : Integrable (fun p : ℝ × ℝ =>
      (ouStepXX b_m b_p s p.2 - p.2 * ouStepX b_m b_p s p.2) *
        lamNegB γ (ouStep a_m a_p s p.1) (ouStep b_m b_p s p.2) * gaussPdf2 γ p.1 p.2)
      (volume.prod volume) := by
    have heq : (fun p : ℝ × ℝ =>
        (ouStepXX b_m b_p s p.2 - p.2 * ouStepX b_m b_p s p.2) *
          lamNegB γ (ouStep a_m a_p s p.1) (ouStep b_m b_p s p.2) * gaussPdf2 γ p.1 p.2) =
        fun p => (-s) * (lamNegB γ (ouStep a_m a_p s p.1) (ouStep b_m b_p s p.2) *
          ouStepS b_m b_p s p.2 * gaussPdf2 γ p.1 p.2) := by
      ext p; rw [ouStep_pde hs.1 hs.2 b_m b_p p.2]; field_simp [hs.1.ne']
    rw [heq]
    refine ((integrable_abs_snd_mul_gaussPdf2 hγ).const_mul
      (|-s| * (|b_p - b_m| / ((1 - s ^ 2) * Real.sqrt (1 - s ^ 2))))).mono'
      (continuous_const.mul
        (((continuous_lamNegB_ouStep ham0 ham1 hap0 hap1 hbm0 hbm1 hbp0 hbp1 s).mul
          ((continuous_ouStepS b_m b_p s).comp continuous_snd)).mul
          (continuous_gaussPdf2_prod γ))).aestronglyMeasurable
      (Eventually.of_forall fun p => ?_)
    have h1s : 0 < 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos (gaussPdf2_pos hγ p.1 p.2)]
    have hB1 : |lamNegB γ (ouStep a_m a_p s p.1) (ouStep b_m b_p s p.2)| ≤ 1 := by
      unfold lamNegB; rw [abs_of_pos (gaussCdf_pos _)]; exact (gaussCdf_lt_one _).le
    have hvs : |ouStepS b_m b_p s p.2| ≤ |b_p - b_m| / ((1 - s ^ 2) * Real.sqrt (1 - s ^ 2)) * |p.2| := by
      unfold ouStepS
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 1 / ((1 - s ^ 2) * Real.sqrt (1 - s ^ 2))),
        abs_of_pos (gaussPdf_pos _)]
      calc _ ≤ |b_p - b_m| * (1 / ((1 - s ^ 2) * Real.sqrt (1 - s ^ 2))) * |p.2| * 1 :=
            mul_le_mul_of_nonneg_left (gaussPdf_le_one _) (by positivity)
        _ = |b_p - b_m| / ((1 - s ^ 2) * Real.sqrt (1 - s ^ 2)) * |p.2| := by ring
    have h2 := le_trans (mul_le_of_le_one_left (abs_nonneg _) hB1) hvs
    linarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 (gaussPdf2_pos hγ p.1 p.2).le)
      (abs_nonneg (-s))]
  have hibp1 := ibp_2d_first (γ := γ) (a_m := a_m) (a_p := a_p) (b_m := b_m) (b_p := b_p) (s := s)
    hγ ham0 ham1 hap0 hap1 hbm0 hbm1 hbp0 hbp1
  have hibp2 := ibp_2d_second (γ := γ) (a_m := a_m) (a_p := a_p) (b_m := b_m) (b_p := b_p) (s := s)
    hγ ham0 ham1 hap0 hap1 hbm0 hbm1 hbp0 hbp1
  simp_rw [hpde_eq]
  rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
    integral_add (hint1.const_mul _) (hint2.const_mul _),
    integral_const_mul, integral_const_mul,
    show (volume.prod volume : Measure (ℝ × ℝ)) = volume from rfl, hibp1, hibp2]
  have hsimp : ∀ I1 I2 : ℝ, -(1 / s) * (-I1) + -(1 / s) * (-I2) = (1 / s) * (I1 + I2) := fun I1 I2 => by ring
  rw [hsimp]
  set δ : ℝ := min (min (min a_m a_p) (min b_m b_p)) (min (min (1 - a_m) (1 - a_p)) (min (1 - b_m) (1 - b_p)))
  have hδ0 : 0 < δ := by dsimp [δ]; positivity
  have hδ1 : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (lt_of_le_of_lt (min_le_left _ _) (lt_of_le_of_lt (min_le_left _ _) ham1))
  set M_H : ℝ := 1 / (2 * Real.pi * Real.sqrt (1 - γ ^ 2) * gaussPdf (gaussInv δ) ^ 2)
  set M_ux : ℝ := |a_p - a_m| * |ouKappa s|
  set M_vy : ℝ := |b_p - b_m| * |ouKappa s|
  have hMH_nn : 0 ≤ M_H := by dsimp [M_H]; positivity
  have hu_mem : ∀ x, ouStep a_m a_p s x ∈ Icc δ (1 - δ) := fun x => by
    have h := ouStep_mem_Icc (a_m := a_m) (a_p := a_p) s x
    have h1 : δ ≤ min a_m a_p := (min_le_left _ _).trans (min_le_left _ _)
    have h3 : δ ≤ min (1 - a_m) (1 - a_p) := (min_le_right _ _).trans (min_le_left _ _)
    exact ⟨h1.trans h.1, h.2.trans (max_le (by linarith [min_le_left (1 - a_m) (1 - a_p)])
      (by linarith [min_le_right (1 - a_m) (1 - a_p)]))⟩
  have hv_mem : ∀ y, ouStep b_m b_p s y ∈ Icc δ (1 - δ) := fun y => by
    have h := ouStep_mem_Icc (a_m := b_m) (a_p := b_p) s y
    have h1 : δ ≤ min b_m b_p := (min_le_left _ _).trans (min_le_right _ _)
    have h3 : δ ≤ min (1 - b_m) (1 - b_p) := (min_le_right _ _).trans (min_le_right _ _)
    exact ⟨h1.trans h.1, h.2.trans (max_le (by linarith [min_le_left (1 - b_m) (1 - b_p)])
      (by linarith [min_le_right (1 - b_m) (1 - b_p)]))⟩
  have hux_bd : ∀ x, |ouStepX a_m a_p s x| ≤ M_ux := fun x => by
    unfold ouStepX; rw [abs_mul, abs_mul, abs_of_pos (gaussPdf_pos _)]
    exact mul_le_of_le_one_right (by positivity) (gaussPdf_le_one _)
  have hvy_bd : ∀ y, |ouStepX b_m b_p s y| ≤ M_vy := fun y => by
    unfold ouStepX; rw [abs_mul, abs_mul, abs_of_pos (gaussPdf_pos _)]
    exact mul_le_of_le_one_right (by positivity) (gaussPdf_le_one _)
  have hi_term1 : Integrable (fun p : ℝ × ℝ =>
      (lamNegAA γ (ouStep a_m a_p s p.1) (ouStep b_m b_p s p.2) * ouStepX a_m a_p s p.1 ^ 2 +
       γ * lamNegAB γ (ouStep a_m a_p s p.1) (ouStep b_m b_p s p.2) *
         ouStepX a_m a_p s p.1 * ouStepX b_m b_p s p.2) * gaussPdf2 γ p.1 p.2)
      (volume.prod volume) := by
    refine ((integrable_gaussPdf2_prod hγ).const_mul (γ * M_H * M_ux ^ 2 + γ * M_H * M_ux * M_vy)).mono'
      ((((continuous_lamNegAA_ouStep ham0 ham1 hap0 hap1 hbm0 hbm1 hbp0 hbp1 s).mul
          (((continuous_ouStepX a_m a_p s).comp continuous_fst).pow 2)).add
        (((continuous_const.mul (continuous_lamNegAB_ouStep ham0 ham1 hap0 hap1 hbm0 hbm1 hbp0 hbp1 s)).mul
          ((continuous_ouStepX a_m a_p s).comp continuous_fst)).mul
          ((continuous_ouStepX b_m b_p s).comp continuous_snd))).mul
        (continuous_gaussPdf2_prod γ)).aestronglyMeasurable
      (Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gaussPdf2_pos hγ p.1 p.2)]
    have hb := hess_bound_on_compact hγ hδ0 hδ1 (hu_mem p.1) (hv_mem p.2)
    have hAA : |lamNegAA γ (ouStep a_m a_p s p.1) (ouStep b_m b_p s p.2)| ≤ γ * M_H := by
      unfold lamNegAA
      rw [mul_div_assoc, abs_mul, abs_of_pos hγ0,
        abs_of_nonneg (div_nonneg (gaussPdf2_pos hγ_neg _ _).le (sq_nonneg _))]
      exact mul_le_mul_of_nonneg_left hb.2 hγ0.le
    have hAB : |lamNegAB γ (ouStep a_m a_p s p.1) (ouStep b_m b_p s p.2)| ≤ M_H := by
      unfold lamNegAB
      rw [abs_of_nonneg (div_nonneg (gaussPdf2_pos hγ_neg _ _).le
        (mul_nonneg (gaussPdf_pos _).le (gaussPdf_pos _).le))]
      exact hb.1
    have hux2 : ouStepX a_m a_p s p.1 ^ 2 ≤ M_ux ^ 2 := by
      have := hux_bd p.1; nlinarith [sq_abs (ouStepX a_m a_p s p.1), abs_nonneg (ouStepX a_m a_p s p.1)]
    have ht := abs_add_le
      (lamNegAA γ (ouStep a_m a_p s p.1) (ouStep b_m b_p s p.2) * ouStepX a_m a_p s p.1 ^ 2)
      (γ * lamNegAB γ (ouStep a_m a_p s p.1) (ouStep b_m b_p s p.2) *
        ouStepX a_m a_p s p.1 * ouStepX b_m b_p s p.2)
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (ouStepX a_m a_p s p.1)),
      abs_of_pos hγ0] at ht
    have h1 := mul_le_mul hAA hux2 (sq_nonneg _) (by positivity)
    have h2 := mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hAB hγ0.le) (hux_bd p.1)
      (abs_nonneg _) (by positivity)) (hvy_bd p.2) (abs_nonneg _) (by dsimp [M_ux]; positivity)
    exact mul_le_mul_of_nonneg_right (by linarith) (gaussPdf2_pos hγ p.1 p.2).le
  have hi_term2 : Integrable (fun p : ℝ × ℝ =>
      (lamNegBB γ (ouStep a_m a_p s p.1) (ouStep b_m b_p s p.2) * ouStepX b_m b_p s p.2 ^ 2 +
       γ * lamNegAB γ (ouStep a_m a_p s p.1) (ouStep b_m b_p s p.2) *
         ouStepX a_m a_p s p.1 * ouStepX b_m b_p s p.2) * gaussPdf2 γ p.1 p.2)
      (volume.prod volume) := by
    refine ((integrable_gaussPdf2_prod hγ).const_mul (γ * M_H * M_vy ^ 2 + γ * M_H * M_ux * M_vy)).mono'
      ((((continuous_lamNegBB_ouStep ham0 ham1 hap0 hap1 hbm0 hbm1 hbp0 hbp1 s).mul
          (((continuous_ouStepX b_m b_p s).comp continuous_snd).pow 2)).add
        (((continuous_const.mul (continuous_lamNegAB_ouStep ham0 ham1 hap0 hap1 hbm0 hbm1 hbp0 hbp1 s)).mul
          ((continuous_ouStepX a_m a_p s).comp continuous_fst)).mul
          ((continuous_ouStepX b_m b_p s).comp continuous_snd))).mul
        (continuous_gaussPdf2_prod γ)).aestronglyMeasurable
      (Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gaussPdf2_pos hγ p.1 p.2)]
    have hb := hess_bound_on_compact hγ hδ0 hδ1 (hv_mem p.2) (hu_mem p.1)
    have hBB : |lamNegBB γ (ouStep a_m a_p s p.1) (ouStep b_m b_p s p.2)| ≤ γ * M_H := by
      unfold lamNegBB
      rw [gaussPdf2_symm (-γ), mul_div_assoc, abs_mul, abs_of_pos hγ0,
        abs_of_nonneg (div_nonneg (gaussPdf2_pos hγ_neg _ _).le (sq_nonneg _))]
      exact mul_le_mul_of_nonneg_left hb.2 hγ0.le
    have hAB : |lamNegAB γ (ouStep a_m a_p s p.1) (ouStep b_m b_p s p.2)| ≤ M_H := by
      unfold lamNegAB
      rw [gaussPdf2_symm (-γ), mul_comm (gaussPdf (gaussInv (ouStep a_m a_p s p.1))),
        abs_of_nonneg (div_nonneg (gaussPdf2_pos hγ_neg _ _).le
          (mul_nonneg (gaussPdf_pos _).le (gaussPdf_pos _).le))]
      exact hb.1
    have hvy2 : ouStepX b_m b_p s p.2 ^ 2 ≤ M_vy ^ 2 := by
      have := hvy_bd p.2; nlinarith [sq_abs (ouStepX b_m b_p s p.2), abs_nonneg (ouStepX b_m b_p s p.2)]
    have ht := abs_add_le
      (lamNegBB γ (ouStep a_m a_p s p.1) (ouStep b_m b_p s p.2) * ouStepX b_m b_p s p.2 ^ 2)
      (γ * lamNegAB γ (ouStep a_m a_p s p.1) (ouStep b_m b_p s p.2) *
        ouStepX a_m a_p s p.1 * ouStepX b_m b_p s p.2)
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (ouStepX b_m b_p s p.2)),
      abs_of_pos hγ0] at ht
    have h1 := mul_le_mul hBB hvy2 (sq_nonneg _) (by positivity)
    have h2 := mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hAB hγ0.le) (hux_bd p.1)
      (abs_nonneg _) (by positivity)) (hvy_bd p.2) (abs_nonneg _) (by dsimp [M_ux]; positivity)
    exact mul_le_mul_of_nonneg_right (by linarith) (gaussPdf2_pos hγ p.1 p.2).le
  rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl, ← integral_add hi_term1 hi_term2]
  refine mul_nonneg (by have := hs.1; positivity) (integral_nonneg fun p => ?_)
  have hsq : (lamNegAA γ (ouStep a_m a_p s p.1) (ouStep b_m b_p s p.2) * ouStepX a_m a_p s p.1 ^ 2 +
        γ * lamNegAB γ (ouStep a_m a_p s p.1) (ouStep b_m b_p s p.2) *
          ouStepX a_m a_p s p.1 * ouStepX b_m b_p s p.2) * gaussPdf2 γ p.1 p.2 +
      (lamNegBB γ (ouStep a_m a_p s p.1) (ouStep b_m b_p s p.2) * ouStepX b_m b_p s p.2 ^ 2 +
        γ * lamNegAB γ (ouStep a_m a_p s p.1) (ouStep b_m b_p s p.2) *
          ouStepX a_m a_p s p.1 * ouStepX b_m b_p s p.2) * gaussPdf2 γ p.1 p.2 =
      γ * gaussPdf2 (-γ) (gaussInv (ouStep a_m a_p s p.1)) (gaussInv (ouStep b_m b_p s p.2)) *
        (ouStepX a_m a_p s p.1 / gaussPdf (gaussInv (ouStep a_m a_p s p.1)) +
         ouStepX b_m b_p s p.2 / gaussPdf (gaussInv (ouStep b_m b_p s p.2))) ^ 2 *
        gaussPdf2 γ p.1 p.2 := by
    unfold lamNegAA lamNegBB lamNegAB
    have hpx : gaussPdf (gaussInv (ouStep a_m a_p s p.1)) ≠ 0 := (gaussPdf_pos _).ne'
    have hpy : gaussPdf (gaussInv (ouStep b_m b_p s p.2)) ≠ 0 := (gaussPdf_pos _).ne'
    field_simp [hpx, hpy]; ring
  rw [hsq]
  have h1 := gaussPdf2_pos hγ_neg (gaussInv (ouStep a_m a_p s p.1)) (gaussInv (ouStep b_m b_p s p.2))
  have h2 := gaussPdf2_pos hγ p.1 p.2
  positivity

/-! ## 2. Core 2D Borell Step Inequality at the Exact Sheppard Threshold `r' = (2 / π) arcsin γ` -/

/-- Exact 2-point inequality at `r' = (2 / π) arcsin γ` for interior corners `a_±, b_± ∈ (0, 1)`,
proved via monotonicity of the OU interpolation functional `J(s)` on `[0, 1)`. -/
theorem borell_sheppard_interior {γ a_m a_p b_m b_p : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (ham0 : 0 < a_m) (ham1 : a_m < 1) (hap0 : 0 < a_p) (hap1 : a_p < 1)
    (hbm0 : 0 < b_m) (hbm1 : b_m < 1) (hbp0 : 0 < b_p) (hbp1 : b_p < 1) :
    let r' := (2 / Real.pi) * Real.arcsin γ
    gaussLambda (-γ) ((a_p + a_m) / 2) ((b_p + b_m) / 2) ≤
      ((1 + r') / 4) * (gaussLambda (-γ) a_p b_p + gaussLambda (-γ) a_m b_m) +
      ((1 - r') / 4) * (gaussLambda (-γ) a_p b_m + gaussLambda (-γ) a_m b_p) := by
  intro r'
  have hγ : |γ| < 1 := by rw [abs_of_pos hγ0]; exact hγ1
  have hγ_neg : |-γ| < 1 := by rwa [abs_neg]
  let F : ℝ → ℝ × ℝ → ℝ := fun s p =>
    gaussLambda (-γ) (ouStep a_m a_p s p.1) (ouStep b_m b_p s p.2) * gaussPdf2 γ p.1 p.2
  let J : ℝ → ℝ := fun s => ∫ p : ℝ × ℝ, F s p
  have hJ0 : J 0 = gaussLambda (-γ) ((a_p + a_m) / 2) ((b_p + b_m) / 2) := by
    dsimp [J, F]; simp_rw [ouStep_zero]
    rw [integral_const_mul, integral_gaussPdf2_prod hγ, mul_one]
  have hF_meas : ∀ s : ℝ, AEStronglyMeasurable (F s) (volume.prod volume) := fun s =>
    (ou_integrand_meas_and_bd hγ0 hγ1 ham0 ham1 hap0 hap1 hbm0 hbm1 hbp0 hbp1 s).1
  have hF_bd : ∀ s : ℝ, ∀ p : ℝ × ℝ, ‖F s p‖ ≤ gaussPdf2 γ p.1 p.2 := fun s =>
    (ou_integrand_meas_and_bd hγ0 hγ1 ham0 ham1 hap0 hap1 hbm0 hbm1 hbp0 hbp1 s).2
  have hJ_cont : ContinuousOn J (Ico (0 : ℝ) 1) := by
    intro s hs
    refine continuousWithinAt_of_dominated (bound := fun p : ℝ × ℝ => gaussPdf2 γ p.1 p.2)
      (Eventually.of_forall hF_meas)
      (Eventually.of_forall fun t => Eventually.of_forall fun p => hF_bd t p)
      (integrable_gaussPdf2_prod hγ)
      (Eventually.of_forall fun p => ?_)
    dsimp [F]
    have hs_abs : |s| < 1 := by rw [abs_of_nonneg hs.1]; exact hs.2
    have hcu := (hasDerivAt_ouStep_s hs_abs a_m a_p p.1).continuousAt
    have hcv := (hasDerivAt_ouStep_s hs_abs b_m b_p p.2).continuousAt
    have hcl : ContinuousWithinAt (fun t => gaussLambda (-γ) (ouStep a_m a_p t p.1) (ouStep b_m b_p t p.2))
        (Ico (0 : ℝ) 1) s :=
      ((continuousOn_gaussLambda hγ_neg) _
        ⟨⟨(ouStep_mem_Ioo ham0 ham1 hap0 hap1 s p.1).1.le, (ouStep_mem_Ioo ham0 ham1 hap0 hap1 s p.1).2.le⟩,
         ⟨(ouStep_mem_Ioo hbm0 hbm1 hbp0 hbp1 s p.2).1.le, (ouStep_mem_Ioo hbm0 hbm1 hbp0 hbp1 s p.2).2.le⟩⟩).comp
        (hcu.prodMk hcv).continuousWithinAt fun t _ =>
          ⟨⟨(ouStep_mem_Ioo ham0 ham1 hap0 hap1 t p.1).1.le, (ouStep_mem_Ioo ham0 ham1 hap0 hap1 t p.1).2.le⟩,
           ⟨(ouStep_mem_Ioo hbm0 hbm1 hbp0 hbp1 t p.2).1.le, (ouStep_mem_Ioo hbm0 hbm1 hbp0 hbp1 t p.2).2.le⟩⟩
    exact hcl.mul continuousWithinAt_const
  have hJ_mono : MonotoneOn J (Ico (0 : ℝ) 1) :=
    monotoneOn_of_deriv_nonneg (convex_Ico 0 1) hJ_cont
      (fun s hs => by
        rw [interior_Ico] at hs
        obtain ⟨_, hd, _⟩ := borell_J_deriv_nonneg hγ0 hγ1 ham0 ham1 hap0 hap1 hbm0 hbm1 hbp0 hbp1 hs
        exact hd.differentiableAt.differentiableWithinAt)
      (fun s hs => by
        rw [interior_Ico] at hs
        obtain ⟨_, hd, hnn⟩ := borell_J_deriv_nonneg hγ0 hγ1 ham0 ham1 hap0 hap1 hbm0 hbm1 hbp0 hbp1 hs
        rwa [hd.deriv])
  let sn : ℕ → ℝ := fun n => 1 - 1 / ((n : ℝ) + 2)
  have hsn_mem : ∀ n, sn n ∈ Ico (0 : ℝ) 1 := fun n => by
    dsimp [sn]
    have hn : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have h1 : 0 < 1 / ((n : ℝ) + 2) := by positivity
    have h2 : 1 / ((n : ℝ) + 2) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    exact ⟨by linarith, by linarith⟩
  have hkappa_top : Tendsto (fun n => ouKappa (sn n)) atTop atTop := by
    have h0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hsn_lim : Tendsto sn atTop (𝓝 1) := by
      simpa [sn] using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
    have hden_lim : Tendsto (fun n => Real.sqrt (1 - sn n ^ 2)) atTop (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Eventually.of_forall fun n => ?_⟩
      · have h1 : Tendsto (fun n => 1 - sn n ^ 2) atTop (𝓝 0) := by
          simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hsn_lim.pow 2)
        have h2 : Tendsto (fun n => Real.sqrt (1 - sn n ^ 2)) atTop (𝓝 (Real.sqrt 0)) :=
          (Real.continuous_sqrt.tendsto 0).comp h1
        simpa [Real.sqrt_zero] using h2
      · have hm := hsn_mem n; exact Real.sqrt_pos.mpr (by nlinarith [hm.1, hm.2])
    simpa [ouKappa, div_eq_mul_inv] using hsn_lim.pos_mul_atTop zero_lt_one (tendsto_inv_nhdsGT_zero.comp hden_lim)
  let G : ℝ × ℝ → ℝ := fun p =>
    (if 0 < p.1 ∧ 0 < p.2 then gaussLambda (-γ) a_p b_p
     else if p.1 < 0 ∧ p.2 < 0 then gaussLambda (-γ) a_m b_m
     else if 0 < p.1 ∧ p.2 < 0 then gaussLambda (-γ) a_p b_m
     else if p.1 < 0 ∧ 0 < p.2 then gaussLambda (-γ) a_m b_p
     else 0) * gaussPdf2 γ p.1 p.2
  have haxes_null : (volume.prod volume) {p : ℝ × ℝ | p.1 = 0 ∨ p.2 = 0} = 0 := by
    have hsub : {p : ℝ × ℝ | p.1 = 0 ∨ p.2 = 0} =
        ({(0 : ℝ)} ×ˢ (univ : Set ℝ)) ∪ ((univ : Set ℝ) ×ˢ {(0 : ℝ)}) := by ext p; simp
    rw [hsub]
    have h1 : (volume.prod volume) ({(0 : ℝ)} ×ˢ (univ : Set ℝ)) = 0 := by
      rw [Measure.prod_prod, Real.volume_singleton, zero_mul]
    have h2 : (volume.prod volume) ((univ : Set ℝ) ×ˢ {(0 : ℝ)}) = 0 := by
      rw [Measure.prod_prod, Real.volume_singleton, mul_zero]
    exact measure_union_null h1 h2
  have hJ_tend : Tendsto (fun n => J (sn n)) atTop (𝓝 (∫ p : ℝ × ℝ, G p)) := by
    refine tendsto_integral_of_dominated_convergence (fun p => gaussPdf2 γ p.1 p.2)
      (fun n => hF_meas (sn n)) (integrable_gaussPdf2_prod hγ)
      (fun n => Eventually.of_forall (hF_bd (sn n))) ?_
    have hae : ∀ᵐ p : ℝ × ℝ ∂(volume.prod volume), p.1 ≠ 0 ∧ p.2 ≠ 0 := by
      rw [ae_iff]
      have hset : {p : ℝ × ℝ | ¬(p.1 ≠ 0 ∧ p.2 ≠ 0)} = {p : ℝ × ℝ | p.1 = 0 ∨ p.2 = 0} := by
        ext p; simp; tauto
      rw [hset]; exact haxes_null
    filter_upwards [hae] with p hp
    have hstep_lim : ∀ (c_m c_p z : ℝ), z ≠ 0 →
        Tendsto (fun n => ouStep c_m c_p (sn n) z) atTop (𝓝 (if 0 < z then c_p else c_m)) := by
      intro c_m c_p z hz
      unfold ouStep
      rcases lt_or_gt_of_ne hz with hneg | hpos
      · rw [if_neg (not_lt.mpr hneg.le)]
        simpa using (tendsto_const_nhds (x := c_m)).add
          ((tendsto_gaussCdf_atBot.comp (hkappa_top.atTop_mul_const_of_neg hneg)).const_mul (c_p - c_m))
      · rw [if_pos hpos]
        simpa [add_sub_cancel] using (tendsto_const_nhds (x := c_m)).add
          ((tendsto_gaussCdf_atTop.comp (hkappa_top.atTop_mul_const hpos)).const_mul (c_p - c_m))
    have hmem_lim : (if 0 < p.1 then a_p else a_m, if 0 < p.2 then b_p else b_m) ∈
        Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
      split_ifs <;> exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    have hpair : Tendsto (fun n => (ouStep a_m a_p (sn n) p.1, ouStep b_m b_p (sn n) p.2)) atTop
        (𝓝[Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1] (if 0 < p.1 then a_p else a_m, if 0 < p.2 then b_p else b_m)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨(hstep_lim a_m a_p p.1 hp.1).prodMk_nhds (hstep_lim b_m b_p p.2 hp.2), Eventually.of_forall fun n => ?_⟩
      exact ⟨⟨(ouStep_mem_Ioo ham0 ham1 hap0 hap1 (sn n) p.1).1.le,
              (ouStep_mem_Ioo ham0 ham1 hap0 hap1 (sn n) p.1).2.le⟩,
             ⟨(ouStep_mem_Ioo hbm0 hbm1 hbp0 hbp1 (sn n) p.2).1.le,
              (ouStep_mem_Ioo hbm0 hbm1 hbp0 hbp1 (sn n) p.2).2.le⟩⟩
    have hlam_lim := ((continuousOn_gaussLambda hγ_neg) _ hmem_lim).tendsto.comp hpair
    have hG_eq : G p = gaussLambda (-γ) (if 0 < p.1 then a_p else a_m) (if 0 < p.2 then b_p else b_m) *
        gaussPdf2 γ p.1 p.2 := by
      dsimp [G]
      rcases lt_or_gt_of_ne hp.1 with hx | hx <;> rcases lt_or_gt_of_ne hp.2 with hy | hy
      · simp [not_lt.mpr hx.le, not_lt.mpr hy.le, hx, hy]
      · simp [not_lt.mpr hx.le, hx, hy, not_lt.mpr hy.le]
      · simp [hx, hy, not_lt.mpr hx.le, not_lt.mpr hy.le]
      · simp [hx, hy]
    rw [hG_eq]; exact hlam_lim.mul_const (gaussPdf2 γ p.1 p.2)
  have hG_int : ∫ p : ℝ × ℝ, G p =
      ((1 + r') / 4) * (gaussLambda (-γ) a_p b_p + gaussLambda (-γ) a_m b_m) +
      ((1 - r') / 4) * (gaussLambda (-γ) a_p b_m + gaussLambda (-γ) a_m b_p) := by
    have hQ := quadrant_integrals_gaussPdf2 hγ
    have hG_sum : ∀ p : ℝ × ℝ, G p =
        (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)).indicator (fun p => gaussLambda (-γ) a_p b_p * gaussPdf2 γ p.1 p.2) p +
        (Iio (0 : ℝ) ×ˢ Iio (0 : ℝ)).indicator (fun p => gaussLambda (-γ) a_m b_m * gaussPdf2 γ p.1 p.2) p +
        (Ioi (0 : ℝ) ×ˢ Iio (0 : ℝ)).indicator (fun p => gaussLambda (-γ) a_p b_m * gaussPdf2 γ p.1 p.2) p +
        (Iio (0 : ℝ) ×ˢ Ioi (0 : ℝ)).indicator (fun p => gaussLambda (-γ) a_m b_p * gaussPdf2 γ p.1 p.2) p := by
      intro p; dsimp [G]
      by_cases h1 : 0 < p.1 <;> by_cases h2 : 0 < p.2 <;> by_cases h3 : p.1 < 0 <;> by_cases h4 : p.2 < 0 <;>
        simp [Set.indicator, h1, h2, h3, h4] <;> linarith
    have hiPP : Integrable ((Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)).indicator
        (fun p : ℝ × ℝ => gaussLambda (-γ) a_p b_p * gaussPdf2 γ p.1 p.2)) (volume.prod volume) :=
      ((integrable_gaussPdf2_prod hγ).const_mul _).indicator (measurableSet_Ioi.prod measurableSet_Ioi)
    have hiMM : Integrable ((Iio (0 : ℝ) ×ˢ Iio (0 : ℝ)).indicator
        (fun p : ℝ × ℝ => gaussLambda (-γ) a_m b_m * gaussPdf2 γ p.1 p.2)) (volume.prod volume) :=
      ((integrable_gaussPdf2_prod hγ).const_mul _).indicator (measurableSet_Iio.prod measurableSet_Iio)
    have hiPM : Integrable ((Ioi (0 : ℝ) ×ˢ Iio (0 : ℝ)).indicator
        (fun p : ℝ × ℝ => gaussLambda (-γ) a_p b_m * gaussPdf2 γ p.1 p.2)) (volume.prod volume) :=
      ((integrable_gaussPdf2_prod hγ).const_mul _).indicator (measurableSet_Ioi.prod measurableSet_Iio)
    have hiMP : Integrable ((Iio (0 : ℝ) ×ˢ Ioi (0 : ℝ)).indicator
        (fun p : ℝ × ℝ => gaussLambda (-γ) a_m b_p * gaussPdf2 γ p.1 p.2)) (volume.prod volume) :=
      ((integrable_gaussPdf2_prod hγ).const_mul _).indicator (measurableSet_Iio.prod measurableSet_Ioi)
    have hi12 : Integrable (fun p : ℝ × ℝ =>
        (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)).indicator (fun p : ℝ × ℝ => gaussLambda (-γ) a_p b_p * gaussPdf2 γ p.1 p.2) p +
        (Iio (0 : ℝ) ×ˢ Iio (0 : ℝ)).indicator (fun p : ℝ × ℝ => gaussLambda (-γ) a_m b_m * gaussPdf2 γ p.1 p.2) p)
        (volume.prod volume) := hiPP.add hiMM
    have hi123 : Integrable (fun p : ℝ × ℝ =>
        ((Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)).indicator (fun p : ℝ × ℝ => gaussLambda (-γ) a_p b_p * gaussPdf2 γ p.1 p.2) p +
         (Iio (0 : ℝ) ×ˢ Iio (0 : ℝ)).indicator (fun p : ℝ × ℝ => gaussLambda (-γ) a_m b_m * gaussPdf2 γ p.1 p.2) p) +
        (Ioi (0 : ℝ) ×ˢ Iio (0 : ℝ)).indicator (fun p : ℝ × ℝ => gaussLambda (-γ) a_p b_m * gaussPdf2 γ p.1 p.2) p)
        (volume.prod volume) := hi12.add hiPM
    simp_rw [hG_sum]
    rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
      integral_add hi123 hiMP, integral_add hi12 hiPM, integral_add hiPP hiMM,
      integral_indicator (measurableSet_Ioi.prod measurableSet_Ioi),
      integral_indicator (measurableSet_Iio.prod measurableSet_Iio),
      integral_indicator (measurableSet_Ioi.prod measurableSet_Iio),
      integral_indicator (measurableSet_Iio.prod measurableSet_Ioi),
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
      show (volume.prod volume : Measure (ℝ × ℝ)) = volume from rfl,
      hQ.1, hQ.2.1, hQ.2.2.1, hQ.2.2.2]
    ring
  rw [← hJ0, ← hG_int]
  exact ge_of_tendsto hJ_tend (Eventually.of_forall fun n =>
    hJ_mono ⟨le_rfl, zero_lt_one⟩ (hsn_mem n) (hsn_mem n).1)

/-! ## 3. Lemma 6.3: Global Sheppard–Borell Sufficiency on `[0, 1]⁴` -/

/-- Exact Sheppard threshold 2-point validity: for every `γ ∈ (0, 1)`,
`gaussLambda (-γ)` satisfies `TwoPointValid ((2 / π) arcsin γ)` on all of `[0, 1]⁴`. -/
theorem twoPointValid_gaussLambda_sheppard {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    TwoPointValid ((2 / Real.pi) * Real.arcsin γ) (gaussLambda (-γ)) := by
  have hγ_neg : |-γ| < 1 := by rw [abs_neg, abs_of_pos hγ0]; exact hγ1
  refine
    { mem_Icc := fun a ha b hb => gaussLambda_mem_Icc hγ_neg ha hb
      zero_left := fun b _ => gaussLambda_zero_left (-γ) b
      zero_right := fun a _ => gaussLambda_zero_right (-γ) a
      one_left := fun b hb => gaussLambda_one_left (-γ) hb.1
      one_right := fun a ha => gaussLambda_one_right (-γ) ha.1 ha.2
      twoPt_nonneg := ?_ }
  intro a b h k hahp hahm hbkp hbkm
  let sh : ℕ → ℝ → ℝ := fun n x => (1 - 1 / ((n : ℝ) + 2)) * x + 1 / (2 * ((n : ℝ) + 2))
  have hsh_ioo : ∀ n x, x ∈ Icc (0 : ℝ) 1 → sh n x ∈ Ioo (0 : ℝ) 1 := fun n x hx => by
    dsimp [sh]
    have hn : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have h1 : 0 < 1 / (2 * ((n : ℝ) + 2)) := by positivity
    have h2 : 0 ≤ 1 - 1 / ((n : ℝ) + 2) := by
      have : 1 / ((n : ℝ) + 2) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      linarith
    have h3 : 1 / (2 * ((n : ℝ) + 2)) < 1 / ((n : ℝ) + 2) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith
    exact ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩
  have hsh_tend : ∀ x : ℝ, Tendsto (fun n => sh n x) atTop (𝓝 x) := fun x => by
    have h0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have h0' : Tendsto (fun n : ℕ => 1 / (2 * ((n : ℝ) + 2))) atTop (𝓝 0) := by
      have : (fun n : ℕ => 1 / (2 * ((n : ℝ) + 2))) =
          fun n : ℕ => (1 / 2 : ℝ) * (1 / ((n : ℝ) + 2)) := by ext n; field_simp
      rw [this]; simpa using h0.const_mul (1 / 2 : ℝ)
    simpa [sh] using (((tendsto_const_nhds (x := (1 : ℝ))).sub h0).mul_const x).add h0'
  have hlim : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
      Tendsto (fun n => gaussLambda (-γ) (sh n x) (sh n y)) atTop (𝓝 (gaussLambda (-γ) x y)) := by
    intro x hx y hy
    have hp : Tendsto (fun n => (sh n x, sh n y)) atTop (𝓝[Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1] (x, y)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨(hsh_tend x).prodMk_nhds (hsh_tend y), Eventually.of_forall fun n => ?_⟩
      exact ⟨⟨(hsh_ioo n x hx).1.le, (hsh_ioo n x hx).2.le⟩,
             ⟨(hsh_ioo n y hy).1.le, (hsh_ioo n y hy).2.le⟩⟩
    exact ((continuousOn_gaussLambda hγ_neg) (x, y) ⟨hx, hy⟩).tendsto.comp hp
  have ha_mem : a ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hahp.1, hahm.1], by linarith [hahp.2, hahm.2]⟩
  have hb_mem : b ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hbkp.1, hbkm.1], by linarith [hbkp.2, hbkm.2]⟩
  set r' : ℝ := (2 / Real.pi) * Real.arcsin γ
  have hcomb : Tendsto (fun n =>
      ((1 + r') / 4) * (gaussLambda (-γ) (sh n (a + h)) (sh n (b + k)) +
                        gaussLambda (-γ) (sh n (a - h)) (sh n (b - k))) +
      ((1 - r') / 4) * (gaussLambda (-γ) (sh n (a + h)) (sh n (b - k)) +
                        gaussLambda (-γ) (sh n (a - h)) (sh n (b + k))) -
      gaussLambda (-γ) (sh n a) (sh n b)) atTop (𝓝 (twoPtOp r' (gaussLambda (-γ)) a b h k)) := by
    unfold twoPtOp
    exact ((((hlim _ hahp _ hbkp).add (hlim _ hahm _ hbkm)).const_mul _).add
      (((hlim _ hahp _ hbkm).add (hlim _ hahm _ hbkp)).const_mul _)).sub (hlim _ ha_mem _ hb_mem)
  refine ge_of_tendsto hcomb (Eventually.of_forall fun n => ?_)
  have hmid_a : (sh n (a + h) + sh n (a - h)) / 2 = sh n a := by dsimp [sh]; ring
  have hmid_b : (sh n (b + k) + sh n (b - k)) / 2 = sh n b := by dsimp [sh]; ring
  have hstep := borell_sheppard_interior hγ0 hγ1
    (hsh_ioo n (a - h) hahm).1 (hsh_ioo n (a - h) hahm).2
    (hsh_ioo n (a + h) hahp).1 (hsh_ioo n (a + h) hahp).2
    (hsh_ioo n (b - k) hbkm).1 (hsh_ioo n (b - k) hbkm).2
    (hsh_ioo n (b + k) hbkp).1 (hsh_ioo n (b + k) hbkp).2
  rw [hmid_a, hmid_b] at hstep
  dsimp only [r'] at hstep ⊢
  linarith

/-- **Lemma 6.3 (`sheppard_borell_two_point`) — Sheppard–Borell Sufficiency**:
For every `r ∈ (0, 1)` and every `γ ∈ [sin(π r / 2), 1)`, the 2D Gaussian noise stability
`Λ_{-γ}^{Gauss}` satisfies `TwoPointValid r (gaussLambda (-γ))` globally on `[0, 1]⁴`. -/
theorem sheppard_borell_two_point {r γ : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hγ_lo : Real.sin (Real.pi * r / 2) ≤ γ) (hγ_hi : γ < 1) :
    TwoPointValid r (gaussLambda (-γ)) := by
  have hsin_pos : 0 < Real.sin (Real.pi * r / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  have hγ0 : 0 < γ := lt_of_lt_of_le hsin_pos hγ_lo
  have hγ_neg : |-γ| < 1 := by rw [abs_neg, abs_of_pos hγ0]; exact hγ_hi
  have hr_le : r ≤ (2 / Real.pi) * Real.arcsin γ := by
    have harg1 : -(Real.pi / 2) ≤ Real.pi * r / 2 := by nlinarith [Real.pi_pos]
    have harg2 : Real.pi * r / 2 ≤ Real.pi / 2 := by nlinarith [Real.pi_pos]
    have harc : Real.pi * r / 2 ≤ Real.arcsin γ := by
      rw [← Real.arcsin_sin harg1 harg2]
      exact Real.arcsin_le_arcsin hγ_lo
    have hpi : 0 < Real.pi := Real.pi_pos
    calc r = (2 / Real.pi) * (Real.pi * r / 2) := by field_simp [hpi.ne']
      _ ≤ (2 / Real.pi) * Real.arcsin γ := mul_le_mul_of_nonneg_left harc (by positivity)
  exact (twoPointValid_gaussLambda_sheppard hγ0 hγ_hi).of_supermodular_le hr0.le hr_le
    (supermodularOn01_gaussLambda hγ_neg)

/-- Explicit 4-variable inequality form of Lemma 6.3 (`sheppard_borell_two_point`). -/
theorem sheppard_borell_ineq {r γ : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hγ_lo : Real.sin (Real.pi * r / 2) ≤ γ) (hγ_hi : γ < 1)
    {a b h k : ℝ}
    (hahp : a + h ∈ Icc (0 : ℝ) 1) (hahm : a - h ∈ Icc (0 : ℝ) 1)
    (hbkp : b + k ∈ Icc (0 : ℝ) 1) (hbkm : b - k ∈ Icc (0 : ℝ) 1) :
    gaussLambda (-γ) a b ≤
      ((1 + r) / 4) * (gaussLambda (-γ) (a + h) (b + k) + gaussLambda (-γ) (a - h) (b - k)) +
      ((1 - r) / 4) * (gaussLambda (-γ) (a + h) (b - k) + gaussLambda (-γ) (a - h) (b + k)) := by
  have h2 := (sheppard_borell_two_point hr0 hr1 hγ_lo hγ_hi).twoPt_nonneg a b h k hahp hahm hbkp hbkm
  unfold twoPtOp at h2
  linarith

end YuQ9.Ell
