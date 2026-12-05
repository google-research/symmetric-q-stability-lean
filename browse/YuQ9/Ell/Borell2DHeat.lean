/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/
import YuQ9.Ell.Borell2DAux

/-!
# `YuQ9.Ell.Borell2DHeat`: Separable 2D Gaussian Bounds, Sheppard Quadrants, and 2D OU Integration by Parts

Helper module for `YuQ9.Ell.Borell2D` (Lemma 6.3):
1. Separable 2D Gaussian domination (`gaussPdf2_le_separable`, `integrable_abs_fst_mul_gaussPdf2`,
   `integrable_abs_snd_mul_gaussPdf2`) and exact 4-quadrant Sheppard integrals (`quadrant_integrals_gaussPdf2`).
2. Explicit Ornstein–Uhlenbeck step-function evolution (`ouKappa`, `ouStep`, `ouStepX`, `ouStepXX`, `ouStepS`)
   satisfying the exact OU PDE `u_s = -(1 / s) (u_{xx} - x u_x)`.
3. Partial derivatives of `Λ_{-γ}` (`lamNegA`, `lamNegB`, `lamNegAA`, `lamNegAB`, `lamNegBB`),
   uniform compact bounds, continuity helpers, and 2D Gaussian integration by parts (`ibp_2d_first`, `ibp_2d_second`).
-/

namespace YuQ9.Ell

open Set Filter MeasureTheory
open scoped Topology

/-! ## 1. Separable 2D Gaussian Bound & Quadrant Integrals via Sheppard's Formula -/

/-- Separable Gaussian majorant for `φ₂(x, y; γ)`:
`gaussPdf2 γ x y ≤ (1 / (2 π √(1 - γ²))) * exp(-c x²) * exp(-c y²)` with `c = 1 / (2 (1 + |γ|))`. -/
lemma gaussPdf2_le_separable {γ : ℝ} (hγ : |γ| < 1) (x y : ℝ) :
    gaussPdf2 γ x y ≤
      (1 / (2 * Real.pi * Real.sqrt (1 - γ ^ 2))) *
        (Real.exp (-(1 / (2 * (1 + |γ|))) * x ^ 2) * Real.exp (-(1 / (2 * (1 + |γ|))) * y ^ 2)) := by
  have hs : 0 < 1 - γ ^ 2 := one_sub_sq_pos hγ
  have h1m : 0 < 1 - |γ| := by linarith
  have h1p : 0 < 1 + |γ| := by linarith [abs_nonneg γ]
  have hprod : (1 - |γ|) * (1 + |γ|) = 1 - γ ^ 2 := by
    have : |γ| ^ 2 = γ ^ 2 := sq_abs γ
    nlinarith
  have hquad : (1 - |γ|) * (x ^ 2 + y ^ 2) ≤ x ^ 2 - 2 * γ * x * y + y ^ 2 := by
    have h1 : |γ * x * y| = |γ| * (|x| * |y|) := by rw [abs_mul, abs_mul, mul_assoc]
    have h2 : γ * x * y ≤ |γ| * (|x| * |y|) := le_trans (le_abs_self _) (le_of_eq h1)
    have h3 : 2 * |x| * |y| ≤ x ^ 2 + y ^ 2 := by
      have : 0 ≤ (|x| - |y|) ^ 2 := sq_nonneg _
      nlinarith [sq_abs x, sq_abs y]
    nlinarith [abs_nonneg γ]
  have hexp_le : -(x ^ 2 - 2 * γ * x * y + y ^ 2) / (2 * (1 - γ ^ 2)) ≤
      -(1 / (2 * (1 + |γ|))) * x ^ 2 + -(1 / (2 * (1 + |γ|))) * y ^ 2 := by
    have hdiv : (1 - |γ|) * (x ^ 2 + y ^ 2) / (2 * (1 - γ ^ 2)) ≤
        (x ^ 2 - 2 * γ * x * y + y ^ 2) / (2 * (1 - γ ^ 2)) :=
      div_le_div_of_nonneg_right hquad (by positivity)
    have hsimp : (1 - |γ|) * (x ^ 2 + y ^ 2) / (2 * (1 - γ ^ 2)) =
        (1 / (2 * (1 + |γ|))) * x ^ 2 + (1 / (2 * (1 + |γ|))) * y ^ 2 := by
      rw [← hprod]; field_simp [h1m.ne', h1p.ne']
    have hneg : -(x ^ 2 - 2 * γ * x * y + y ^ 2) / (2 * (1 - γ ^ 2)) =
        -((x ^ 2 - 2 * γ * x * y + y ^ 2) / (2 * (1 - γ ^ 2))) := by ring
    have hrhs : -(1 / (2 * (1 + |γ|))) * x ^ 2 + -(1 / (2 * (1 + |γ|))) * y ^ 2 =
        -((1 / (2 * (1 + |γ|))) * x ^ 2 + (1 / (2 * (1 + |γ|))) * y ^ 2) := by ring
    linarith
  unfold gaussPdf2
  rw [← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (by positivity)

lemma integrable_abs_fst_mul_gaussPdf2 {γ : ℝ} (hγ : |γ| < 1) :
    Integrable (fun p : ℝ × ℝ => |p.1| * gaussPdf2 γ p.1 p.2) (volume.prod volume) := by
  set c : ℝ := 1 / (2 * (1 + |γ|))
  have hc : 0 < c := by dsimp [c]; have := abs_nonneg γ; positivity
  set C : ℝ := 1 / (2 * Real.pi * Real.sqrt (1 - γ ^ 2))
  have h1 : Integrable (fun x : ℝ => C * (|x| * Real.exp (-c * x ^ 2))) volume :=
    (integrable_abs_mul_exp_neg_mul_sq hc).const_mul C
  have h2 : Integrable (fun y : ℝ => Real.exp (-c * y ^ 2)) volume :=
    integrable_exp_neg_mul_sq hc
  refine (h1.mul_prod h2).mono'
    ((continuous_abs.comp continuous_fst).mul (continuous_gaussPdf2_prod γ)).aestronglyMeasurable
    (Eventually.of_forall fun p => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (gaussPdf2_pos hγ p.1 p.2).le)]
  have hle := gaussPdf2_le_separable hγ p.1 p.2
  calc |p.1| * gaussPdf2 γ p.1 p.2
      ≤ |p.1| * (C * (Real.exp (-c * p.1 ^ 2) * Real.exp (-c * p.2 ^ 2))) :=
        mul_le_mul_of_nonneg_left hle (abs_nonneg _)
    _ = C * (|p.1| * Real.exp (-c * p.1 ^ 2)) * Real.exp (-c * p.2 ^ 2) := by ring

lemma integrable_abs_snd_mul_gaussPdf2 {γ : ℝ} (hγ : |γ| < 1) :
    Integrable (fun p : ℝ × ℝ => |p.2| * gaussPdf2 γ p.1 p.2) (volume.prod volume) := by
  set c : ℝ := 1 / (2 * (1 + |γ|))
  have hc : 0 < c := by dsimp [c]; have := abs_nonneg γ; positivity
  set C : ℝ := 1 / (2 * Real.pi * Real.sqrt (1 - γ ^ 2))
  have h1 : Integrable (fun x : ℝ => C * Real.exp (-c * x ^ 2)) volume :=
    (integrable_exp_neg_mul_sq hc).const_mul C
  have h2 : Integrable (fun y : ℝ => |y| * Real.exp (-c * y ^ 2)) volume :=
    integrable_abs_mul_exp_neg_mul_sq hc
  refine (h1.mul_prod h2).mono'
    ((continuous_abs.comp continuous_snd).mul (continuous_gaussPdf2_prod γ)).aestronglyMeasurable
    (Eventually.of_forall fun p => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (gaussPdf2_pos hγ p.1 p.2).le)]
  have hle := gaussPdf2_le_separable hγ p.1 p.2
  calc |p.2| * gaussPdf2 γ p.1 p.2
      ≤ |p.2| * (C * (Real.exp (-c * p.1 ^ 2) * Real.exp (-c * p.2 ^ 2))) :=
        mul_le_mul_of_nonneg_left hle (abs_nonneg _)
    _ = C * Real.exp (-c * p.1 ^ 2) * (|p.2| * Real.exp (-c * p.2 ^ 2)) := by ring

/-- Exact values of the 4 open-quadrant integrals of `φ₂(x, y; γ)` via Sheppard's formula:
`r' = (2 / π) arcsin γ` gives weights `(1 + r') / 4` on `{++, --}` and `(1 - r') / 4` on `{+-, -+}`. -/
lemma quadrant_integrals_gaussPdf2 {γ : ℝ} (hγ : |γ| < 1) :
    let r' := (2 / Real.pi) * Real.arcsin γ
    (∫ p in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), gaussPdf2 γ p.1 p.2 = (1 + r') / 4) ∧
    (∫ p in Iio (0 : ℝ) ×ˢ Iio (0 : ℝ), gaussPdf2 γ p.1 p.2 = (1 + r') / 4) ∧
    (∫ p in Ioi (0 : ℝ) ×ˢ Iio (0 : ℝ), gaussPdf2 γ p.1 p.2 = (1 - r') / 4) ∧
    (∫ p in Iio (0 : ℝ) ×ˢ Ioi (0 : ℝ), gaussPdf2 γ p.1 p.2 = (1 - r') / 4) := by
  intro r'
  have hshep : gaussOrthant γ 0 0 = (1 + r') / 4 := by
    rw [sheppard_formula hγ]; dsimp [r']
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    field_simp [hpi]; ring
  have hIio_ae : (Iio (0 : ℝ) : Set ℝ) =ᵐ[volume] Iic (0 : ℝ) := Iio_ae_eq_Iic
  -- `(--)` quadrant equals `gaussOrthant γ 0 0 = (1 + r') / 4`.
  have hMM : ∫ p in Iio (0 : ℝ) ×ˢ Iio (0 : ℝ), gaussPdf2 γ p.1 p.2 = (1 + r') / 4 := by
    rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
      setIntegral_prod _ (integrable_gaussPdf2_prod hγ).integrableOn]
    have hinner : ∀ x, ∫ y in Iio (0 : ℝ), gaussPdf2 γ x y = ∫ y in Iic (0 : ℝ), gaussPdf2 γ x y :=
      fun x => setIntegral_congr_set hIio_ae
    simp_rw [hinner]
    rw [setIntegral_congr_set hIio_ae,
      ← setIntegral_prod _ (integrable_gaussPdf2_prod hγ).integrableOn,
      ← show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
      ← gaussOrthant_eq_prod_integral hγ 0 0, hshep]
  -- `(++)` quadrant equals `(--)` quadrant by `(x, y) ↦ (-x, -y)`.
  have hPP : ∫ p in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), gaussPdf2 γ p.1 p.2 = (1 + r') / 4 := by
    rw [← hMM, show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
      setIntegral_prod _ (integrable_gaussPdf2_prod hγ).integrableOn,
      setIntegral_prod _ (integrable_gaussPdf2_prod hγ).integrableOn]
    have hneg_x : ∀ (f : ℝ → ℝ), ∫ x in Ioi (0 : ℝ), f x = ∫ x in Iio (0 : ℝ), f (-x) := fun f => by
      rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Iio,
        ← integral_neg_eq_self]
      congr 1; funext x
      by_cases hx : x < 0
      · rw [Set.indicator_of_mem (show -x ∈ Ioi (0 : ℝ) from by rw [Set.mem_Ioi]; linarith),
          Set.indicator_of_mem (show x ∈ Iio (0 : ℝ) from hx)]
      · rw [Set.indicator_of_notMem (show -x ∉ Ioi (0 : ℝ) from fun h => hx (by linarith [Set.mem_Ioi.mp h])),
          Set.indicator_of_notMem (show x ∉ Iio (0 : ℝ) from hx)]
    rw [hneg_x]
    refine setIntegral_congr_fun measurableSet_Iio fun x _ => ?_
    rw [hneg_x]
    refine setIntegral_congr_fun measurableSet_Iio fun y _ => ?_
    exact gaussPdf2_neg γ x y
  -- `(-+)` quadrant: by 1D Fubini, `∫_{x < 0} (∫_{y < 0} + ∫_{y > 0}) = ∫_{x < 0} φ(x) = 1/2`.
  have hMP : ∫ p in Iio (0 : ℝ) ×ˢ Ioi (0 : ℝ), gaussPdf2 γ p.1 p.2 = (1 - r') / 4 := by
    have hdisj : Disjoint (Iic (0 : ℝ)) (Ioi (0 : ℝ)) :=
      Set.disjoint_left.mpr fun y hy1 hy2 => by linarith [Set.mem_Iic.mp hy1, Set.mem_Ioi.mp hy2]
    have hrow : ∀ x : ℝ, (∫ y in Iio (0 : ℝ), gaussPdf2 γ x y) +
        (∫ y in Ioi (0 : ℝ), gaussPdf2 γ x y) = gaussPdf x := fun x => by
      rw [setIntegral_congr_set hIio_ae,
        ← setIntegral_union hdisj measurableSet_Ioi
          (integrable_gaussPdf2_y hγ x).integrableOn (integrable_gaussPdf2_y hγ x).integrableOn,
        Iic_union_Ioi, Measure.restrict_univ, integral_gaussPdf2_y hγ x]
    have h1 : ∫ p in Iio (0 : ℝ) ×ˢ Iio (0 : ℝ), gaussPdf2 γ p.1 p.2 =
        ∫ x in Iio (0 : ℝ), ∫ y in Iio (0 : ℝ), gaussPdf2 γ x y := by
      rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
        setIntegral_prod _ (integrable_gaussPdf2_prod hγ).integrableOn]
    have h2 : ∫ p in Iio (0 : ℝ) ×ˢ Ioi (0 : ℝ), gaussPdf2 γ p.1 p.2 =
        ∫ x in Iio (0 : ℝ), ∫ y in Ioi (0 : ℝ), gaussPdf2 γ x y := by
      rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
        setIntegral_prod _ (integrable_gaussPdf2_prod hγ).integrableOn]
    have hi1 : IntegrableOn (fun x => ∫ y in Iio (0 : ℝ), gaussPdf2 γ x y) (Iio 0) volume := by
      refine integrable_gaussPdf.integrableOn.mono' ?_ (Eventually.of_forall fun x => ?_)
      · have heq : (fun x => ∫ y in Iio (0 : ℝ), gaussPdf2 γ x y) =
            fun x => gaussPdf x * gaussCdf ((0 - γ * x) / Real.sqrt (1 - γ ^ 2)) := by
          ext x; rw [setIntegral_congr_set hIio_ae, integral_gaussPdf2_Iic_y hγ x 0]
        rw [heq]; exact (continuous_gaussOrthant_integrand γ 0).aestronglyMeasurable
      · rw [setIntegral_congr_set hIio_ae, integral_gaussPdf2_Iic_y hγ x 0,
          Real.norm_of_nonneg (mul_nonneg (gaussPdf_pos x).le (gaussCdf_pos _).le)]
        exact mul_le_of_le_one_right (gaussPdf_pos x).le (gaussCdf_lt_one _).le
    have hi2 : IntegrableOn (fun x => ∫ y in Ioi (0 : ℝ), gaussPdf2 γ x y) (Iio 0) volume := by
      have heq : (fun x => ∫ y in Ioi (0 : ℝ), gaussPdf2 γ x y) =
          fun x => gaussPdf x - ∫ y in Iio (0 : ℝ), gaussPdf2 γ x y := by
        ext x; linarith [hrow x]
      rw [heq]; exact integrable_gaussPdf.integrableOn.sub hi1
    have hsum : (∫ p in Iio (0 : ℝ) ×ˢ Iio (0 : ℝ), gaussPdf2 γ p.1 p.2) +
        (∫ p in Iio (0 : ℝ) ×ˢ Ioi (0 : ℝ), gaussPdf2 γ p.1 p.2) = 1 / 2 := by
      rw [h1, h2, ← integral_add hi1 hi2]
      simp_rw [hrow]
      rw [setIntegral_congr_set hIio_ae, ← gaussCdf_eq_integral_Iic, gaussCdf_zero]
    linarith
  -- `(+-)` quadrant: equal to `(-+)` by `(x, y) ↦ (y, x)` symmetry!
  have hPM : ∫ p in Ioi (0 : ℝ) ×ˢ Iio (0 : ℝ), gaussPdf2 γ p.1 p.2 = (1 - r') / 4 := by
    rw [← hMP]
    have h1 : Integrable (fun p : ℝ × ℝ =>
        (Ioi (0 : ℝ) ×ˢ Iio (0 : ℝ)).indicator (fun q => gaussPdf2 γ q.1 q.2) p) (volume.prod volume) :=
      (integrable_gaussPdf2_prod hγ).indicator (measurableSet_Ioi.prod measurableSet_Iio)
    have h2 : Integrable (fun p : ℝ × ℝ =>
        (Iio (0 : ℝ) ×ˢ Ioi (0 : ℝ)).indicator (fun q => gaussPdf2 γ q.1 q.2) p) (volume.prod volume) :=
      (integrable_gaussPdf2_prod hγ).indicator (measurableSet_Iio.prod measurableSet_Ioi)
    rw [← integral_indicator (measurableSet_Ioi.prod measurableSet_Iio),
      ← integral_indicator (measurableSet_Iio.prod measurableSet_Ioi),
      show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
      integral_prod _ h1, integral_prod _ h2, integral_integral_swap h1]
    congr 1; funext v; congr 1; funext u
    by_cases hmem : (v, u) ∈ Iio (0 : ℝ) ×ˢ Ioi (0 : ℝ)
    · have hmem' : (u, v) ∈ Ioi (0 : ℝ) ×ˢ Iio (0 : ℝ) := ⟨hmem.2, hmem.1⟩
      rw [Set.indicator_of_mem hmem', Set.indicator_of_mem hmem, gaussPdf2_symm]
    · have hmem' : (u, v) ∉ Ioi (0 : ℝ) ×ˢ Iio (0 : ℝ) := fun h => hmem ⟨h.2, h.1⟩
      rw [Set.indicator_of_notMem hmem', Set.indicator_of_notMem hmem]
  exact ⟨hPP, hMM, hPM, hMP⟩

/-! ## 2. Explicit Ornstein–Uhlenbeck Step Evolution & Partial Derivatives of `Λ_{-γ}` -/

/-- Scale parameter `κ(s) = s / √(1 - s²)` for `s ∈ [0, 1)`. -/
noncomputable def ouKappa (s : ℝ) : ℝ := s / Real.sqrt (1 - s ^ 2)

/-- Smoothed 1D step function `u(s, x) = a_- + (a_+ - a_-) Φ(κ(s) x)` for `s ∈ [0, 1)`. -/
noncomputable def ouStep (a_m a_p s x : ℝ) : ℝ :=
  a_m + (a_p - a_m) * gaussCdf (ouKappa s * x)

/-- Spatial derivative `u_x(s, x) = (a_+ - a_-) κ(s) φ(κ(s) x)`. -/
noncomputable def ouStepX (a_m a_p s x : ℝ) : ℝ :=
  (a_p - a_m) * ouKappa s * gaussPdf (ouKappa s * x)

/-- Second spatial derivative `u_{xx}(s, x) = -κ(s)² x u_x(s, x)`. -/
noncomputable def ouStepXX (a_m a_p s x : ℝ) : ℝ :=
  -(ouKappa s) ^ 2 * x * ouStepX a_m a_p s x

/-- Time derivative `u_s(s, x) = (a_+ - a_-) (1 - s²)^{-3/2} x φ(κ(s) x)`. -/
noncomputable def ouStepS (a_m a_p s x : ℝ) : ℝ :=
  (a_p - a_m) * (1 / ((1 - s ^ 2) * Real.sqrt (1 - s ^ 2))) * x * gaussPdf (ouKappa s * x)

lemma ouStep_zero (a_m a_p x : ℝ) : ouStep a_m a_p 0 x = (a_p + a_m) / 2 := by
  unfold ouStep ouKappa; simp [gaussCdf_zero]; ring

lemma ouStep_mem_Icc {a_m a_p : ℝ} (s x : ℝ) :
    min a_m a_p ≤ ouStep a_m a_p s x ∧ ouStep a_m a_p s x ≤ max a_m a_p := by
  unfold ouStep
  have h0 : 0 ≤ gaussCdf (ouKappa s * x) := (gaussCdf_pos _).le
  have h1 : gaussCdf (ouKappa s * x) ≤ 1 := (gaussCdf_lt_one _).le
  rcases le_total a_m a_p with h | h
  · rw [min_eq_left h, max_eq_right h]; constructor <;> nlinarith
  · rw [min_eq_right h, max_eq_left h]; constructor <;> nlinarith

lemma ouStep_mem_Ioo {a_m a_p : ℝ} (hm0 : 0 < a_m) (hm1 : a_m < 1)
    (hp0 : 0 < a_p) (hp1 : a_p < 1) (s x : ℝ) :
    ouStep a_m a_p s x ∈ Ioo (0 : ℝ) 1 := by
  have h := ouStep_mem_Icc (a_m := a_m) (a_p := a_p) s x
  exact ⟨lt_of_lt_of_le (lt_min hm0 hp0) h.1, lt_of_le_of_lt h.2 (max_lt hm1 hp1)⟩

lemma continuous_ouStep (a_m a_p s : ℝ) : Continuous (ouStep a_m a_p s) := by
  unfold ouStep
  exact continuous_const.add (continuous_const.mul (continuous_gaussCdf.comp (continuous_const.mul continuous_id)))

lemma continuous_ouStepX (a_m a_p s : ℝ) : Continuous (ouStepX a_m a_p s) := by
  unfold ouStepX
  exact continuous_const.mul (continuous_gaussPdf.comp (continuous_const.mul continuous_id))

lemma continuous_ouStepXX (a_m a_p s : ℝ) : Continuous (ouStepXX a_m a_p s) := by
  unfold ouStepXX
  exact (continuous_const.mul continuous_id).mul (continuous_ouStepX a_m a_p s)

lemma continuous_ouStepS (a_m a_p s : ℝ) : Continuous (ouStepS a_m a_p s) := by
  unfold ouStepS
  exact (continuous_const.mul continuous_id).mul (continuous_gaussPdf.comp (continuous_const.mul continuous_id))

lemma continuous_gaussInv_ouStep {a_m a_p : ℝ} (hm0 : 0 < a_m) (hm1 : a_m < 1)
    (hp0 : 0 < a_p) (hp1 : a_p < 1) (s : ℝ) :
    Continuous (fun x => gaussInv (ouStep a_m a_p s x)) :=
  continuous_iff_continuousAt.mpr fun x =>
    (continuousAt_gaussInv (ouStep_mem_Ioo hm0 hm1 hp0 hp1 s x).1
      (ouStep_mem_Ioo hm0 hm1 hp0 hp1 s x).2).comp (continuous_ouStep a_m a_p s).continuousAt

lemma hasDerivAt_ouStep_x (a_m a_p s x : ℝ) :
    HasDerivAt (ouStep a_m a_p s) (ouStepX a_m a_p s x) x := by
  unfold ouStep ouStepX
  have hlin : HasDerivAt (fun t : ℝ => ouKappa s * t) (ouKappa s) x := by
    simpa using (hasDerivAt_id x).const_mul (ouKappa s)
  exact (((hasDerivAt_gaussCdf _).comp x hlin).const_mul (a_p - a_m) |>.const_add a_m).congr_deriv
    (by ring)

lemma hasDerivAt_ouStepX_x (a_m a_p s x : ℝ) :
    HasDerivAt (ouStepX a_m a_p s) (ouStepXX a_m a_p s x) x := by
  have hlin : HasDerivAt (fun t : ℝ => ouKappa s * t) (ouKappa s) x := by
    simpa using (hasDerivAt_id x).const_mul (ouKappa s)
  have h := ((hasDerivAt_gaussPdf _).comp x hlin).const_mul ((a_p - a_m) * ouKappa s)
  refine h.congr_deriv ?_
  unfold ouStepXX ouStepX; ring

lemma hasDerivAt_ouKappa {s : ℝ} (hs : |s| < 1) :
    HasDerivAt ouKappa (1 / ((1 - s ^ 2) * Real.sqrt (1 - s ^ 2))) s := by
  have h1 : 0 < 1 - s ^ 2 := one_sub_sq_pos hs
  have hsr : 0 < Real.sqrt (1 - s ^ 2) := Real.sqrt_pos.mpr h1
  have hden : HasDerivAt (fun t : ℝ => Real.sqrt (1 - t ^ 2)) (-s / Real.sqrt (1 - s ^ 2)) s := by
    have ha : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (-2 * s) s :=
      ((hasDerivAt_pow 2 s).const_sub 1).congr_deriv (by ring)
    refine (ha.sqrt h1.ne').congr_deriv ?_; field_simp [hsr.ne']
  unfold ouKappa
  refine ((hasDerivAt_id s).div hden hsr.ne').congr_deriv ?_
  have hsq : Real.sqrt (1 - s ^ 2) ^ 2 = 1 - s ^ 2 := Real.sq_sqrt h1.le
  simp only [id_eq]
  field_simp [hsr.ne', h1.ne']
  rw [hsq]; ring

lemma hasDerivAt_ouStep_s {s : ℝ} (hs : |s| < 1) (a_m a_p x : ℝ) :
    HasDerivAt (fun t => ouStep a_m a_p t x) (ouStepS a_m a_p s x) s := by
  unfold ouStep ouStepS
  have harg : HasDerivAt (fun t => ouKappa t * x)
      ((1 / ((1 - s ^ 2) * Real.sqrt (1 - s ^ 2))) * x) s :=
    (hasDerivAt_ouKappa hs).mul_const x
  exact (((hasDerivAt_gaussCdf _).comp s harg).const_mul (a_p - a_m) |>.const_add a_m).congr_deriv
    (by ring)

/-- Exact Ornstein–Uhlenbeck PDE for `ouStep`: for `s ∈ (0, 1)`,
`u_s(s, x) = -(1 / s) * (u_{xx}(s, x) - x * u_x(s, x))`. -/
lemma ouStep_pde {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (a_m a_p x : ℝ) :
    ouStepS a_m a_p s x = -(1 / s) * (ouStepXX a_m a_p s x - x * ouStepX a_m a_p s x) := by
  have h1 : 0 < 1 - s ^ 2 := by nlinarith
  have hsr : Real.sqrt (1 - s ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h1).ne'
  have hsq : Real.sqrt (1 - s ^ 2) ^ 2 = 1 - s ^ 2 := Real.sq_sqrt h1.le
  unfold ouStepS ouStepXX ouStepX ouKappa
  field_simp [hs0.ne', h1.ne', hsr]
  rw [hsq]; ring

/-- Uniform positive lower bound on `φ(Φ⁻¹(u))` whenever `u ∈ [δ, 1 - δ]` (`0 < δ < 1`). -/
lemma gaussPdf_gaussInv_ge_of_mem_Icc {δ u : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hu_lo : δ ≤ u) (hu_hi : u ≤ 1 - δ) :
    gaussPdf (gaussInv δ) ≤ gaussPdf (gaussInv u) := by
  have hu0 : 0 < u := lt_of_lt_of_le hδ0 hu_lo
  have hu1 : u < 1 := lt_of_le_of_lt hu_hi (by linarith)
  have h1 : gaussInv δ ≤ gaussInv u :=
    strictMonoOn_gaussInv.monotoneOn ⟨hδ0, hδ1⟩ ⟨hu0, hu1⟩ hu_lo
  have h2 : gaussInv u ≤ -gaussInv δ := by
    rw [← gaussInv_one_sub hδ0 hδ1]
    exact strictMonoOn_gaussInv.monotoneOn ⟨hu0, hu1⟩ ⟨by linarith, by linarith⟩ hu_hi
  have hsq : gaussInv u ^ 2 ≤ gaussInv δ ^ 2 := by nlinarith
  unfold gaussPdf
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)

/-- Uniform upper bound on `φ₂(Φ⁻¹ u, Φ⁻¹ v; -γ) / (φ(Φ⁻¹ u) * φ(Φ⁻¹ v))` on `[δ, 1 - δ]²`. -/
lemma hess_bound_on_compact {γ δ u v : ℝ} (hγ : |γ| < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hu : u ∈ Icc δ (1 - δ)) (hv : v ∈ Icc δ (1 - δ)) :
    gaussPdf2 (-γ) (gaussInv u) (gaussInv v) / (gaussPdf (gaussInv u) * gaussPdf (gaussInv v)) ≤
      1 / (2 * Real.pi * Real.sqrt (1 - γ ^ 2) * gaussPdf (gaussInv δ) ^ 2) ∧
    gaussPdf2 (-γ) (gaussInv u) (gaussInv v) / gaussPdf (gaussInv u) ^ 2 ≤
      1 / (2 * Real.pi * Real.sqrt (1 - γ ^ 2) * gaussPdf (gaussInv δ) ^ 2) := by
  have hs : 0 < 1 - γ ^ 2 := one_sub_sq_pos hγ
  have hnum_le : gaussPdf2 (-γ) (gaussInv u) (gaussInv v) ≤
      1 / (2 * Real.pi * Real.sqrt (1 - γ ^ 2)) := by
    unfold gaussPdf2
    rw [neg_sq]
    have hq : 0 ≤ (gaussInv u ^ 2 - 2 * -γ * gaussInv u * gaussInv v + gaussInv v ^ 2) := by
      have h1 : |γ| ≤ 1 := hγ.le
      have h2 : 2 * (-γ * gaussInv u * gaussInv v) ≤ 2 * (|gaussInv u| * |gaussInv v|) := by
        have ha : -γ * gaussInv u * gaussInv v ≤ |-γ * gaussInv u * gaussInv v| := le_abs_self _
        rw [abs_mul, abs_mul, abs_neg] at ha
        nlinarith [mul_nonneg (abs_nonneg (gaussInv u)) (abs_nonneg (gaussInv v))]
      have h3 : 2 * (|gaussInv u| * |gaussInv v|) ≤ gaussInv u ^ 2 + gaussInv v ^ 2 := by
        have := sq_nonneg (|gaussInv u| - |gaussInv v|)
        nlinarith [sq_abs (gaussInv u), sq_abs (gaussInv v)]
      linarith
    have hexp : Real.exp (-(gaussInv u ^ 2 - 2 * -γ * gaussInv u * gaussInv v + gaussInv v ^ 2) /
        (2 * (1 - γ ^ 2))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
    exact mul_le_of_le_one_right (by positivity) hexp
  have hm_pos : 0 < gaussPdf (gaussInv δ) := gaussPdf_pos _
  have hpu : gaussPdf (gaussInv δ) ≤ gaussPdf (gaussInv u) :=
    gaussPdf_gaussInv_ge_of_mem_Icc hδ0 hδ1 hu.1 hu.2
  have hpv : gaussPdf (gaussInv δ) ≤ gaussPdf (gaussInv v) :=
    gaussPdf_gaussInv_ge_of_mem_Icc hδ0 hδ1 hv.1 hv.2
  have hden1 : gaussPdf (gaussInv δ) ^ 2 ≤ gaussPdf (gaussInv u) * gaussPdf (gaussInv v) := by nlinarith
  have hden2 : gaussPdf (gaussInv δ) ^ 2 ≤ gaussPdf (gaussInv u) ^ 2 := by nlinarith
  constructor
  · calc gaussPdf2 (-γ) (gaussInv u) (gaussInv v) / (gaussPdf (gaussInv u) * gaussPdf (gaussInv v))
        ≤ (1 / (2 * Real.pi * Real.sqrt (1 - γ ^ 2))) / gaussPdf (gaussInv δ) ^ 2 :=
          div_le_div₀ (by positivity) hnum_le (sq_pos_of_pos hm_pos) hden1
      _ = 1 / (2 * Real.pi * Real.sqrt (1 - γ ^ 2) * gaussPdf (gaussInv δ) ^ 2) := by rw [div_div]
  · calc gaussPdf2 (-γ) (gaussInv u) (gaussInv v) / gaussPdf (gaussInv u) ^ 2
        ≤ (1 / (2 * Real.pi * Real.sqrt (1 - γ ^ 2))) / gaussPdf (gaussInv δ) ^ 2 :=
          div_le_div₀ (by positivity) hnum_le (sq_pos_of_pos hm_pos) hden2
      _ = 1 / (2 * Real.pi * Real.sqrt (1 - γ ^ 2) * gaussPdf (gaussInv δ) ^ 2) := by rw [div_div]

/-- First and second partial derivatives of `Λ_{-γ}` on `(0, 1)²`. -/
noncomputable def lamNegA (γ a b : ℝ) : ℝ :=
  gaussCdf ((gaussInv b + γ * gaussInv a) / Real.sqrt (1 - γ ^ 2))

noncomputable def lamNegB (γ a b : ℝ) : ℝ :=
  gaussCdf ((gaussInv a + γ * gaussInv b) / Real.sqrt (1 - γ ^ 2))

noncomputable def lamNegAA (γ a b : ℝ) : ℝ :=
  γ * gaussPdf2 (-γ) (gaussInv a) (gaussInv b) / gaussPdf (gaussInv a) ^ 2

noncomputable def lamNegAB (γ a b : ℝ) : ℝ :=
  gaussPdf2 (-γ) (gaussInv a) (gaussInv b) / (gaussPdf (gaussInv a) * gaussPdf (gaussInv b))

noncomputable def lamNegBB (γ a b : ℝ) : ℝ :=
  γ * gaussPdf2 (-γ) (gaussInv a) (gaussInv b) / gaussPdf (gaussInv b) ^ 2

lemma continuousAt_lamNegA (γ : ℝ) {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1) :
    ContinuousAt (fun q : ℝ × ℝ => lamNegA γ q.1 q.2) (a, b) := by
  unfold lamNegA
  have hc1 : ContinuousAt (fun q : ℝ × ℝ => gaussInv q.1) (a, b) :=
    (continuousAt_gaussInv ha0 ha1).comp continuousAt_fst
  have hc2 : ContinuousAt (fun q : ℝ × ℝ => gaussInv q.2) (a, b) :=
    (continuousAt_gaussInv hb0 hb1).comp continuousAt_snd
  exact continuous_gaussCdf.continuousAt.comp
    ((hc2.add (continuousAt_const.mul hc1)).div_const _)

lemma continuous_lamNegA_ouStep {γ a_m a_p b_m b_p : ℝ}
    (ham0 : 0 < a_m) (ham1 : a_m < 1) (hap0 : 0 < a_p) (hap1 : a_p < 1)
    (hbm0 : 0 < b_m) (hbm1 : b_m < 1) (hbp0 : 0 < b_p) (hbp1 : b_p < 1) (s : ℝ) :
    Continuous (fun p : ℝ × ℝ => lamNegA γ (ouStep a_m a_p s p.1) (ouStep b_m b_p s p.2)) := by
  unfold lamNegA
  have hu := continuous_gaussInv_ouStep ham0 ham1 hap0 hap1 s
  have hv := continuous_gaussInv_ouStep hbm0 hbm1 hbp0 hbp1 s
  exact continuous_gaussCdf.comp (((hv.comp continuous_snd).add
    (continuous_const.mul (hu.comp continuous_fst))).div_const _)

lemma continuous_lamNegB_ouStep {γ a_m a_p b_m b_p : ℝ}
    (ham0 : 0 < a_m) (ham1 : a_m < 1) (hap0 : 0 < a_p) (hap1 : a_p < 1)
    (hbm0 : 0 < b_m) (hbm1 : b_m < 1) (hbp0 : 0 < b_p) (hbp1 : b_p < 1) (s : ℝ) :
    Continuous (fun p : ℝ × ℝ => lamNegB γ (ouStep a_m a_p s p.1) (ouStep b_m b_p s p.2)) := by
  unfold lamNegB
  have hu := continuous_gaussInv_ouStep ham0 ham1 hap0 hap1 s
  have hv := continuous_gaussInv_ouStep hbm0 hbm1 hbp0 hbp1 s
  exact continuous_gaussCdf.comp (((hu.comp continuous_fst).add
    (continuous_const.mul (hv.comp continuous_snd))).div_const _)

lemma continuous_lamNegAA_ouStep {γ a_m a_p b_m b_p : ℝ}
    (ham0 : 0 < a_m) (ham1 : a_m < 1) (hap0 : 0 < a_p) (hap1 : a_p < 1)
    (hbm0 : 0 < b_m) (hbm1 : b_m < 1) (hbp0 : 0 < b_p) (hbp1 : b_p < 1) (s : ℝ) :
    Continuous (fun p : ℝ × ℝ => lamNegAA γ (ouStep a_m a_p s p.1) (ouStep b_m b_p s p.2)) := by
  unfold lamNegAA
  have hu : Continuous (fun p : ℝ × ℝ => gaussInv (ouStep a_m a_p s p.1)) :=
    (continuous_gaussInv_ouStep ham0 ham1 hap0 hap1 s).comp continuous_fst
  have hv : Continuous (fun p : ℝ × ℝ => gaussInv (ouStep b_m b_p s p.2)) :=
    (continuous_gaussInv_ouStep hbm0 hbm1 hbp0 hbp1 s).comp continuous_snd
  have hpdf2 := (continuous_gaussPdf2_prod (-γ)).comp (hu.prodMk hv)
  have hden := (continuous_gaussPdf.comp hu).pow 2
  exact (continuous_const.mul hpdf2).div hden fun p => pow_ne_zero 2 (gaussPdf_pos _).ne'

lemma continuous_lamNegBB_ouStep {γ a_m a_p b_m b_p : ℝ}
    (ham0 : 0 < a_m) (ham1 : a_m < 1) (hap0 : 0 < a_p) (hap1 : a_p < 1)
    (hbm0 : 0 < b_m) (hbm1 : b_m < 1) (hbp0 : 0 < b_p) (hbp1 : b_p < 1) (s : ℝ) :
    Continuous (fun p : ℝ × ℝ => lamNegBB γ (ouStep a_m a_p s p.1) (ouStep b_m b_p s p.2)) := by
  unfold lamNegBB
  have hu : Continuous (fun p : ℝ × ℝ => gaussInv (ouStep a_m a_p s p.1)) :=
    (continuous_gaussInv_ouStep ham0 ham1 hap0 hap1 s).comp continuous_fst
  have hv : Continuous (fun p : ℝ × ℝ => gaussInv (ouStep b_m b_p s p.2)) :=
    (continuous_gaussInv_ouStep hbm0 hbm1 hbp0 hbp1 s).comp continuous_snd
  have hpdf2 := (continuous_gaussPdf2_prod (-γ)).comp (hu.prodMk hv)
  have hden := (continuous_gaussPdf.comp hv).pow 2
  exact (continuous_const.mul hpdf2).div hden fun p => pow_ne_zero 2 (gaussPdf_pos _).ne'

lemma continuous_lamNegAB_ouStep {γ a_m a_p b_m b_p : ℝ}
    (ham0 : 0 < a_m) (ham1 : a_m < 1) (hap0 : 0 < a_p) (hap1 : a_p < 1)
    (hbm0 : 0 < b_m) (hbm1 : b_m < 1) (hbp0 : 0 < b_p) (hbp1 : b_p < 1) (s : ℝ) :
    Continuous (fun p : ℝ × ℝ => lamNegAB γ (ouStep a_m a_p s p.1) (ouStep b_m b_p s p.2)) := by
  unfold lamNegAB
  have hu : Continuous (fun p : ℝ × ℝ => gaussInv (ouStep a_m a_p s p.1)) :=
    (continuous_gaussInv_ouStep ham0 ham1 hap0 hap1 s).comp continuous_fst
  have hv : Continuous (fun p : ℝ × ℝ => gaussInv (ouStep b_m b_p s p.2)) :=
    (continuous_gaussInv_ouStep hbm0 hbm1 hbp0 hbp1 s).comp continuous_snd
  have hpdf2 := (continuous_gaussPdf2_prod (-γ)).comp (hu.prodMk hv)
  have hden := (continuous_gaussPdf.comp hu).mul (continuous_gaussPdf.comp hv)
  exact hpdf2.div hden fun p => mul_ne_zero (gaussPdf_pos _).ne' (gaussPdf_pos _).ne'

lemma hasDerivAt_gaussLambda_neg_a (γ : ℝ) {a b : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1) :
    HasDerivAt (fun t => gaussLambda (-γ) t b) (lamNegA γ a b) a := by
  have h := hasDerivAt_gaussLambda_a (-γ) ha0 ha1 hb0 hb1
  refine h.congr_deriv ?_; unfold lamNegA; rw [neg_sq]; congr 2; ring

lemma hasDerivAt_gaussLambda_neg_b {γ : ℝ} (hγ : |γ| < 1) {a b : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1) :
    HasDerivAt (fun t => gaussLambda (-γ) a t) (lamNegB γ a b) b := by
  have h := hasDerivAt_gaussLambda_b (γ := -γ) (by rwa [abs_neg]) ha0 ha1 hb0 hb1
  refine h.congr_deriv ?_; unfold lamNegB; rw [neg_sq]; congr 2; ring

lemma hasDerivAt_lamNegA_a {γ : ℝ} (hγ : |γ| < 1) {a b : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1) :
    HasDerivAt (fun t => lamNegA γ t b) (lamNegAA γ a b) a := by
  have h := hasDerivAt_gaussLambda_aa (γ := -γ) (by rwa [abs_neg]) ha0 ha1 hb0 hb1
  have hfun : (fun t => lamNegA γ t b) =
      fun t => gaussCdf ((gaussInv b - -γ * gaussInv t) / Real.sqrt (1 - (-γ) ^ 2)) := by
    ext t; unfold lamNegA; rw [neg_sq]; congr 2; ring
  rw [hfun]; refine h.congr_deriv ?_; unfold lamNegAA; ring

lemma hasDerivAt_lamNegA_b {γ : ℝ} (hγ : |γ| < 1) {a b : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1) :
    HasDerivAt (fun t => lamNegA γ a t) (lamNegAB γ a b) b := by
  have h := hasDerivAt_gaussLambda_ab (γ := -γ) (by rwa [abs_neg]) ha0 ha1 hb0 hb1
  have hfun : (fun t => lamNegA γ a t) =
      fun t => gaussCdf ((gaussInv t - -γ * gaussInv a) / Real.sqrt (1 - (-γ) ^ 2)) := by
    ext t; unfold lamNegA; rw [neg_sq]; congr 2; ring
  rw [hfun]; exact h

/-! ## 3. 2D Gaussian Integration by Parts (Factored Cleanly) -/

private lemma integrable_one_add_abs_mul_gaussPdf2_x {γ : ℝ} (hγ : |γ| < 1) (y : ℝ) :
    Integrable (fun x : ℝ => (1 + |x|) * gaussPdf2 γ x y) volume := by
  have h0 := integrable_gaussPdf2_x hγ y
  have h1 : Integrable (fun x : ℝ => |x| * gaussPdf2 γ x y) volume := by
    set c : ℝ := 1 / (2 * (1 + |γ|))
    have hc : 0 < c := by dsimp [c]; have := abs_nonneg γ; positivity
    set C : ℝ := (1 / (2 * Real.pi * Real.sqrt (1 - γ ^ 2))) * Real.exp (-c * y ^ 2)
    refine ((integrable_abs_mul_exp_neg_mul_sq hc).const_mul C).mono'
      (continuous_abs.mul (continuous_gaussPdf2_x y)).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (gaussPdf2_pos hγ x y).le)]
    calc |x| * gaussPdf2 γ x y
        ≤ |x| * ((1 / (2 * Real.pi * Real.sqrt (1 - γ ^ 2))) *
            (Real.exp (-c * x ^ 2) * Real.exp (-c * y ^ 2))) :=
          mul_le_mul_of_nonneg_left (gaussPdf2_le_separable hγ x y) (abs_nonneg _)
      _ = C * (|x| * Real.exp (-c * x ^ 2)) := by dsimp [C]; ring
  exact (h0.add h1).congr (Eventually.of_forall fun x => by simp only [Pi.add_apply]; ring)

private lemma integrable_one_add_abs_mul_gaussPdf2_y {γ : ℝ} (hγ : |γ| < 1) (x : ℝ) :
    Integrable (fun y : ℝ => (1 + |y|) * gaussPdf2 γ x y) volume := by
  simpa only [gaussPdf2_symm γ x] using integrable_one_add_abs_mul_gaussPdf2_x hγ x

/-- 2D Gaussian IBP for the `x`-divergence piece `∂_x (u_x φ₂) * Λ_a(u, v)`. -/
private lemma ibp_2d_dx {γ a_m a_p b_m b_p s : ℝ} (hγ : |γ| < 1)
    (ham0 : 0 < a_m) (ham1 : a_m < 1) (hap0 : 0 < a_p) (hap1 : a_p < 1)
    (hbm0 : 0 < b_m) (hbm1 : b_m < 1) (hbp0 : 0 < b_p) (hbp1 : b_p < 1) :
    let u := ouStep a_m a_p s
    let ux := ouStepX a_m a_p s
    let uxx := ouStepXX a_m a_p s
    let v := ouStep b_m b_p s
    let dx_term : ℝ × ℝ → ℝ := fun p =>
      (uxx p.1 * gaussPdf2 γ p.1 p.2 + ux p.1 * (-((p.1 - γ * p.2) / (1 - γ ^ 2)) * gaussPdf2 γ p.1 p.2)) *
        lamNegA γ (u p.1) (v p.2)
    Integrable dx_term (volume.prod volume) ∧
    Integrable (fun p : ℝ × ℝ => lamNegAA γ (u p.1) (v p.2) * ux p.1 ^ 2 * gaussPdf2 γ p.1 p.2)
      (volume.prod volume) ∧
    ∫ p : ℝ × ℝ, dx_term p =
      - ∫ p : ℝ × ℝ, lamNegAA γ (u p.1) (v p.2) * ux p.1 ^ 2 * gaussPdf2 γ p.1 p.2 := by
  intro u ux uxx v dx_term
  have hs : 0 < 1 - γ ^ 2 := one_sub_sq_pos hγ
  set δ : ℝ := min (min (min a_m a_p) (min b_m b_p)) (min (min (1 - a_m) (1 - a_p)) (min (1 - b_m) (1 - b_p)))
  have hδ0 : 0 < δ := by dsimp [δ]; positivity
  have hδ1 : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (lt_of_le_of_lt (min_le_left _ _) (lt_of_le_of_lt (min_le_left _ _) ham1))
  have hu_mem : ∀ x, u x ∈ Icc δ (1 - δ) := fun x => by
    have h := ouStep_mem_Icc (a_m := a_m) (a_p := a_p) s x
    have h1 : δ ≤ min a_m a_p := (min_le_left _ _).trans (min_le_left _ _)
    have h3 : δ ≤ min (1 - a_m) (1 - a_p) := (min_le_right _ _).trans (min_le_left _ _)
    exact ⟨h1.trans h.1, h.2.trans (max_le (by linarith [min_le_left (1 - a_m) (1 - a_p)])
      (by linarith [min_le_right (1 - a_m) (1 - a_p)]))⟩
  have hv_mem : ∀ y, v y ∈ Icc δ (1 - δ) := fun y => by
    have h := ouStep_mem_Icc (a_m := b_m) (a_p := b_p) s y
    have h1 : δ ≤ min b_m b_p := (min_le_left _ _).trans (min_le_right _ _)
    have h3 : δ ≤ min (1 - b_m) (1 - b_p) := (min_le_right _ _).trans (min_le_right _ _)
    exact ⟨h1.trans h.1, h.2.trans (max_le (by linarith [min_le_left (1 - b_m) (1 - b_p)])
      (by linarith [min_le_right (1 - b_m) (1 - b_p)]))⟩
  set M_ux : ℝ := |a_p - a_m| * |ouKappa s|
  set M_H : ℝ := 1 / (2 * Real.pi * Real.sqrt (1 - γ ^ 2) * gaussPdf (gaussInv δ) ^ 2)
  have hMH_nn : 0 ≤ M_H := by dsimp [M_H]; positivity
  have hux_bd : ∀ x, |ux x| ≤ M_ux := fun x => by
    dsimp [ux, ouStepX, M_ux]; rw [abs_mul, abs_mul, abs_of_pos (gaussPdf_pos _)]
    exact mul_le_of_le_one_right (by positivity) (gaussPdf_le_one _)
  have huxx_bd : ∀ x, |uxx x| ≤ ouKappa s ^ 2 * M_ux * |x| := fun x => by
    dsimp [uxx, ouStepXX]; rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (sq_nonneg _)]
    nlinarith [hux_bd x, mul_nonneg (sq_nonneg (ouKappa s)) (abs_nonneg x)]
  have hAA_bd : ∀ x y, |lamNegAA γ (u x) (v y)| ≤ |γ| * M_H := fun x y => by
    have hb := (hess_bound_on_compact hγ hδ0 hδ1 (hu_mem x) (hv_mem y)).2
    unfold lamNegAA
    rw [mul_div_assoc, abs_mul, abs_of_nonneg (div_nonneg (gaussPdf2_pos (by rwa [abs_neg]) _ _).le (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_left hb (abs_nonneg γ)
  have hcont_ux := continuous_ouStepX a_m a_p s
  have hcont_uxx := continuous_ouStepXX a_m a_p s
  have hcont_lamA := continuous_lamNegA_ouStep (γ := γ) ham0 ham1 hap0 hap1 hbm0 hbm1 hbp0 hbp1 s
  have hcont_lamAA := continuous_lamNegAA_ouStep (γ := γ) ham0 ham1 hap0 hap1 hbm0 hbm1 hbp0 hbp1 s
  have hint_prod_lin : Integrable (fun p : ℝ × ℝ => (1 + |p.1| + |p.2|) * gaussPdf2 γ p.1 p.2)
      (volume.prod volume) :=
    (((integrable_gaussPdf2_prod hγ).add (integrable_abs_fst_mul_gaussPdf2 hγ)).add
      (integrable_abs_snd_mul_gaussPdf2 hγ)).congr (Eventually.of_forall fun p => by simp only [Pi.add_apply]; ring)
  have hint_dx : Integrable dx_term (volume.prod volume) := by
    set C1 : ℝ := (ouKappa s ^ 2 * M_ux + M_ux * (1 / (1 - γ ^ 2))) + M_ux * (|γ| / (1 - γ ^ 2))
    refine (hint_prod_lin.const_mul C1).mono' ?_ (Eventually.of_forall fun p => ?_)
    · dsimp [dx_term]
      have h1 := continuous_gaussPdf2_prod γ
      exact ((((hcont_uxx.comp continuous_fst).mul h1).add
        ((hcont_ux.comp continuous_fst).mul
          ((((continuous_fst.sub (continuous_const.mul continuous_snd)).div_const _).neg).mul h1))).mul
        hcont_lamA).aestronglyMeasurable
    · dsimp [dx_term]; rw [abs_mul]
      have hl1 : |lamNegA γ (u p.1) (v p.2)| ≤ 1 := by
        unfold lamNegA; rw [abs_of_pos (gaussCdf_pos _)]; exact (gaussCdf_lt_one _).le
      have hgp : 0 < gaussPdf2 γ p.1 p.2 := gaussPdf2_pos hγ p.1 p.2
      have hlin : |p.1 - γ * p.2| ≤ |p.1| + |γ| * |p.2| := by
        simpa [abs_mul] using abs_sub p.1 (γ * p.2)
      have hbr : |uxx p.1 * gaussPdf2 γ p.1 p.2 +
            ux p.1 * (-((p.1 - γ * p.2) / (1 - γ ^ 2)) * gaussPdf2 γ p.1 p.2)| ≤
          C1 * (1 + |p.1| + |p.2|) * gaussPdf2 γ p.1 p.2 := by
        have hstep : |uxx p.1| + |ux p.1| * (|p.1 - γ * p.2| / (1 - γ ^ 2)) ≤ C1 * (1 + |p.1| + |p.2|) := by
          have h4 := mul_le_mul (hux_bd p.1) (div_le_div_of_nonneg_right hlin hs.le)
            (by positivity) (by dsimp [M_ux]; positivity)
          have h1 : 0 ≤ ouKappa s ^ 2 * M_ux := by dsimp [M_ux]; positivity
          have h2 : 0 ≤ M_ux * (1 / (1 - γ ^ 2)) := by dsimp [M_ux]; positivity
          have h3 : 0 ≤ M_ux * (|γ| / (1 - γ ^ 2)) := by dsimp [M_ux]; positivity
          have hrew : M_ux * ((|p.1| + |γ| * |p.2|) / (1 - γ ^ 2)) =
              M_ux * (1 / (1 - γ ^ 2)) * |p.1| + M_ux * (|γ| / (1 - γ ^ 2)) * |p.2| := by ring
          dsimp [C1]; linarith [huxx_bd p.1, abs_nonneg p.1, abs_nonneg p.2,
            mul_nonneg h1 (abs_nonneg p.2), mul_nonneg h2 (abs_nonneg p.2), mul_nonneg h3 (abs_nonneg p.1)]
        calc _ ≤ |uxx p.1 * gaussPdf2 γ p.1 p.2| +
                |ux p.1 * (-((p.1 - γ * p.2) / (1 - γ ^ 2)) * gaussPdf2 γ p.1 p.2)| := abs_add_le _ _
          _ = (|uxx p.1| + |ux p.1| * (|p.1 - γ * p.2| / (1 - γ ^ 2))) * gaussPdf2 γ p.1 p.2 := by
              rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_div, abs_of_pos hgp, abs_of_pos hs]; ring
          _ ≤ C1 * (1 + |p.1| + |p.2|) * gaussPdf2 γ p.1 p.2 := mul_le_mul_of_nonneg_right hstep hgp.le
      calc _ ≤ _ * 1 := mul_le_mul_of_nonneg_left hl1 (abs_nonneg _)
        _ = _ := mul_one _
        _ ≤ C1 * (1 + |p.1| + |p.2|) * gaussPdf2 γ p.1 p.2 := hbr
        _ = C1 * ((1 + |p.1| + |p.2|) * gaussPdf2 γ p.1 p.2) := by ring
  have hint_rhs1 : Integrable (fun p : ℝ × ℝ => lamNegAA γ (u p.1) (v p.2) * ux p.1 ^ 2 * gaussPdf2 γ p.1 p.2)
      (volume.prod volume) := by
    refine ((integrable_gaussPdf2_prod hγ).const_mul (|γ| * M_H * M_ux ^ 2)).mono'
      ((hcont_lamAA.mul ((hcont_ux.comp continuous_fst).pow 2)).mul (continuous_gaussPdf2_prod γ)).aestronglyMeasurable
      (Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (ux p.1)), abs_of_pos (gaussPdf2_pos hγ p.1 p.2)]
    have h2 : ux p.1 ^ 2 ≤ M_ux ^ 2 := by
      have := hux_bd p.1; nlinarith [sq_abs (ux p.1), abs_nonneg (ux p.1)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (hAA_bd p.1 p.2) h2 (sq_nonneg _) (by positivity))
      (gaussPdf2_pos hγ p.1 p.2).le
  refine ⟨hint_dx, hint_rhs1, ?_⟩
  rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
    integral_prod_symm _ hint_dx, integral_prod_symm _ hint_rhs1, ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  have hibp := integral_mul_deriv_eq_neg_deriv_mul_real
    (F := fun x => ux x * gaussPdf2 γ x y)
    (F' := fun x => uxx x * gaussPdf2 γ x y + ux x * (-((x - γ * y) / (1 - γ ^ 2)) * gaussPdf2 γ x y))
    (G := fun x => lamNegA γ (u x) (v y))
    (G' := fun x => lamNegAA γ (u x) (v y) * ux x)
    (by
      have hc2 := continuous_gaussPdf2_x (γ := γ) y
      exact (hcont_uxx.mul hc2).add (hcont_ux.mul
        ((((continuous_id.sub continuous_const).div_const _).neg).mul hc2)))
    ((hcont_lamAA.comp (continuous_id.prodMk continuous_const)).mul hcont_ux)
    (fun x => (hasDerivAt_ouStepX_x a_m a_p s x).mul (hasDerivAt_gaussPdf2_x hγ x y))
    (fun x => (hasDerivAt_lamNegA_a hγ (ouStep_mem_Ioo ham0 ham1 hap0 hap1 s x).1
      (ouStep_mem_Ioo ham0 ham1 hap0 hap1 s x).2 (ouStep_mem_Ioo hbm0 hbm1 hbp0 hbp1 s y).1
      (ouStep_mem_Ioo hbm0 hbm1 hbp0 hbp1 s y).2).comp x (hasDerivAt_ouStep_x a_m a_p s x))
    (by
      set Cy : ℝ := ouKappa s ^ 2 * M_ux + M_ux * ((1 + |γ| * |y|) / (1 - γ ^ 2))
      refine ((integrable_one_add_abs_mul_gaussPdf2_x hγ y).const_mul Cy).mono' ?_
        (Eventually.of_forall fun x => ?_)
      · have hc2 := continuous_gaussPdf2_x (γ := γ) y
        exact (((hcont_uxx.mul hc2).add (hcont_ux.mul
          ((((continuous_id.sub continuous_const).div_const _).neg).mul hc2))).mul
          (hcont_lamA.comp (continuous_id.prodMk continuous_const))).aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_mul]
        have hl1 : |lamNegA γ (u x) (v y)| ≤ 1 := by
          unfold lamNegA; rw [abs_of_pos (gaussCdf_pos _)]; exact (gaussCdf_lt_one _).le
        have hgp : 0 < gaussPdf2 γ x y := gaussPdf2_pos hγ x y
        have hlin : |x - γ * y| ≤ |x| + |γ| * |y| := by simpa [abs_mul] using abs_sub x (γ * y)
        have hstep : |uxx x| + |ux x| * (|x - γ * y| / (1 - γ ^ 2)) ≤ Cy * (1 + |x|) := by
          have h4 := mul_le_mul (hux_bd x) (div_le_div_of_nonneg_right hlin hs.le)
            (by positivity) (by dsimp [M_ux]; positivity)
          have h1 : 0 ≤ ouKappa s ^ 2 * M_ux := by dsimp [M_ux]; positivity
          have h2 : 0 ≤ M_ux / (1 - γ ^ 2) := by dsimp [M_ux]; positivity
          have h3 : 0 ≤ M_ux * (|γ| * |y| / (1 - γ ^ 2)) := by dsimp [M_ux]; positivity
          have hr1 : M_ux * ((|x| + |γ| * |y|) / (1 - γ ^ 2)) =
              (M_ux / (1 - γ ^ 2)) * |x| + M_ux * (|γ| * |y| / (1 - γ ^ 2)) := by ring
          have hr2 : M_ux * ((1 + |γ| * |y|) / (1 - γ ^ 2)) =
              M_ux / (1 - γ ^ 2) + M_ux * (|γ| * |y| / (1 - γ ^ 2)) := by ring
          dsimp [Cy]; rw [hr2]; linarith [huxx_bd x, hr1, mul_nonneg h3 (abs_nonneg x)]
        calc _ ≤ _ * 1 := mul_le_mul_of_nonneg_left hl1 (abs_nonneg _)
          _ = _ := mul_one _
          _ ≤ |uxx x * gaussPdf2 γ x y| +
              |ux x * (-((x - γ * y) / (1 - γ ^ 2)) * gaussPdf2 γ x y)| := abs_add_le _ _
          _ = (|uxx x| + |ux x| * (|x - γ * y| / (1 - γ ^ 2))) * gaussPdf2 γ x y := by
              rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_div, abs_of_pos hgp, abs_of_pos hs]; ring
          _ ≤ Cy * (1 + |x|) * gaussPdf2 γ x y := mul_le_mul_of_nonneg_right hstep hgp.le
          _ = Cy * ((1 + |x|) * gaussPdf2 γ x y) := by ring)
    (by
      refine ((integrable_gaussPdf2_x hγ y).const_mul (|γ| * M_H * M_ux ^ 2)).mono'
        (((hcont_ux.mul (continuous_gaussPdf2_x y)).mul
          ((hcont_lamAA.comp (continuous_id.prodMk continuous_const)).mul hcont_ux)).aestronglyMeasurable)
        (Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos (gaussPdf2_pos hγ x y)]
      have hrew : |ux x| * gaussPdf2 γ x y * (|lamNegAA γ (u x) (v y)| * |ux x|) =
          |lamNegAA γ (u x) (v y)| * |ux x| ^ 2 * gaussPdf2 γ x y := by ring
      rw [hrew]
      have h4 : |ux x| ^ 2 ≤ M_ux ^ 2 := by nlinarith [hux_bd x, abs_nonneg (ux x)]
      exact mul_le_mul_of_nonneg_right (mul_le_mul (hAA_bd x y) h4 (sq_nonneg _) (by positivity))
        (gaussPdf2_pos hγ x y).le)
    (by
      refine squeeze_zero_norm (fun x => ?_)
        (by simpa [mul_zero] using (tendsto_gaussPdf2_x_atBot hγ y).const_mul M_ux)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (gaussPdf2_pos hγ x y)]
      have hl1 : |lamNegA γ (u x) (v y)| ≤ 1 := by
        unfold lamNegA; rw [abs_of_pos (gaussCdf_pos _)]; exact (gaussCdf_lt_one _).le
      exact le_trans (mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (gaussPdf2_pos hγ x y).le) hl1)
        (mul_le_mul_of_nonneg_right (hux_bd x) (gaussPdf2_pos hγ x y).le))
    (by
      refine squeeze_zero_norm (fun x => ?_)
        (by simpa [mul_zero] using (tendsto_gaussPdf2_x_atTop hγ y).const_mul M_ux)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (gaussPdf2_pos hγ x y)]
      have hl1 : |lamNegA γ (u x) (v y)| ≤ 1 := by
        unfold lamNegA; rw [abs_of_pos (gaussCdf_pos _)]; exact (gaussCdf_lt_one _).le
      exact le_trans (mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (gaussPdf2_pos hγ x y).le) hl1)
        (mul_le_mul_of_nonneg_right (hux_bd x) (gaussPdf2_pos hγ x y).le))
  dsimp [dx_term]
  rw [hibp]; congr 1; refine integral_congr_ae (Eventually.of_forall fun x => by ring)

/-- 2D Gaussian IBP for the `y`-divergence piece `γ u_x ∂_y φ₂ * Λ_a(u, v)`. -/
private lemma ibp_2d_dy {γ a_m a_p b_m b_p s : ℝ} (hγ : |γ| < 1)
    (ham0 : 0 < a_m) (ham1 : a_m < 1) (hap0 : 0 < a_p) (hap1 : a_p < 1)
    (hbm0 : 0 < b_m) (hbm1 : b_m < 1) (hbp0 : 0 < b_p) (hbp1 : b_p < 1) :
    let u := ouStep a_m a_p s
    let ux := ouStepX a_m a_p s
    let v := ouStep b_m b_p s
    let vy := ouStepX b_m b_p s
    let dy_term : ℝ × ℝ → ℝ := fun p =>
      γ * (ux p.1 * (-((p.2 - γ * p.1) / (1 - γ ^ 2)) * gaussPdf2 γ p.1 p.2)) *
        lamNegA γ (u p.1) (v p.2)
    Integrable dy_term (volume.prod volume) ∧
    Integrable (fun p : ℝ × ℝ => γ * lamNegAB γ (u p.1) (v p.2) * ux p.1 * vy p.2 * gaussPdf2 γ p.1 p.2)
      (volume.prod volume) ∧
    ∫ p : ℝ × ℝ, dy_term p =
      - ∫ p : ℝ × ℝ, γ * lamNegAB γ (u p.1) (v p.2) * ux p.1 * vy p.2 * gaussPdf2 γ p.1 p.2 := by
  intro u ux v vy dy_term
  have hs : 0 < 1 - γ ^ 2 := one_sub_sq_pos hγ
  set δ : ℝ := min (min (min a_m a_p) (min b_m b_p)) (min (min (1 - a_m) (1 - a_p)) (min (1 - b_m) (1 - b_p)))
  have hδ0 : 0 < δ := by dsimp [δ]; positivity
  have hδ1 : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (lt_of_le_of_lt (min_le_left _ _) (lt_of_le_of_lt (min_le_left _ _) ham1))
  have hu_mem : ∀ x, u x ∈ Icc δ (1 - δ) := fun x => by
    have h := ouStep_mem_Icc (a_m := a_m) (a_p := a_p) s x
    have h1 : δ ≤ min a_m a_p := (min_le_left _ _).trans (min_le_left _ _)
    have h3 : δ ≤ min (1 - a_m) (1 - a_p) := (min_le_right _ _).trans (min_le_left _ _)
    exact ⟨h1.trans h.1, h.2.trans (max_le (by linarith [min_le_left (1 - a_m) (1 - a_p)])
      (by linarith [min_le_right (1 - a_m) (1 - a_p)]))⟩
  have hv_mem : ∀ y, v y ∈ Icc δ (1 - δ) := fun y => by
    have h := ouStep_mem_Icc (a_m := b_m) (a_p := b_p) s y
    have h1 : δ ≤ min b_m b_p := (min_le_left _ _).trans (min_le_right _ _)
    have h3 : δ ≤ min (1 - b_m) (1 - b_p) := (min_le_right _ _).trans (min_le_right _ _)
    exact ⟨h1.trans h.1, h.2.trans (max_le (by linarith [min_le_left (1 - b_m) (1 - b_p)])
      (by linarith [min_le_right (1 - b_m) (1 - b_p)]))⟩
  set M_ux : ℝ := |a_p - a_m| * |ouKappa s|
  set M_vy : ℝ := |b_p - b_m| * |ouKappa s|
  set M_H : ℝ := 1 / (2 * Real.pi * Real.sqrt (1 - γ ^ 2) * gaussPdf (gaussInv δ) ^ 2)
  have hMH_nn : 0 ≤ M_H := by dsimp [M_H]; positivity
  have hux_bd : ∀ x, |ux x| ≤ M_ux := fun x => by
    dsimp [ux, ouStepX, M_ux]; rw [abs_mul, abs_mul, abs_of_pos (gaussPdf_pos _)]
    exact mul_le_of_le_one_right (by positivity) (gaussPdf_le_one _)
  have hvy_bd : ∀ y, |vy y| ≤ M_vy := fun y => by
    dsimp [vy, ouStepX, M_vy]; rw [abs_mul, abs_mul, abs_of_pos (gaussPdf_pos _)]
    exact mul_le_of_le_one_right (by positivity) (gaussPdf_le_one _)
  have hAB_bd : ∀ x y, |lamNegAB γ (u x) (v y)| ≤ M_H := fun x y => by
    have hb := (hess_bound_on_compact hγ hδ0 hδ1 (hu_mem x) (hv_mem y)).1
    unfold lamNegAB
    rw [abs_of_nonneg (div_nonneg (gaussPdf2_pos (by rwa [abs_neg]) _ _).le
      (mul_nonneg (gaussPdf_pos _).le (gaussPdf_pos _).le))]
    exact hb
  have hcont_ux := continuous_ouStepX a_m a_p s
  have hcont_vy := continuous_ouStepX b_m b_p s
  have hcont_lamA := continuous_lamNegA_ouStep (γ := γ) ham0 ham1 hap0 hap1 hbm0 hbm1 hbp0 hbp1 s
  have hcont_lamAB := continuous_lamNegAB_ouStep (γ := γ) ham0 ham1 hap0 hap1 hbm0 hbm1 hbp0 hbp1 s
  have hint_prod_lin : Integrable (fun p : ℝ × ℝ => (1 + |p.1| + |p.2|) * gaussPdf2 γ p.1 p.2)
      (volume.prod volume) :=
    (((integrable_gaussPdf2_prod hγ).add (integrable_abs_fst_mul_gaussPdf2 hγ)).add
      (integrable_abs_snd_mul_gaussPdf2 hγ)).congr (Eventually.of_forall fun p => by simp only [Pi.add_apply]; ring)
  have hint_dy : Integrable dy_term (volume.prod volume) := by
    set C2 : ℝ := |γ| * M_ux * (1 / (1 - γ ^ 2)) + |γ| * M_ux * (|γ| / (1 - γ ^ 2))
    refine (hint_prod_lin.const_mul C2).mono' ?_ (Eventually.of_forall fun p => ?_)
    · dsimp [dy_term]
      have h1 := continuous_gaussPdf2_prod γ
      exact ((continuous_const.mul ((hcont_ux.comp continuous_fst).mul
        ((((continuous_snd.sub (continuous_const.mul continuous_fst)).div_const _).neg).mul h1))).mul
        hcont_lamA).aestronglyMeasurable
    · dsimp [dy_term]
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_neg, abs_div,
        abs_of_pos hs, abs_of_pos (gaussPdf2_pos hγ p.1 p.2)]
      have hl1 : |lamNegA γ (u p.1) (v p.2)| ≤ 1 := by
        unfold lamNegA; rw [abs_of_pos (gaussCdf_pos _)]; exact (gaussCdf_lt_one _).le
      have hgp : 0 < gaussPdf2 γ p.1 p.2 := gaussPdf2_pos hγ p.1 p.2
      have hlin : |p.2 - γ * p.1| ≤ |p.2| + |γ| * |p.1| := by simpa [abs_mul] using abs_sub p.2 (γ * p.1)
      have h1 := mul_le_mul (hux_bd p.1) (div_le_div_of_nonneg_right hlin hs.le)
        (by positivity) (by dsimp [M_ux]; positivity)
      have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (abs_nonneg γ)) hgp.le
      have hC2 : |γ| * M_ux * ((|p.2| + |γ| * |p.1|) / (1 - γ ^ 2)) ≤ C2 * (1 + |p.1| + |p.2|) := by
        have ha : 0 ≤ |γ| * M_ux * (1 / (1 - γ ^ 2)) := by dsimp [M_ux]; positivity
        have hb : 0 ≤ |γ| * M_ux * (|γ| / (1 - γ ^ 2)) := by dsimp [M_ux]; positivity
        have hrew : |γ| * M_ux * ((|p.2| + |γ| * |p.1|) / (1 - γ ^ 2)) =
            |γ| * M_ux * (1 / (1 - γ ^ 2)) * |p.2| + |γ| * M_ux * (|γ| / (1 - γ ^ 2)) * |p.1| := by ring
        dsimp [C2]; rw [hrew]; nlinarith [abs_nonneg p.1, abs_nonneg p.2]
      calc _ ≤ |γ| * (|ux p.1| * (|p.2 - γ * p.1| / (1 - γ ^ 2) * gaussPdf2 γ p.1 p.2)) :=
            mul_le_of_le_one_right (by positivity) hl1
        _ ≤ |γ| * M_ux * ((|p.2| + |γ| * |p.1|) / (1 - γ ^ 2)) * gaussPdf2 γ p.1 p.2 := by linarith
        _ ≤ C2 * (1 + |p.1| + |p.2|) * gaussPdf2 γ p.1 p.2 := mul_le_mul_of_nonneg_right hC2 hgp.le
        _ = C2 * ((1 + |p.1| + |p.2|) * gaussPdf2 γ p.1 p.2) := by ring
  have hint_rhs2 : Integrable (fun p : ℝ × ℝ => γ * lamNegAB γ (u p.1) (v p.2) * ux p.1 * vy p.2 * gaussPdf2 γ p.1 p.2)
      (volume.prod volume) := by
    refine ((integrable_gaussPdf2_prod hγ).const_mul (|γ| * M_H * M_ux * M_vy)).mono'
      ((((continuous_const.mul hcont_lamAB).mul (hcont_ux.comp continuous_fst)).mul
        (hcont_vy.comp continuous_snd)).mul (continuous_gaussPdf2_prod γ)).aestronglyMeasurable
      (Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (gaussPdf2_pos hγ p.1 p.2)]
    have ha := mul_le_mul_of_nonneg_left (hAB_bd p.1 p.2) (abs_nonneg γ)
    have hb := mul_le_mul ha (hux_bd p.1) (abs_nonneg _) (by positivity)
    have hc := mul_le_mul hb (hvy_bd p.2) (abs_nonneg _) (by dsimp [M_ux]; positivity)
    exact mul_le_mul_of_nonneg_right hc (gaussPdf2_pos hγ p.1 p.2).le
  refine ⟨hint_dy, hint_rhs2, ?_⟩
  rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
    integral_prod _ hint_dy, integral_prod _ hint_rhs2, ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have hibp := integral_mul_deriv_eq_neg_deriv_mul_real
    (F := fun y => γ * ux x * gaussPdf2 γ x y)
    (F' := fun y => γ * ux x * (-((y - γ * x) / (1 - γ ^ 2)) * gaussPdf2 γ x y))
    (G := fun y => lamNegA γ (u x) (v y))
    (G' := fun y => lamNegAB γ (u x) (v y) * vy y)
    (continuous_const.mul ((((continuous_id.sub continuous_const).div_const _).neg).mul
      (continuous_gaussPdf2_y (γ := γ) x)))
    ((hcont_lamAB.comp (continuous_const.prodMk continuous_id)).mul hcont_vy)
    (fun y => ((hasDerivAt_gaussPdf2_y hγ x y).const_mul (γ * ux x)).congr_deriv (by ring))
    (fun y => (hasDerivAt_lamNegA_b hγ (ouStep_mem_Ioo ham0 ham1 hap0 hap1 s x).1
      (ouStep_mem_Ioo ham0 ham1 hap0 hap1 s x).2 (ouStep_mem_Ioo hbm0 hbm1 hbp0 hbp1 s y).1
      (ouStep_mem_Ioo hbm0 hbm1 hbp0 hbp1 s y).2).comp y (hasDerivAt_ouStep_x b_m b_p s y))
    (by
      set Cx : ℝ := |γ| * M_ux * ((1 + |γ| * |x|) / (1 - γ ^ 2))
      refine ((integrable_one_add_abs_mul_gaussPdf2_y hγ x).const_mul Cx).mono'
        (((continuous_const.mul ((((continuous_id.sub continuous_const).div_const _).neg).mul
          (continuous_gaussPdf2_y (γ := γ) x))).mul
          (hcont_lamA.comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable)
        (Eventually.of_forall fun y => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul, abs_neg, abs_div,
        abs_of_pos hs, abs_of_pos (gaussPdf2_pos hγ x y)]
      have hl1 : |lamNegA γ (u x) (v y)| ≤ 1 := by
        unfold lamNegA; rw [abs_of_pos (gaussCdf_pos _)]; exact (gaussCdf_lt_one _).le
      have hgp : 0 < gaussPdf2 γ x y := gaussPdf2_pos hγ x y
      have hlin : |y - γ * x| ≤ |y| + |γ| * |x| := by simpa [abs_mul] using abs_sub y (γ * x)
      have ha := mul_le_mul (hux_bd x) (div_le_div_of_nonneg_right hlin hs.le)
        (by positivity) (by dsimp [M_ux]; positivity)
      have hb := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha (abs_nonneg γ)) hgp.le
      have h2 : |γ| * M_ux * ((|y| + |γ| * |x|) / (1 - γ ^ 2)) ≤ Cx * (1 + |y|) := by
        have h1 : 0 ≤ |γ| * M_ux / (1 - γ ^ 2) := by dsimp [M_ux]; positivity
        have h3 : 0 ≤ |γ| * M_ux * (|γ| * |x| / (1 - γ ^ 2)) := by dsimp [M_ux]; positivity
        have hr1 : |γ| * M_ux * ((|y| + |γ| * |x|) / (1 - γ ^ 2)) =
            (|γ| * M_ux / (1 - γ ^ 2)) * |y| + |γ| * M_ux * (|γ| * |x| / (1 - γ ^ 2)) := by ring
        have hr2 : |γ| * M_ux * ((1 + |γ| * |x|) / (1 - γ ^ 2)) =
            |γ| * M_ux / (1 - γ ^ 2) + |γ| * M_ux * (|γ| * |x| / (1 - γ ^ 2)) := by ring
        dsimp [Cx]; rw [hr1, hr2]; nlinarith [abs_nonneg y]
      calc _ ≤ |γ| * |ux x| * (|y - γ * x| / (1 - γ ^ 2) * gaussPdf2 γ x y) :=
            mul_le_of_le_one_right (by positivity) hl1
        _ ≤ |γ| * M_ux * ((|y| + |γ| * |x|) / (1 - γ ^ 2)) * gaussPdf2 γ x y := by linarith
        _ ≤ Cx * (1 + |y|) * gaussPdf2 γ x y := mul_le_mul_of_nonneg_right h2 hgp.le
        _ = Cx * ((1 + |y|) * gaussPdf2 γ x y) := by ring)
    (by
      refine ((integrable_gaussPdf2_y hγ x).const_mul (|γ| * M_H * M_ux * M_vy)).mono'
        (((continuous_const.mul (continuous_gaussPdf2_y x)).mul
          ((hcont_lamAB.comp (continuous_const.prodMk continuous_id)).mul hcont_vy)).aestronglyMeasurable)
        (Eventually.of_forall fun y => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (gaussPdf2_pos hγ x y)]
      have hrew : |γ| * |ux x| * gaussPdf2 γ x y * (|lamNegAB γ (u x) (v y)| * |vy y|) =
          (|γ| * |lamNegAB γ (u x) (v y)| * |ux x| * |vy y|) * gaussPdf2 γ x y := by ring
      rw [hrew]
      have ha := mul_le_mul_of_nonneg_left (hAB_bd x y) (abs_nonneg γ)
      have hb := mul_le_mul ha (hux_bd x) (abs_nonneg _) (by positivity)
      have hc := mul_le_mul hb (hvy_bd y) (abs_nonneg _) (by dsimp [M_ux]; positivity)
      exact mul_le_mul_of_nonneg_right hc (gaussPdf2_pos hγ x y).le)
    (by
      refine squeeze_zero_norm (fun y => ?_)
        (by simpa [mul_zero] using (tendsto_gaussPdf2_y_atBot hγ x).const_mul (|γ| * M_ux))
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos (gaussPdf2_pos hγ x y)]
      have hl1 : |lamNegA γ (u x) (v y)| ≤ 1 := by
        unfold lamNegA; rw [abs_of_pos (gaussCdf_pos _)]; exact (gaussCdf_lt_one _).le
      exact le_trans (mul_le_of_le_one_right
          (mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (gaussPdf2_pos hγ x y).le) hl1)
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hux_bd x) (abs_nonneg γ))
          (gaussPdf2_pos hγ x y).le))
    (by
      refine squeeze_zero_norm (fun y => ?_)
        (by simpa [mul_zero] using (tendsto_gaussPdf2_y_atTop hγ x).const_mul (|γ| * M_ux))
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos (gaussPdf2_pos hγ x y)]
      have hl1 : |lamNegA γ (u x) (v y)| ≤ 1 := by
        unfold lamNegA; rw [abs_of_pos (gaussCdf_pos _)]; exact (gaussCdf_lt_one _).le
      exact le_trans (mul_le_of_le_one_right
          (mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (gaussPdf2_pos hγ x y).le) hl1)
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hux_bd x) (abs_nonneg γ))
          (gaussPdf2_pos hγ x y).le))
  dsimp only
  have hdy_eq : (fun y => dy_term (x, y)) =
      fun y => γ * ux x * (-((y - γ * x) / (1 - γ ^ 2)) * gaussPdf2 γ x y) *
        lamNegA γ (u x) (v y) := funext fun y => by dsimp [dy_term]; ring
  rw [hdy_eq, hibp]; congr 1; refine integral_congr_ae (Eventually.of_forall fun y => by ring)

/-- **2D Gaussian Integration by Parts** for the first coordinate (`u_x` depends only on `x`):
`∫_{ℝ²} (u_{xx} - x u_x) * Λ_a(u, v) * φ₂(x, y; γ) = - ∫_{ℝ²} (Λ_{aa} u_x² + γ Λ_{ab} u_x v_y) * φ₂(x, y; γ)`. -/
theorem ibp_2d_first {γ a_m a_p b_m b_p s : ℝ} (hγ : |γ| < 1)
    (ham0 : 0 < a_m) (ham1 : a_m < 1) (hap0 : 0 < a_p) (hap1 : a_p < 1)
    (hbm0 : 0 < b_m) (hbm1 : b_m < 1) (hbp0 : 0 < b_p) (hbp1 : b_p < 1) :
    let u := ouStep a_m a_p s
    let ux := ouStepX a_m a_p s
    let uxx := ouStepXX a_m a_p s
    let v := ouStep b_m b_p s
    let vy := ouStepX b_m b_p s
    ∫ p : ℝ × ℝ, (uxx p.1 - p.1 * ux p.1) * lamNegA γ (u p.1) (v p.2) * gaussPdf2 γ p.1 p.2 =
      - ∫ p : ℝ × ℝ, (lamNegAA γ (u p.1) (v p.2) * ux p.1 ^ 2 +
                      γ * lamNegAB γ (u p.1) (v p.2) * ux p.1 * vy p.2) * gaussPdf2 γ p.1 p.2 := by
  intro u ux uxx v vy
  have hs : 0 < 1 - γ ^ 2 := one_sub_sq_pos hγ
  obtain ⟨hint_dx, hint_rhs1, hI1⟩ := ibp_2d_dx (γ := γ) (a_m := a_m) (a_p := a_p) (b_m := b_m) (b_p := b_p) (s := s)
    hγ ham0 ham1 hap0 hap1 hbm0 hbm1 hbp0 hbp1
  obtain ⟨hint_dy, hint_rhs2, hI2⟩ := ibp_2d_dy (γ := γ) (a_m := a_m) (a_p := a_p) (b_m := b_m) (b_p := b_p) (s := s)
    hγ ham0 ham1 hap0 hap1 hbm0 hbm1 hbp0 hbp1
  have hsplit : (fun p : ℝ × ℝ => (uxx p.1 - p.1 * ux p.1) * lamNegA γ (u p.1) (v p.2) * gaussPdf2 γ p.1 p.2) =
      fun p => ((uxx p.1 * gaussPdf2 γ p.1 p.2 + ux p.1 * (-((p.1 - γ * p.2) / (1 - γ ^ 2)) * gaussPdf2 γ p.1 p.2)) *
        lamNegA γ (u p.1) (v p.2)) +
      (γ * (ux p.1 * (-((p.2 - γ * p.1) / (1 - γ ^ 2)) * gaussPdf2 γ p.1 p.2)) *
        lamNegA γ (u p.1) (v p.2)) := by
    ext p; field_simp [hs.ne']; ring
  have hrhs_eq : (fun p : ℝ × ℝ => (lamNegAA γ (u p.1) (v p.2) * ux p.1 ^ 2 +
        γ * lamNegAB γ (u p.1) (v p.2) * ux p.1 * vy p.2) * gaussPdf2 γ p.1 p.2) =
      fun p => lamNegAA γ (u p.1) (v p.2) * ux p.1 ^ 2 * gaussPdf2 γ p.1 p.2 +
        γ * lamNegAB γ (u p.1) (v p.2) * ux p.1 * vy p.2 * gaussPdf2 γ p.1 p.2 := funext fun p => by ring
  rw [hsplit, hrhs_eq, show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
    integral_add hint_dx hint_dy, integral_add hint_rhs1 hint_rhs2]
  dsimp only [u, ux, uxx, v, vy] at hI1 hI2 ⊢
  rw [show (volume.prod volume : Measure (ℝ × ℝ)) = volume from rfl, hI1, hI2]; ring

/-- Helper: coordinate swap preserves product integral of integrable functions on `ℝ × ℝ`. -/
lemma integral_swap_prod {f : ℝ × ℝ → ℝ} (hf : Integrable f (volume.prod volume)) :
    ∫ p : ℝ × ℝ, f (p.2, p.1) = ∫ p : ℝ × ℝ, f p := by
  have hf_swap : Integrable (fun p : ℝ × ℝ => f (p.2, p.1)) (volume.prod volume) := hf.swap
  rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
    integral_prod _ hf_swap, integral_prod _ hf]
  exact (integral_integral_swap (f := fun x y => f (x, y)) hf).symm

/-- Symmetric 2D Gaussian IBP for the second coordinate (`v_y` depends only on `y`). -/
theorem ibp_2d_second {γ a_m a_p b_m b_p s : ℝ} (hγ : |γ| < 1)
    (ham0 : 0 < a_m) (ham1 : a_m < 1) (hap0 : 0 < a_p) (hap1 : a_p < 1)
    (hbm0 : 0 < b_m) (hbm1 : b_m < 1) (hbp0 : 0 < b_p) (hbp1 : b_p < 1) :
    let u := ouStep a_m a_p s
    let ux := ouStepX a_m a_p s
    let v := ouStep b_m b_p s
    let vy := ouStepX b_m b_p s
    let vyy := ouStepXX b_m b_p s
    ∫ p : ℝ × ℝ, (vyy p.2 - p.2 * vy p.2) * lamNegB γ (u p.1) (v p.2) * gaussPdf2 γ p.1 p.2 =
      - ∫ p : ℝ × ℝ, (lamNegBB γ (u p.1) (v p.2) * vy p.2 ^ 2 +
                      γ * lamNegAB γ (u p.1) (v p.2) * ux p.1 * vy p.2) * gaussPdf2 γ p.1 p.2 := by
  intro u ux v vy vyy
  have hs : 0 < 1 - γ ^ 2 := one_sub_sq_pos hγ
  have hswap := ibp_2d_first (γ := γ) (a_m := b_m) (a_p := b_p) (b_m := a_m) (b_p := a_p) (s := s)
    hγ hbm0 hbm1 hbp0 hbp1 ham0 ham1 hap0 hap1
  obtain ⟨hdx, hr1, _⟩ := ibp_2d_dx (γ := γ) (a_m := b_m) (a_p := b_p) (b_m := a_m) (b_p := a_p) (s := s)
    hγ hbm0 hbm1 hbp0 hbp1 ham0 ham1 hap0 hap1
  obtain ⟨hdy, hr2, _⟩ := ibp_2d_dy (γ := γ) (a_m := b_m) (a_p := b_p) (b_m := a_m) (b_p := a_p) (s := s)
    hγ hbm0 hbm1 hbp0 hbp1 ham0 ham1 hap0 hap1
  have hintL : Integrable (fun p : ℝ × ℝ =>
      (vyy p.1 - p.1 * vy p.1) * lamNegA γ (v p.1) (u p.2) * gaussPdf2 γ p.1 p.2) (volume.prod volume) :=
    (hdx.add hdy).congr (Eventually.of_forall fun p => by dsimp [u, v, vy, vyy]; field_simp [hs.ne']; ring)
  have hintR : Integrable (fun p : ℝ × ℝ =>
      (lamNegAA γ (v p.1) (u p.2) * vy p.1 ^ 2 +
        γ * lamNegAB γ (v p.1) (u p.2) * vy p.1 * ux p.2) * gaussPdf2 γ p.1 p.2) (volume.prod volume) :=
    (hr1.add hr2).congr (Eventually.of_forall fun p => by dsimp [u, ux, v, vy]; ring)
  have hL : ∫ p : ℝ × ℝ, (vyy p.2 - p.2 * vy p.2) * lamNegB γ (u p.1) (v p.2) * gaussPdf2 γ p.1 p.2 =
      ∫ p : ℝ × ℝ, (vyy p.1 - p.1 * vy p.1) * lamNegA γ (v p.1) (u p.2) * gaussPdf2 γ p.1 p.2 := by
    rw [← integral_swap_prod hintL]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    dsimp only [lamNegB, lamNegA]; rw [gaussPdf2_symm γ p.1 p.2]
  have hR : ∫ p : ℝ × ℝ, (lamNegBB γ (u p.1) (v p.2) * vy p.2 ^ 2 +
        γ * lamNegAB γ (u p.1) (v p.2) * ux p.1 * vy p.2) * gaussPdf2 γ p.1 p.2 =
      ∫ p : ℝ × ℝ, (lamNegAA γ (v p.1) (u p.2) * vy p.1 ^ 2 +
        γ * lamNegAB γ (v p.1) (u p.2) * vy p.1 * ux p.2) * gaussPdf2 γ p.1 p.2 := by
    rw [← integral_swap_prod hintR]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    dsimp only [lamNegBB, lamNegAA, lamNegAB]
    rw [gaussPdf2_symm (-γ) (gaussInv (u p.1)) (gaussInv (v p.2)),
      gaussPdf2_symm γ p.1 p.2, mul_comm (gaussPdf (gaussInv (u p.1)))]
    ring
  rw [hL, hR]; exact hswap

end YuQ9.Ell
