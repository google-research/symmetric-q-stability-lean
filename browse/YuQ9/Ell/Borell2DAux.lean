/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.Prod
import YuQ9.Ell.Borell2DGauss1D
import YuQ9.Ell.Defs

/-!
# `YuQ9.Ell.Borell2DAux`: 2D Gaussian Density, Plackett's Identity, Sheppard's Formula, and `gaussLambda`

Core 2D Gaussian analytic foundation for `YuQ9.Ell.Borell2D` (Lemma 6.3) and
`YuQ9.Ell.Hessian` (Lemma 6.2):

1. **2D Gaussian Density `gaussPdf2` & Orthant Probability `gaussOrthant`**:
   - Conditional factorization `gaussPdf2 γ x y = gaussPdf x * (1 / √(1 - γ²)) * gaussPdf ((y - γ x) / √(1 - γ²))`.
   - Product-integral representation, symmetry `(x, y) ↔ (y, x)`, complement symmetry `(-x, -y)`,
     correlation reflection `-γ`, strict bounds `max 0 (Φ(x) + Φ(y) - 1) < gaussOrthant γ x y < min (Φ(x)) (Φ(y))`.
   - **Plackett's Identity**: `HasDerivAt (fun g => gaussOrthant g x y) (gaussPdf2 γ x y) γ` for `|γ| < 1`.
   - **Sheppard's Formula**: `gaussOrthant γ 0 0 = 1 / 4 + arcsin γ / (2 π)` for `|γ| < 1`.
2. **2D Gaussian Noise Stability `gaussLambda` on `[0, 1]²`**:
   - Exact boundary extension, symmetries, `CoordOneLipschitzOn01`, joint continuity on `[0, 1]²`,
     first and second partial derivatives on `(0, 1)²`, `SupermodularOn01 (gaussLambda γ)`,
     and `SeparatelyConvexOn01 (gaussLambda (-γ))` for `γ ∈ [0, 1)`.
-/

namespace YuQ9.Ell

open Set Filter MeasureTheory
open scoped Topology

/-! ## 1. 2D Gaussian Density `gaussPdf2` & Orthant Probability `gaussOrthant` -/

/-- Standard 2D Gaussian density with correlation `γ ∈ (-1, 1)`:
`φ₂(x, y; γ) = (1 / (2π √(1 - γ²))) exp(-(x² - 2 γ x y + y²) / (2 (1 - γ²)))`. -/
noncomputable def gaussPdf2 (γ x y : ℝ) : ℝ :=
  (1 / (2 * Real.pi * Real.sqrt (1 - γ ^ 2))) *
    Real.exp (-(x ^ 2 - 2 * γ * x * y + y ^ 2) / (2 * (1 - γ ^ 2)))

lemma one_sub_sq_pos {γ : ℝ} (hγ : |γ| < 1) : 0 < 1 - γ ^ 2 := by
  have h := abs_lt.mp hγ
  nlinarith

lemma gaussPdf2_pos {γ : ℝ} (hγ : |γ| < 1) (x y : ℝ) : 0 < gaussPdf2 γ x y := by
  unfold gaussPdf2
  have hs : 0 < 1 - γ ^ 2 := one_sub_sq_pos hγ
  have hpi : 0 < Real.pi := Real.pi_pos
  positivity

lemma gaussPdf2_symm (γ x y : ℝ) : gaussPdf2 γ y x = gaussPdf2 γ x y := by
  unfold gaussPdf2; congr 2; ring

lemma gaussPdf2_neg (γ x y : ℝ) : gaussPdf2 γ (-x) (-y) = gaussPdf2 γ x y := by
  unfold gaussPdf2; congr 2; ring

lemma gaussPdf2_neg_gamma (γ x y : ℝ) : gaussPdf2 (-γ) x y = gaussPdf2 γ x (-y) := by
  unfold gaussPdf2
  rw [neg_sq]
  congr 2; ring

/-- Exact conditional factorization in `x`:
`φ₂(x, y; γ) = φ(x) * (1 / √(1 - γ²)) * φ((y - γ x) / √(1 - γ²))`. -/
lemma gaussPdf2_eq_cond_x {γ : ℝ} (hγ : |γ| < 1) (x y : ℝ) :
    gaussPdf2 γ x y =
      gaussPdf x * (1 / Real.sqrt (1 - γ ^ 2)) * gaussPdf ((y - γ * x) / Real.sqrt (1 - γ ^ 2)) := by
  have hs : 0 < 1 - γ ^ 2 := one_sub_sq_pos hγ
  have hsq : Real.sqrt (1 - γ ^ 2) ^ 2 = 1 - γ ^ 2 := Real.sq_sqrt hs.le
  have hsq2pi : Real.sqrt (2 * Real.pi) ^ 2 = 2 * Real.pi := Real.sq_sqrt (by positivity)
  unfold gaussPdf2 gaussPdf
  have hexp : Real.exp (-(x ^ 2) / 2) * Real.exp (-(((y - γ * x) / Real.sqrt (1 - γ ^ 2)) ^ 2) / 2) =
      Real.exp (-(x ^ 2 - 2 * γ * x * y + y ^ 2) / (2 * (1 - γ ^ 2))) := by
    rw [← Real.exp_add]
    congr 1
    rw [div_pow, hsq]
    field_simp [hs.ne']
    ring
  have hpref : (1 / Real.sqrt (2 * Real.pi)) * (1 / Real.sqrt (1 - γ ^ 2)) *
      (1 / Real.sqrt (2 * Real.pi)) = 1 / (2 * Real.pi * Real.sqrt (1 - γ ^ 2)) := by
    have h1 : Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi) = 2 * Real.pi := by
      rw [← sq, hsq2pi]
    have hpi : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hsr : Real.sqrt (1 - γ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hs).ne'
    field_simp [hpi, hsr]
    linarith
  calc (1 / (2 * Real.pi * Real.sqrt (1 - γ ^ 2))) *
          Real.exp (-(x ^ 2 - 2 * γ * x * y + y ^ 2) / (2 * (1 - γ ^ 2)))
      = ((1 / Real.sqrt (2 * Real.pi)) * (1 / Real.sqrt (1 - γ ^ 2)) *
          (1 / Real.sqrt (2 * Real.pi))) *
          (Real.exp (-(x ^ 2) / 2) * Real.exp (-(((y - γ * x) / Real.sqrt (1 - γ ^ 2)) ^ 2) / 2)) := by
          rw [hpref, hexp]
    _ = _ := by ring

/-- Exact conditional factorization in `y`:
`φ₂(x, y; γ) = φ(y) * (1 / √(1 - γ²)) * φ((x - γ y) / √(1 - γ²))`. -/
lemma gaussPdf2_eq_cond_y {γ : ℝ} (hγ : |γ| < 1) (x y : ℝ) :
    gaussPdf2 γ x y =
      gaussPdf y * (1 / Real.sqrt (1 - γ ^ 2)) * gaussPdf ((x - γ * y) / Real.sqrt (1 - γ ^ 2)) := by
  rw [← gaussPdf2_symm, gaussPdf2_eq_cond_x hγ y x]

lemma hasDerivAt_gaussPdf2_x {γ : ℝ} (hγ : |γ| < 1) (x y : ℝ) :
    HasDerivAt (fun u => gaussPdf2 γ u y) (-((x - γ * y) / (1 - γ ^ 2)) * gaussPdf2 γ x y) x := by
  have hs : 0 < 1 - γ ^ 2 := one_sub_sq_pos hγ
  unfold gaussPdf2
  have h1 : HasDerivAt (fun u : ℝ => -(u ^ 2 - 2 * γ * u * y + y ^ 2) / (2 * (1 - γ ^ 2)))
      (-((x - γ * y) / (1 - γ ^ 2))) x := by
    have hpoly : HasDerivAt (fun u : ℝ => u ^ 2 - 2 * γ * u * y + y ^ 2) (2 * x - 2 * γ * y) x := by
      have ha : HasDerivAt (fun u : ℝ => u ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
      have hb : HasDerivAt (fun u : ℝ => 2 * γ * u * y) (2 * γ * y) x := by
        have heq : (fun u : ℝ => 2 * γ * u * y) = fun u => (2 * γ * y) * u := funext fun u => by ring
        rw [heq]; simpa using (hasDerivAt_id x).const_mul (2 * γ * y)
      exact ((ha.sub hb).add_const (y ^ 2)).congr_deriv (by ring)
    refine (hpoly.neg.div_const (2 * (1 - γ ^ 2))).congr_deriv ?_
    field_simp [hs.ne']
  exact (h1.exp.const_mul _).congr_deriv (by ring)

lemma hasDerivAt_gaussPdf2_y {γ : ℝ} (hγ : |γ| < 1) (x y : ℝ) :
    HasDerivAt (fun v => gaussPdf2 γ x v) (-((y - γ * x) / (1 - γ ^ 2)) * gaussPdf2 γ x y) y := by
  have h := hasDerivAt_gaussPdf2_x hγ y x
  have heq : (fun v => gaussPdf2 γ x v) = fun v => gaussPdf2 γ v x := funext fun v =>
    (gaussPdf2_symm γ x v).symm
  rw [heq, gaussPdf2_symm]
  exact h

/-- Derivative of `φ₂(x, y; -ρ)` with respect to `ρ` (`K` factor of Lemma 6.2). -/
lemma hasDerivAt_gaussPdf2_neg_rho {ρ : ℝ} (hρ : |ρ| < 1) (x y : ℝ) :
    HasDerivAt (fun r => gaussPdf2 (-r) x y)
      (((ρ * (1 - ρ ^ 2) - ρ * (x ^ 2 + y ^ 2) - (1 + ρ ^ 2) * x * y) / (1 - ρ ^ 2) ^ 2) *
        gaussPdf2 (-ρ) x y) ρ := by
  have hs : 0 < 1 - ρ ^ 2 := one_sub_sq_pos hρ
  have hsr : 0 < Real.sqrt (1 - ρ ^ 2) := Real.sqrt_pos.mpr hs
  have hfun : (fun r => gaussPdf2 (-r) x y) = fun r =>
      (1 / (2 * Real.pi)) * (1 / Real.sqrt (1 - r ^ 2)) *
        Real.exp (-(x ^ 2 + 2 * r * x * y + y ^ 2) / (2 * (1 - r ^ 2))) := by
    ext r; unfold gaussPdf2
    rw [neg_sq]
    have h1 : 1 / (2 * Real.pi * Real.sqrt (1 - r ^ 2)) =
        (1 / (2 * Real.pi)) * (1 / Real.sqrt (1 - r ^ 2)) := by
      rw [one_div_mul_one_div]
    rw [h1]; congr 2; ring
  rw [hfun]
  have hs_d : HasDerivAt (fun r : ℝ => 1 - r ^ 2) (-2 * ρ) ρ := by
    refine ((hasDerivAt_pow 2 ρ).const_sub 1).congr_deriv ?_; ring
  have hsr_d : HasDerivAt (fun r : ℝ => Real.sqrt (1 - r ^ 2)) (-ρ / Real.sqrt (1 - ρ ^ 2)) ρ := by
    refine (hs_d.sqrt hs.ne').congr_deriv ?_; field_simp [hsr.ne']
  have hinv_d : HasDerivAt (fun r : ℝ => 1 / Real.sqrt (1 - r ^ 2))
      (ρ / (1 - ρ ^ 2) * (1 / Real.sqrt (1 - ρ ^ 2))) ρ := by
    have h1 := hsr_d.inv hsr.ne'
    have heq : (fun r : ℝ => 1 / Real.sqrt (1 - r ^ 2)) = fun r => (Real.sqrt (1 - r ^ 2))⁻¹ :=
      funext fun r => one_div _
    rw [heq]
    refine h1.congr_deriv ?_
    have hsq : Real.sqrt (1 - ρ ^ 2) ^ 2 = 1 - ρ ^ 2 := Real.sq_sqrt hs.le
    field_simp [hsr.ne', hs.ne']
    rw [hsq]
  have hnum_d : HasDerivAt (fun r : ℝ => -(x ^ 2 + 2 * r * x * y + y ^ 2)) (-2 * x * y) ρ := by
    have h1 : HasDerivAt (fun r : ℝ => 2 * r * x * y) (2 * x * y) ρ := by
      have : (fun r : ℝ => 2 * r * x * y) = fun r => (2 * x * y) * r := funext fun r => by ring
      rw [this]; simpa using (hasDerivAt_id ρ).const_mul (2 * x * y)
    have h2 : HasDerivAt (fun r : ℝ => x ^ 2 + 2 * r * x * y + y ^ 2) (2 * x * y) ρ := by
      simpa using ((h1.const_add (x ^ 2)).add_const (y ^ 2))
    exact h2.neg.congr_deriv (by ring)
  have hden_d : HasDerivAt (fun r : ℝ => 2 * (1 - r ^ 2)) (-4 * ρ) ρ := by
    exact (hs_d.const_mul 2).congr_deriv (by ring)
  have hq_d : HasDerivAt (fun r : ℝ => -(x ^ 2 + 2 * r * x * y + y ^ 2) / (2 * (1 - r ^ 2)))
      ((-x * y * (1 - ρ ^ 2) - ρ * (x ^ 2 + 2 * ρ * x * y + y ^ 2)) / (1 - ρ ^ 2) ^ 2) ρ := by
    refine (hnum_d.div hden_d (by positivity)).congr_deriv ?_
    field_simp [hs.ne']; ring
  have hprod := (hinv_d.const_mul (1 / (2 * Real.pi))).mul hq_d.exp
  refine hprod.congr_deriv ?_
  unfold gaussPdf2
  have h1 : x ^ 2 - 2 * -ρ * x * y + y ^ 2 = x ^ 2 + 2 * ρ * x * y + y ^ 2 := by ring
  have h2 : 1 - (-ρ) ^ 2 = 1 - ρ ^ 2 := by ring
  rw [h1, h2]
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  field_simp [hs.ne', hsr.ne', hpi]
  ring

lemma continuous_gaussPdf2_y {γ : ℝ} (x : ℝ) : Continuous (fun v => gaussPdf2 γ x v) := by
  unfold gaussPdf2; fun_prop

lemma continuous_gaussPdf2_x {γ : ℝ} (y : ℝ) : Continuous (fun u => gaussPdf2 γ u y) := by
  unfold gaussPdf2; fun_prop

lemma continuous_gaussPdf2_prod (γ : ℝ) : Continuous (fun p : ℝ × ℝ => gaussPdf2 γ p.1 p.2) := by
  unfold gaussPdf2; fun_prop

lemma integrable_gaussPdf2_y {γ : ℝ} (hγ : |γ| < 1) (x : ℝ) :
    Integrable (fun v => gaussPdf2 γ x v) volume := by
  have hs : 0 < 1 - γ ^ 2 := one_sub_sq_pos hγ
  have hrew : (fun v => gaussPdf2 γ x v) = fun v =>
      (gaussPdf x / (Real.sqrt (2 * Real.pi) * Real.sqrt (1 - γ ^ 2))) *
        Real.exp (-(1 / (2 * (1 - γ ^ 2))) * (v - γ * x) ^ 2) := by
    ext v; rw [gaussPdf2_eq_cond_x hγ x v]; unfold gaussPdf
    have hsq : Real.sqrt (1 - γ ^ 2) ^ 2 = 1 - γ ^ 2 := Real.sq_sqrt hs.le
    rw [div_pow, hsq]
    have h1 : -((v - γ * x) ^ 2 / (1 - γ ^ 2)) / 2 = -(1 / (2 * (1 - γ ^ 2))) * (v - γ * x) ^ 2 := by
      field_simp [hs.ne']
    rw [h1]; ring
  rw [hrew]
  exact ((integrable_exp_neg_mul_sq (by positivity : 0 < 1 / (2 * (1 - γ ^ 2)))).comp_sub_right
    (γ * x)).const_mul _

lemma integrable_gaussPdf2_x {γ : ℝ} (hγ : |γ| < 1) (y : ℝ) :
    Integrable (fun u => gaussPdf2 γ u y) volume := by
  have h : (fun u => gaussPdf2 γ u y) = fun u => gaussPdf2 γ y u :=
    funext fun u => (gaussPdf2_symm γ u y).symm
  rw [h]; exact integrable_gaussPdf2_y hγ y

lemma tendsto_gaussPdf2_x_atBot {γ : ℝ} (hγ : |γ| < 1) (y : ℝ) :
    Tendsto (fun u => gaussPdf2 γ u y) atBot (𝓝 0) := by
  have hs : 0 < 1 - γ ^ 2 := one_sub_sq_pos hγ
  have hrew : (fun u => gaussPdf2 γ u y) = fun u =>
      (gaussPdf y / (Real.sqrt (2 * Real.pi) * Real.sqrt (1 - γ ^ 2))) *
        Real.exp (-(1 / (2 * (1 - γ ^ 2))) * (u - γ * y) ^ 2) := by
    ext u; rw [gaussPdf2_eq_cond_y hγ u y]; unfold gaussPdf
    have hsq : Real.sqrt (1 - γ ^ 2) ^ 2 = 1 - γ ^ 2 := Real.sq_sqrt hs.le
    rw [div_pow, hsq]
    have h1 : -((u - γ * y) ^ 2 / (1 - γ ^ 2)) / 2 = -(1 / (2 * (1 - γ ^ 2))) * (u - γ * y) ^ 2 := by
      field_simp [hs.ne']
    rw [h1]; ring
  rw [hrew]
  have hshift : Tendsto (fun u : ℝ => u - γ * y) atBot atBot :=
    tendsto_id.atBot_add tendsto_const_nhds
  simpa [mul_zero] using
    ((tendsto_exp_neg_mul_sq_atBot (by positivity : 0 < 1 / (2 * (1 - γ ^ 2)))).comp hshift).const_mul _

lemma tendsto_gaussPdf2_x_atTop {γ : ℝ} (hγ : |γ| < 1) (y : ℝ) :
    Tendsto (fun u => gaussPdf2 γ u y) atTop (𝓝 0) := by
  have h := (tendsto_gaussPdf2_x_atBot hγ (-y)).comp tendsto_neg_atTop_atBot
  exact h.congr fun u => by simp [gaussPdf2_neg]

lemma tendsto_gaussPdf2_y_atBot {γ : ℝ} (hγ : |γ| < 1) (x : ℝ) :
    Tendsto (fun v => gaussPdf2 γ x v) atBot (𝓝 0) := by
  simpa only [gaussPdf2_symm] using tendsto_gaussPdf2_x_atBot hγ x

lemma tendsto_gaussPdf2_y_atTop {γ : ℝ} (hγ : |γ| < 1) (x : ℝ) :
    Tendsto (fun v => gaussPdf2 γ x v) atTop (𝓝 0) := by
  simpa only [gaussPdf2_symm] using tendsto_gaussPdf2_x_atTop hγ x

/-- Conditional CDF integral: `∫ v in Iic y, φ₂(x, v; γ) = φ(x) Φ((y - γ x) / √(1 - γ²))`. -/
lemma integral_gaussPdf2_Iic_y {γ : ℝ} (hγ : |γ| < 1) (x y : ℝ) :
    ∫ v in Iic y, gaussPdf2 γ x v = gaussPdf x * gaussCdf ((y - γ * x) / Real.sqrt (1 - γ ^ 2)) := by
  have hs : 0 < 1 - γ ^ 2 := one_sub_sq_pos hγ
  have hsr : 0 < Real.sqrt (1 - γ ^ 2) := Real.sqrt_pos.mpr hs
  symm
  refine eq_integral_Iic_of_hasDerivAt_of_tendsto_atBot
    (F := fun v => gaussPdf x * gaussCdf ((v - γ * x) / Real.sqrt (1 - γ ^ 2)))
    (continuous_gaussPdf2_y x) (integrable_gaussPdf2_y hγ x) (fun v => ?_) ?_ y
  · have hlin : HasDerivAt (fun t : ℝ => (t - γ * x) / Real.sqrt (1 - γ ^ 2))
        (1 / Real.sqrt (1 - γ ^ 2)) v := by
      exact (((hasDerivAt_id v).sub_const (γ * x)).div_const (Real.sqrt (1 - γ ^ 2))).congr_deriv
        (by ring)
    have hcomp := ((hasDerivAt_gaussCdf _).comp v hlin).const_mul (gaussPdf x)
    refine hcomp.congr_deriv ?_
    rw [gaussPdf2_eq_cond_x hγ x v]; ring
  · have harg : Tendsto (fun v : ℝ => (v - γ * x) / Real.sqrt (1 - γ ^ 2)) atBot atBot := by
      have h1 : Tendsto (fun v : ℝ => v - γ * x) atBot atBot :=
        tendsto_id.atBot_add tendsto_const_nhds
      simpa [div_eq_mul_inv] using h1.atBot_mul_const (inv_pos.mpr hsr)
    simpa [mul_zero] using (tendsto_gaussCdf_atBot.comp harg).const_mul (gaussPdf x)

lemma integral_gaussPdf2_y {γ : ℝ} (hγ : |γ| < 1) (x : ℝ) :
    ∫ v : ℝ, gaussPdf2 γ x v = gaussPdf x := by
  have hs : 0 < 1 - γ ^ 2 := one_sub_sq_pos hγ
  have hsr : 0 < Real.sqrt (1 - γ ^ 2) := Real.sqrt_pos.mpr hs
  have h := eq_integral_of_hasDerivAt_of_tendsto
    (F := fun v => gaussPdf x * gaussCdf ((v - γ * x) / Real.sqrt (1 - γ ^ 2)))
    (f := fun v => gaussPdf2 γ x v) (L := 0) (R := gaussPdf x)
    (continuous_gaussPdf2_y x) (integrable_gaussPdf2_y hγ x) (fun v => by
      have hlin : HasDerivAt (fun t : ℝ => (t - γ * x) / Real.sqrt (1 - γ ^ 2))
          (1 / Real.sqrt (1 - γ ^ 2)) v :=
        (((hasDerivAt_id v).sub_const (γ * x)).div_const (Real.sqrt (1 - γ ^ 2))).congr_deriv
          (by ring)
      exact (((hasDerivAt_gaussCdf _).comp v hlin).const_mul (gaussPdf x)).congr_deriv
        (by rw [gaussPdf2_eq_cond_x hγ x v]; ring))
    (by
      have harg : Tendsto (fun v : ℝ => (v - γ * x) / Real.sqrt (1 - γ ^ 2)) atBot atBot := by
        have h1 : Tendsto (fun v : ℝ => v - γ * x) atBot atBot :=
          tendsto_id.atBot_add tendsto_const_nhds
        simpa [div_eq_mul_inv] using h1.atBot_mul_const (inv_pos.mpr hsr)
      simpa [mul_zero] using (tendsto_gaussCdf_atBot.comp harg).const_mul (gaussPdf x))
    (by
      have harg : Tendsto (fun v : ℝ => (v - γ * x) / Real.sqrt (1 - γ ^ 2)) atTop atTop := by
        have h1 : Tendsto (fun v : ℝ => v - γ * x) atTop atTop :=
          tendsto_id.atTop_add tendsto_const_nhds
        simpa [div_eq_mul_inv] using h1.atTop_mul_const (inv_pos.mpr hsr)
      simpa [mul_one] using (tendsto_gaussCdf_atTop.comp harg).const_mul (gaussPdf x))
  linarith

lemma integrable_gaussPdf2_prod {γ : ℝ} (hγ : |γ| < 1) :
    Integrable (fun p : ℝ × ℝ => gaussPdf2 γ p.1 p.2) (volume.prod volume) := by
  rw [integrable_prod_iff (continuous_gaussPdf2_prod γ).aestronglyMeasurable]
  refine ⟨Eventually.of_forall fun x => integrable_gaussPdf2_y hγ x, ?_⟩
  have heq : (fun x => ∫ y, ‖gaussPdf2 γ x y‖) = gaussPdf := by
    ext x
    simp_rw [Real.norm_of_nonneg (gaussPdf2_pos hγ x _).le]
    exact integral_gaussPdf2_y hγ x
  rw [heq]; exact integrable_gaussPdf

lemma integral_gaussPdf2_prod {γ : ℝ} (hγ : |γ| < 1) :
    ∫ p : ℝ × ℝ, gaussPdf2 γ p.1 p.2 = 1 := by
  rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
    integral_prod _ (integrable_gaussPdf2_prod hγ)]
  simp_rw [integral_gaussPdf2_y hγ]
  exact integral_gaussPdf

/-- 2D Gaussian orthant probability `P(G₁ ≤ x, G₂ ≤ y)` for `Corr(G₁, G₂) = γ ∈ (-1, 1)`. -/
noncomputable def gaussOrthant (γ x y : ℝ) : ℝ :=
  ∫ u in Iic x, gaussPdf u * gaussCdf ((y - γ * u) / Real.sqrt (1 - γ ^ 2))

lemma continuous_gaussOrthant_integrand (γ y : ℝ) :
    Continuous (fun u : ℝ => gaussPdf u * gaussCdf ((y - γ * u) / Real.sqrt (1 - γ ^ 2))) :=
  continuous_gaussPdf.mul (continuous_gaussCdf.comp
    ((continuous_const.sub (continuous_const.mul continuous_id)).div_const _))

lemma integrable_gaussOrthant_integrand {γ : ℝ} (y : ℝ) :
    Integrable (fun u : ℝ => gaussPdf u * gaussCdf ((y - γ * u) / Real.sqrt (1 - γ ^ 2))) volume := by
  refine integrable_gaussPdf.mono' (continuous_gaussOrthant_integrand γ y).aestronglyMeasurable
    (Eventually.of_forall fun u => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (gaussPdf_pos u).le (gaussCdf_pos _).le)]
  exact mul_le_of_le_one_right (gaussPdf_pos u).le (gaussCdf_lt_one _).le

lemma gaussOrthant_eq_prod_integral {γ : ℝ} (hγ : |γ| < 1) (x y : ℝ) :
    gaussOrthant γ x y = ∫ p in Iic x ×ˢ Iic y, gaussPdf2 γ p.1 p.2 := by
  unfold gaussOrthant
  have hint : IntegrableOn (fun p : ℝ × ℝ => gaussPdf2 γ p.1 p.2) (Iic x ×ˢ Iic y)
      (volume.prod volume) := (integrable_gaussPdf2_prod hγ).integrableOn
  rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
    setIntegral_prod _ hint]
  refine setIntegral_congr_fun measurableSet_Iic fun u _ => ?_
  exact (integral_gaussPdf2_Iic_y hγ u y).symm

/-- Coordinate symmetry: `gaussOrthant γ y x = gaussOrthant γ x y`. -/
theorem gaussOrthant_symm {γ : ℝ} (hγ : |γ| < 1) (x y : ℝ) :
    gaussOrthant γ y x = gaussOrthant γ x y := by
  rw [gaussOrthant_eq_prod_integral hγ y x, gaussOrthant_eq_prod_integral hγ x y]
  have h1 : Integrable (fun p : ℝ × ℝ =>
      (Iic y ×ˢ Iic x).indicator (fun q => gaussPdf2 γ q.1 q.2) p) (volume.prod volume) :=
    (integrable_gaussPdf2_prod hγ).indicator (measurableSet_Iic.prod measurableSet_Iic)
  have h2 : Integrable (fun p : ℝ × ℝ =>
      (Iic x ×ˢ Iic y).indicator (fun q => gaussPdf2 γ q.1 q.2) p) (volume.prod volume) :=
    (integrable_gaussPdf2_prod hγ).indicator (measurableSet_Iic.prod measurableSet_Iic)
  rw [← integral_indicator (measurableSet_Iic.prod measurableSet_Iic),
    ← integral_indicator (measurableSet_Iic.prod measurableSet_Iic),
    show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
    integral_prod _ h1, integral_prod _ h2, integral_integral_swap h1]
  congr 1; funext v; congr 1; funext u
  by_cases hmem : (v, u) ∈ Iic x ×ˢ Iic y
  · have hmem' : (u, v) ∈ Iic y ×ˢ Iic x := ⟨hmem.2, hmem.1⟩
    rw [Set.indicator_of_mem hmem', Set.indicator_of_mem hmem, gaussPdf2_symm]
  · have hmem' : (u, v) ∉ Iic y ×ˢ Iic x := fun h => hmem ⟨h.2, h.1⟩
    rw [Set.indicator_of_notMem hmem', Set.indicator_of_notMem hmem]

/-- Marginal integral of conditional CDF: `∫ u, φ(u) Φ((y - γ u) / √(1 - γ²)) = Φ(y)`. -/
lemma integral_gaussPdf_mul_gaussCdf {γ : ℝ} (hγ : |γ| < 1) (y : ℝ) :
    ∫ u : ℝ, gaussPdf u * gaussCdf ((y - γ * u) / Real.sqrt (1 - γ ^ 2)) = gaussCdf y := by
  have h1 : ∀ u, gaussPdf u * gaussCdf ((y - γ * u) / Real.sqrt (1 - γ ^ 2)) =
      ∫ v in Iic y, gaussPdf2 γ u v := fun u => (integral_gaussPdf2_Iic_y hγ u y).symm
  simp_rw [h1]
  have hint : Integrable (fun p : ℝ × ℝ => gaussPdf2 γ p.1 p.2)
      (volume.prod (volume.restrict (Iic y))) := by
    have hprod : volume.prod (volume.restrict (Iic y)) =
        (volume.prod volume).restrict ((univ : Set ℝ) ×ˢ Iic y) := by
      rw [← Measure.prod_restrict, Measure.restrict_univ]
    rw [hprod]; exact (integrable_gaussPdf2_prod hγ).integrableOn
  rw [← integral_prod _ hint, integral_prod_symm _ hint]
  have hinner : ∀ v, ∫ u : ℝ, gaussPdf2 γ u v = gaussPdf v := fun v => by
    have : (fun u => gaussPdf2 γ u v) = fun u => gaussPdf2 γ v u :=
      funext fun u => (gaussPdf2_symm γ u v).symm
    rw [this]; exact integral_gaussPdf2_y hγ v
  simp_rw [hinner]
  exact (gaussCdf_eq_integral_Iic y).symm

/-- Complement symmetry: `gaussOrthant γ (-x) (-y) = gaussOrthant γ x y + 1 - Φ(x) - Φ(y)`. -/
theorem gaussOrthant_neg_neg {γ : ℝ} (hγ : |γ| < 1) (x y : ℝ) :
    gaussOrthant γ (-x) (-y) = gaussOrthant γ x y + 1 - gaussCdf x - gaussCdf y := by
  unfold gaussOrthant
  have hneg_sub : ∫ u in Iic (-x), gaussPdf u * gaussCdf ((-y - γ * u) / Real.sqrt (1 - γ ^ 2)) =
      ∫ t in Ici x, gaussPdf t * (1 - gaussCdf ((y - γ * t) / Real.sqrt (1 - γ ^ 2))) := by
    rw [← integral_indicator measurableSet_Iic, ← integral_indicator measurableSet_Ici,
      ← integral_neg_eq_self]
    congr 1; funext t
    by_cases htx : x ≤ t
    · rw [Set.indicator_of_mem (show -t ∈ Iic (-x) from by rw [Set.mem_Iic]; linarith),
        Set.indicator_of_mem (show t ∈ Ici x from htx), gaussPdf_neg]
      have harg : (-y - γ * -t) / Real.sqrt (1 - γ ^ 2) = -((y - γ * t) / Real.sqrt (1 - γ ^ 2)) := by
        ring
      rw [harg, gaussCdf_neg]
    · rw [Set.indicator_of_notMem (show -t ∉ Iic (-x) from fun h => htx (by linarith [Set.mem_Iic.mp h])),
        Set.indicator_of_notMem (show t ∉ Ici x from htx)]
  rw [hneg_sub]
  have hi1 : IntegrableOn gaussPdf (Ici x) volume := integrable_gaussPdf.integrableOn
  have hi2 : IntegrableOn (fun t => gaussPdf t * gaussCdf ((y - γ * t) / Real.sqrt (1 - γ ^ 2)))
      (Ici x) volume := (integrable_gaussOrthant_integrand y).integrableOn
  have hrew : (fun t => gaussPdf t * (1 - gaussCdf ((y - γ * t) / Real.sqrt (1 - γ ^ 2)))) =
      fun t => gaussPdf t - gaussPdf t * gaussCdf ((y - γ * t) / Real.sqrt (1 - γ ^ 2)) := by
    ext t; ring
  rw [hrew, integral_sub hi1 hi2]
  have hdisj : Disjoint (Iic x) (Ioi x) :=
    Set.disjoint_left.mpr fun t ht1 ht2 => by linarith [Set.mem_Iic.mp ht1, Set.mem_Ioi.mp ht2]
  have hsplit_pdf : (∫ t in Iic x, gaussPdf t) + (∫ t in Ici x, gaussPdf t) = ∫ t : ℝ, gaussPdf t := by
    have hIci : ∫ t in Ici x, gaussPdf t = ∫ t in Ioi x, gaussPdf t :=
      setIntegral_congr_set Ioi_ae_eq_Ici.symm
    rw [hIci, ← setIntegral_union hdisj measurableSet_Ioi
      integrable_gaussPdf.integrableOn integrable_gaussPdf.integrableOn,
      Iic_union_Ioi, Measure.restrict_univ]
  have hsplit_c : (∫ t in Iic x, gaussPdf t * gaussCdf ((y - γ * t) / Real.sqrt (1 - γ ^ 2))) +
      (∫ t in Ici x, gaussPdf t * gaussCdf ((y - γ * t) / Real.sqrt (1 - γ ^ 2))) =
      ∫ t : ℝ, gaussPdf t * gaussCdf ((y - γ * t) / Real.sqrt (1 - γ ^ 2)) := by
    have hIci : ∫ t in Ici x, gaussPdf t * gaussCdf ((y - γ * t) / Real.sqrt (1 - γ ^ 2)) =
        ∫ t in Ioi x, gaussPdf t * gaussCdf ((y - γ * t) / Real.sqrt (1 - γ ^ 2)) :=
      setIntegral_congr_set Ioi_ae_eq_Ici.symm
    rw [hIci, ← setIntegral_union hdisj measurableSet_Ioi
      (integrable_gaussOrthant_integrand y).integrableOn
      (integrable_gaussOrthant_integrand y).integrableOn, Iic_union_Ioi, Measure.restrict_univ]
  rw [← gaussCdf_eq_integral_Iic, integral_gaussPdf] at hsplit_pdf
  rw [integral_gaussPdf_mul_gaussCdf hγ y] at hsplit_c
  linarith

/-- Negating correlation: `gaussOrthant (-γ) x y = Φ(x) - gaussOrthant γ x (-y)`. -/
theorem gaussOrthant_neg_gamma (γ x y : ℝ) :
    gaussOrthant (-γ) x y = gaussCdf x - gaussOrthant γ x (-y) := by
  unfold gaussOrthant
  have h1 : ∀ u, gaussPdf u * gaussCdf ((y - -γ * u) / Real.sqrt (1 - (-γ) ^ 2)) =
      gaussPdf u - gaussPdf u * gaussCdf ((-y - γ * u) / Real.sqrt (1 - γ ^ 2)) := fun u => by
    have harg : (y - -γ * u) / Real.sqrt (1 - (-γ) ^ 2) =
        -((-y - γ * u) / Real.sqrt (1 - γ ^ 2)) := by rw [neg_sq]; ring
    rw [harg, gaussCdf_neg]; ring
  simp_rw [h1]
  rw [integral_sub integrable_gaussPdf.integrableOn (integrable_gaussOrthant_integrand (-y)).integrableOn,
    ← gaussCdf_eq_integral_Iic]

lemma gaussOrthant_pos (g a b : ℝ) : 0 < gaussOrthant g a b := by
  unfold gaussOrthant
  have hsub : ∫ u in Ioc (a - 1) a, gaussPdf u * gaussCdf ((b - g * u) / Real.sqrt (1 - g ^ 2)) ≤
      ∫ u in Iic a, gaussPdf u * gaussCdf ((b - g * u) / Real.sqrt (1 - g ^ 2)) :=
    setIntegral_mono_set (integrable_gaussOrthant_integrand b).integrableOn
      (Eventually.of_forall fun u => mul_nonneg (gaussPdf_pos u).le (gaussCdf_pos _).le)
      (Eventually.of_forall fun u hu => hu.2)
  have hgt : 0 < ∫ u in Ioc (a - 1) a,
      gaussPdf u * gaussCdf ((b - g * u) / Real.sqrt (1 - g ^ 2)) := by
    rw [← intervalIntegral.integral_of_le (by linarith : a - 1 ≤ a)]
    exact intervalIntegral.integral_pos (by linarith)
      (continuous_gaussOrthant_integrand g b).continuousOn
      (fun u _ => mul_nonneg (gaussPdf_pos u).le (gaussCdf_pos _).le)
      ⟨a, ⟨by linarith, le_rfl⟩, mul_pos (gaussPdf_pos a) (gaussCdf_pos _)⟩
  linarith

/-- Strict interior bounds on `gaussOrthant`:
`max 0 (Φ(x) + Φ(y) - 1) < gaussOrthant γ x y < min (Φ(x)) (Φ(y))`. -/
theorem gaussOrthant_strict_bounds {γ : ℝ} (hγ : |γ| < 1) (x y : ℝ) :
    0 < gaussOrthant γ x y ∧
    gaussCdf x + gaussCdf y - 1 < gaussOrthant γ x y ∧
    gaussOrthant γ x y < gaussCdf x ∧
    gaussOrthant γ x y < gaussCdf y := by
  have h0 : 0 < gaussOrthant γ x y := gaussOrthant_pos γ x y
  have h1 : gaussCdf x + gaussCdf y - 1 < gaussOrthant γ x y := by
    have := gaussOrthant_pos γ (-x) (-y)
    rw [gaussOrthant_neg_neg hγ] at this
    linarith
  have h2 : gaussOrthant γ x y < gaussCdf x := by
    have h := gaussOrthant_neg_gamma (-γ) x y
    rw [neg_neg] at h
    linarith [gaussOrthant_pos (-γ) x (-y)]
  have h3 : gaussOrthant γ x y < gaussCdf y := by
    rw [← gaussOrthant_symm hγ]
    have h := gaussOrthant_neg_gamma (-γ) y x
    rw [neg_neg] at h
    linarith [gaussOrthant_pos (-γ) y (-x)]
  exact ⟨h0, h1, h2, h3⟩

/-- `x`-derivative of `gaussOrthant`: `∂_x gaussOrthant γ x y = φ(x) Φ((y - γ x) / √(1 - γ²))`. -/
theorem hasDerivAt_gaussOrthant_x (γ x y : ℝ) :
    HasDerivAt (fun t => gaussOrthant γ t y)
      (gaussPdf x * gaussCdf ((y - γ * x) / Real.sqrt (1 - γ ^ 2))) x := by
  let g : ℝ → ℝ := fun u => gaussPdf u * gaussCdf ((y - γ * u) / Real.sqrt (1 - γ ^ 2))
  have hg_cont : Continuous g := continuous_gaussOrthant_integrand γ y
  have hg_int : Integrable g volume := integrable_gaussOrthant_integrand y
  have hshift : ∀ t : ℝ, gaussOrthant γ t y = gaussOrthant γ 0 y + ∫ u in (0 : ℝ)..t, g u := by
    intro t
    unfold gaussOrthant
    rcases le_total 0 t with ht | ht
    · have hdisj : Disjoint (Iic (0 : ℝ)) (Ioc 0 t) :=
        Set.disjoint_left.mpr fun u hu1 hu2 => by linarith [Set.mem_Iic.mp hu1, (Set.mem_Ioc.mp hu2).1]
      rw [intervalIntegral.integral_of_le ht,
        ← setIntegral_union hdisj measurableSet_Ioc hg_int.integrableOn hg_int.integrableOn,
        Iic_union_Ioc_eq_Iic ht]
    · have hdisj : Disjoint (Iic t) (Ioc t 0) :=
        Set.disjoint_left.mpr fun u hu1 hu2 => by linarith [Set.mem_Iic.mp hu1, (Set.mem_Ioc.mp hu2).1]
      rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le ht]
      have hU := setIntegral_union hdisj measurableSet_Ioc hg_int.integrableOn hg_int.integrableOn
      rw [Iic_union_Ioc_eq_Iic ht] at hU
      linarith
  have hrew : (fun t => gaussOrthant γ t y) = fun t => gaussOrthant γ 0 y + ∫ u in (0 : ℝ)..t, g u :=
    funext hshift
  rw [hrew]
  have hd := intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 x)
    hg_cont.aestronglyMeasurable.stronglyMeasurableAtFilter hg_cont.continuousAt
  exact hd.const_add (gaussOrthant γ 0 y)

/-- `y`-derivative of `gaussOrthant`: `∂_y gaussOrthant γ x y = φ(y) Φ((x - γ y) / √(1 - γ²))`. -/
theorem hasDerivAt_gaussOrthant_y {γ : ℝ} (hγ : |γ| < 1) (x y : ℝ) :
    HasDerivAt (fun t => gaussOrthant γ x t)
      (gaussPdf y * gaussCdf ((x - γ * y) / Real.sqrt (1 - γ ^ 2))) y := by
  have h : (fun t => gaussOrthant γ x t) = fun t => gaussOrthant γ t x :=
    funext fun t => (gaussOrthant_symm hγ x t).symm
  rw [h]
  exact hasDerivAt_gaussOrthant_x γ y x

/-- **Plackett's Identity**: for `|γ| < 1` and all `x, y ∈ ℝ`,
`∂_γ gaussOrthant γ x y = gaussPdf2 γ x y`. -/
theorem hasDerivAt_gaussOrthant_gamma {γ : ℝ} (hγ : |γ| < 1) (x y : ℝ) :
    HasDerivAt (fun g => gaussOrthant g x y) (gaussPdf2 γ x y) γ := by
  let F : ℝ → ℝ → ℝ := fun g u => gaussPdf u * gaussCdf ((y - g * u) / Real.sqrt (1 - g ^ 2))
  let F' : ℝ → ℝ → ℝ := fun g u =>
    gaussPdf u * gaussPdf ((y - g * u) / Real.sqrt (1 - g ^ 2)) *
      ((g * y - u) / ((1 - g ^ 2) * Real.sqrt (1 - g ^ 2)))
  set ε : ℝ := (1 - |γ|) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  set rmax : ℝ := (1 + |γ|) / 2
  have hrmax_lt1 : rmax < 1 := by dsimp [rmax]; linarith
  have hrmax_nn : 0 ≤ rmax := by dsimp [rmax]; linarith [abs_nonneg γ]
  set smin2 : ℝ := 1 - rmax ^ 2
  have hsmin2_pos : 0 < smin2 := by dsimp [smin2]; nlinarith
  have hball_rmax : ∀ g ∈ Metric.ball γ ε, |g| ≤ rmax := by
    intro g hg
    rw [Metric.mem_ball, Real.dist_eq] at hg
    have h1 := abs_sub_abs_le_abs_sub g γ
    dsimp [ε, rmax] at hg ⊢; linarith
  have hball_lt1 : ∀ g ∈ Metric.ball γ ε, |g| < 1 := fun g hg =>
    lt_of_le_of_lt (hball_rmax g hg) hrmax_lt1
  have hderiv_pt : ∀ g ∈ Metric.ball γ ε, ∀ u : ℝ, HasDerivAt (fun t => F t u) (F' g u) g := by
    intro g hg u
    have hs : 0 < 1 - g ^ 2 := one_sub_sq_pos (hball_lt1 g hg)
    have hsr : 0 < Real.sqrt (1 - g ^ 2) := Real.sqrt_pos.mpr hs
    have hnum : HasDerivAt (fun t : ℝ => y - t * u) (-u) g := by
      have h1 : HasDerivAt (fun t : ℝ => t * u) u g := by
        simpa [mul_comm] using (hasDerivAt_id g).const_mul u
      exact (h1.const_sub y).congr_deriv (by ring)
    have hden : HasDerivAt (fun t : ℝ => Real.sqrt (1 - t ^ 2)) (-g / Real.sqrt (1 - g ^ 2)) g := by
      have h1 : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (-2 * g) g := by
        refine ((hasDerivAt_pow 2 g).const_sub 1).congr_deriv ?_; ring
      refine (h1.sqrt hs.ne').congr_deriv ?_; field_simp [hsr.ne']
    have hq : HasDerivAt (fun t : ℝ => (y - t * u) / Real.sqrt (1 - t ^ 2))
        ((g * y - u) / ((1 - g ^ 2) * Real.sqrt (1 - g ^ 2))) g := by
      refine (hnum.div hden hsr.ne').congr_deriv ?_
      have hsq : Real.sqrt (1 - g ^ 2) ^ 2 = 1 - g ^ 2 := Real.sq_sqrt hs.le
      field_simp [hsr.ne', hs.ne']
      rw [hsq]; ring
    exact (((hasDerivAt_gaussCdf _).comp g hq).const_mul (gaussPdf u)).congr_deriv (by dsimp [F']; ring)
  set Cbound : ℝ := 1 / (smin2 * Real.sqrt smin2)
  let bound : ℝ → ℝ := fun u => Cbound * ((|y| + |u|) * gaussPdf u)
  have hbound_vol : Integrable bound volume := by
    have h1 : Integrable (fun u : ℝ => |y| * gaussPdf u) volume := integrable_gaussPdf.const_mul |y|
    have h2 : Integrable (fun u : ℝ => |u| * gaussPdf u) volume := by
      have heq : (fun u : ℝ => |u| * gaussPdf u) =
          fun u => (1 / Real.sqrt (2 * Real.pi)) * (|u| * Real.exp (-(1 / 2 : ℝ) * u ^ 2)) := by
        ext u; unfold gaussPdf
        rw [show -(u ^ 2) / 2 = -(1 / 2 : ℝ) * u ^ 2 by ring]; ring
      rw [heq]
      exact (integrable_abs_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul _
    have : bound = fun u => Cbound * (|y| * gaussPdf u + |u| * gaussPdf u) := by
      ext u; dsimp [bound]; ring
    rw [this]; exact (h1.add h2).const_mul Cbound
  have hpt_bound : ∀ g ∈ Metric.ball γ ε, ∀ u : ℝ, ‖F' g u‖ ≤ bound u := by
    intro g hg u
    have hglt : |g| < 1 := hball_lt1 g hg
    have hgle : |g| ≤ rmax := hball_rmax g hg
    have hs : 0 < 1 - g ^ 2 := one_sub_sq_pos hglt
    have hsge : smin2 ≤ 1 - g ^ 2 := by
      dsimp [smin2]; nlinarith [sq_abs g, abs_nonneg g]
    have hsr_ge : Real.sqrt smin2 ≤ Real.sqrt (1 - g ^ 2) := Real.sqrt_le_sqrt hsge
    have hden_ge : smin2 * Real.sqrt smin2 ≤ (1 - g ^ 2) * Real.sqrt (1 - g ^ 2) :=
      mul_le_mul hsge hsr_ge (Real.sqrt_nonneg _) hs.le
    have hden_pos : 0 < smin2 * Real.sqrt smin2 := mul_pos hsmin2_pos (Real.sqrt_pos.mpr hsmin2_pos)
    rw [Real.norm_eq_abs]
    dsimp [F', bound, Cbound]
    rw [abs_mul, abs_mul, abs_div,
      abs_of_pos (gaussPdf_pos u), abs_of_pos (gaussPdf_pos _),
      abs_of_pos (mul_pos hs (Real.sqrt_pos.mpr hs))]
    have hnum_le : |g * y - u| ≤ |y| + |u| := by
      calc |g * y - u| ≤ |g * y| + |u| := abs_sub _ _
        _ = |g| * |y| + |u| := by rw [abs_mul]
        _ ≤ 1 * |y| + |u| := by nlinarith [hglt, abs_nonneg y]
        _ = |y| + |u| := by ring
    have hpdf_le : gaussPdf ((y - g * u) / Real.sqrt (1 - g ^ 2)) ≤ 1 := gaussPdf_le_one _
    have hquot : |g * y - u| / ((1 - g ^ 2) * Real.sqrt (1 - g ^ 2)) ≤
        (|y| + |u|) / (smin2 * Real.sqrt smin2) :=
      div_le_div₀ (by positivity) hnum_le hden_pos hden_ge
    have hpu : 0 ≤ gaussPdf u := (gaussPdf_pos u).le
    calc gaussPdf u * gaussPdf ((y - g * u) / Real.sqrt (1 - g ^ 2)) *
            (|g * y - u| / ((1 - g ^ 2) * Real.sqrt (1 - g ^ 2)))
        ≤ gaussPdf u * 1 * ((|y| + |u|) / (smin2 * Real.sqrt smin2)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hpdf_le hpu) hquot (by positivity) (by linarith)
      _ = 1 / (smin2 * Real.sqrt smin2) * ((|y| + |u|) * gaussPdf u) := by ring
  have hF'_cont : Continuous (F' γ) :=
    (continuous_gaussPdf.mul (continuous_gaussPdf.comp
      ((continuous_const.sub (continuous_const.mul continuous_id)).div_const _))).mul
      ((continuous_const.sub continuous_id).div_const _)
  have hdom := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Iic x))
    (Metric.ball_mem_nhds γ hε)
    (Eventually.of_forall fun g => (continuous_gaussOrthant_integrand g y).aestronglyMeasurable)
    (integrable_gaussOrthant_integrand y).integrableOn
    hF'_cont.aestronglyMeasurable
    (Eventually.of_forall fun u g hg => hpt_bound g hg u)
    hbound_vol.integrableOn
    (Eventually.of_forall fun u g hg => hderiv_pt g hg u)
  -- Evaluate `∫ u in Iic x, F' γ u = gaussPdf2 γ x y` by FTC in `u`!
  have heval : ∫ u in Iic x, F' γ u = gaussPdf2 γ x y := by
    have hmatch : ∀ u : ℝ, F' γ u = -((u - γ * y) / (1 - γ ^ 2)) * gaussPdf2 γ u y := fun u => by
      dsimp [F']
      rw [gaussPdf2_eq_cond_x hγ u y]
      have hs : 0 < 1 - γ ^ 2 := one_sub_sq_pos hγ
      have hsr : Real.sqrt (1 - γ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hs).ne'
      field_simp [hs.ne', hsr]; ring
    simp_rw [hmatch]
    have hcont : Continuous (fun u => -((u - γ * y) / (1 - γ ^ 2)) * gaussPdf2 γ u y) := by
      have : Continuous (fun u => gaussPdf2 γ u y) := continuous_gaussPdf2_x y
      fun_prop
    have hint : Integrable (fun u => -((u - γ * y) / (1 - γ ^ 2)) * gaussPdf2 γ u y) volume := by
      refine hbound_vol.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun u => ?_)
      rw [← hmatch u]
      exact hpt_bound γ (Metric.mem_ball_self hε) u
    exact (eq_integral_Iic_of_hasDerivAt_of_tendsto_atBot hcont hint
      (fun u => hasDerivAt_gaussPdf2_x hγ u y) (tendsto_gaussPdf2_x_atBot hγ y) x).symm
  rw [heval] at hdom
  exact hdom.2

/-- Monotonicity of `gaussOrthant` in correlation `γ`: `-1 < γ₁ ≤ γ₂ < 1 → gaussOrthant γ₁ x y ≤ gaussOrthant γ₂ x y`. -/
theorem gaussOrthant_mono_gamma {γ₁ γ₂ : ℝ} (h1 : -1 < γ₁) (hle : γ₁ ≤ γ₂) (h2 : γ₂ < 1) (x y : ℝ) :
    gaussOrthant γ₁ x y ≤ gaussOrthant γ₂ x y := by
  have hd : ∀ g ∈ Icc γ₁ γ₂, HasDerivAt (fun t => gaussOrthant t x y) (gaussPdf2 g x y) g :=
    fun g hg => hasDerivAt_gaussOrthant_gamma (abs_lt.mpr ⟨by linarith [hg.1], by linarith [hg.2]⟩) x y
  have hmono : MonotoneOn (fun g => gaussOrthant g x y) (Icc γ₁ γ₂) :=
    monotoneOn_of_deriv_nonneg (convex_Icc γ₁ γ₂)
      (fun g hg => (hd g hg).continuousAt.continuousWithinAt)
      (fun g hg => (hd g (interior_subset hg)).differentiableAt.differentiableWithinAt)
      (fun g hg => by
        have hg' := interior_subset hg
        rw [(hd g hg').deriv]
        exact (gaussPdf2_pos (abs_lt.mpr ⟨by linarith [hg'.1], by linarith [hg'.2]⟩) x y).le)
  exact hmono ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle

/-- **Sheppard's Formula**: for every `|γ| < 1`,
`P(G₁ ≤ 0, G₂ ≤ 0) = gaussOrthant γ 0 0 = 1 / 4 + arcsin γ / (2 π)`. -/
theorem sheppard_formula {γ : ℝ} (hγ : |γ| < 1) :
    gaussOrthant γ 0 0 = 1 / 4 + Real.arcsin γ / (2 * Real.pi) := by
  let f : ℝ → ℝ := fun g => gaussOrthant g 0 0 - (1 / 4 + Real.arcsin g / (2 * Real.pi))
  have hf0 : f 0 = 0 := by
    dsimp [f]
    have h0 : gaussOrthant 0 0 0 = 1 / 4 := by
      unfold gaussOrthant
      simp only [zero_mul, sub_zero, sq, mul_zero, Real.sqrt_one, div_one, gaussCdf_zero]
      rw [integral_mul_const, ← gaussCdf_eq_integral_Iic, gaussCdf_zero]; ring
    rw [h0, Real.arcsin_zero]; ring
  have hf_deriv : ∀ g ∈ Ioo (-1 : ℝ) 1, HasDerivAt f 0 g := by
    intro g hg
    have hg' : |g| < 1 := abs_lt.mpr hg
    have h1 := hasDerivAt_gaussOrthant_gamma hg' 0 0
    have h2 : HasDerivAt (fun t => 1 / 4 + Real.arcsin t / (2 * Real.pi))
        (1 / (2 * Real.pi * Real.sqrt (1 - g ^ 2))) g := by
      have ha := Real.hasDerivAt_arcsin (x := g) (by linarith [hg.1]) (by linarith [hg.2])
      refine ((ha.div_const (2 * Real.pi)).const_add (1 / 4 : ℝ)).congr_deriv ?_
      have hsr : Real.sqrt (1 - g ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (one_sub_sq_pos hg')).ne'
      have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
      field_simp [hsr, hpi]
    refine (h1.sub h2).congr_deriv ?_
    unfold gaussPdf2; simp
  have hconst : f γ = f 0 := by
    set a := min 0 γ
    set b := max 0 γ
    have hγIoo := abs_lt.mp hγ
    have hsub : ∀ g ∈ Icc a b, g ∈ Ioo (-1 : ℝ) 1 := fun g hg => by
      constructor
      · have : -1 < a := lt_min (by norm_num) hγIoo.1
        linarith [hg.1]
      · have : b < 1 := max_lt (by norm_num) hγIoo.2
        linarith [hg.2]
    have hmono : MonotoneOn f (Icc a b) :=
      monotoneOn_of_deriv_nonneg (convex_Icc a b)
        (fun g hg => (hf_deriv g (hsub g hg)).continuousAt.continuousWithinAt)
        (fun g hg => (hf_deriv g (hsub g (interior_subset hg))).differentiableAt.differentiableWithinAt)
        (fun g hg => by rw [(hf_deriv g (hsub g (interior_subset hg))).deriv])
    have hanti : AntitoneOn f (Icc a b) :=
      antitoneOn_of_deriv_nonpos (convex_Icc a b)
        (fun g hg => (hf_deriv g (hsub g hg)).continuousAt.continuousWithinAt)
        (fun g hg => (hf_deriv g (hsub g (interior_subset hg))).differentiableAt.differentiableWithinAt)
        (fun g hg => by rw [(hf_deriv g (hsub g (interior_subset hg))).deriv])
    have h0m : (0 : ℝ) ∈ Icc a b := ⟨min_le_left _ _, le_max_left _ _⟩
    have hγm : γ ∈ Icc a b := ⟨min_le_right _ _, le_max_right _ _⟩
    rcases le_total 0 γ with h | h
    · exact le_antisymm (hanti h0m hγm h) (hmono h0m hγm h)
    · exact le_antisymm (hmono hγm h0m h) (hanti hγm h0m h)
  dsimp [f] at hconst hf0
  linarith

/-! ## 2. 2D Gaussian Noise Stability `gaussLambda` on `[0, 1]²` -/

/-- 2D Gaussian noise stability `Λ_γ^{Gauss}(a, b) = P(G₁ ≤ Φ⁻¹(a), G₂ ≤ Φ⁻¹(b))` on `[0, 1]²`. -/
noncomputable def gaussLambda (γ a b : ℝ) : ℝ :=
  if a ≤ 0 ∨ b ≤ 0 then 0
  else if 1 ≤ a then b
  else if 1 ≤ b then a
  else gaussOrthant γ (gaussInv a) (gaussInv b)

lemma gaussLambda_eq_orthant {γ a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1) :
    gaussLambda γ a b = gaussOrthant γ (gaussInv a) (gaussInv b) := by
  unfold gaussLambda
  rw [if_neg (by push Not; exact ⟨ha0, hb0⟩), if_neg (by linarith), if_neg (by linarith)]

lemma gaussLambda_zero_left (γ b : ℝ) : gaussLambda γ 0 b = 0 := by
  unfold gaussLambda; simp

lemma gaussLambda_zero_right (γ a : ℝ) : gaussLambda γ a 0 = 0 := by
  unfold gaussLambda; simp

lemma gaussLambda_one_left (γ : ℝ) {b : ℝ} (hb0 : 0 ≤ b) : gaussLambda γ 1 b = b := by
  unfold gaussLambda
  rcases eq_or_lt_of_le hb0 with rfl | hbpos
  · simp
  · rw [if_neg (by push Not; exact ⟨by norm_num, hbpos⟩), if_pos le_rfl]

lemma gaussLambda_one_right (γ : ℝ) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) : gaussLambda γ a 1 = a := by
  unfold gaussLambda
  rcases eq_or_lt_of_le ha0 with rfl | hapos
  · simp
  · rcases eq_or_lt_of_le ha1 with rfl | halt
    · rw [if_neg (by push Not; exact ⟨by norm_num, by norm_num⟩), if_pos le_rfl]
    · rw [if_neg (by push Not; exact ⟨hapos, by norm_num⟩), if_neg (by linarith), if_pos le_rfl]

lemma gaussLambda_bounds {γ : ℝ} (hγ : |γ| < 1) {a b : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    0 ≤ gaussLambda γ a b ∧ a + b - 1 ≤ gaussLambda γ a b ∧
    gaussLambda γ a b ≤ a ∧ gaussLambda γ a b ≤ b := by
  rcases eq_or_lt_of_le ha.1 with rfl | ha0
  · rw [gaussLambda_zero_left]; exact ⟨le_rfl, by linarith [hb.2], le_rfl, hb.1⟩
  rcases eq_or_lt_of_le hb.1 with rfl | hb0
  · rw [gaussLambda_zero_right]; exact ⟨le_rfl, by linarith [ha.2], ha.1, le_rfl⟩
  rcases eq_or_lt_of_le ha.2 with rfl | ha1
  · rw [gaussLambda_one_left γ hb.1]; exact ⟨hb.1, by linarith, hb.2, le_rfl⟩
  rcases eq_or_lt_of_le hb.2 with rfl | hb1
  · rw [gaussLambda_one_right γ ha.1 ha.2]; exact ⟨ha.1, by linarith, le_rfl, ha.2⟩
  rw [gaussLambda_eq_orthant ha0 ha1 hb0 hb1]
  have h := gaussOrthant_strict_bounds hγ (gaussInv a) (gaussInv b)
  rw [gaussCdf_gaussInv ha0 ha1, gaussCdf_gaussInv hb0 hb1] at h
  exact ⟨h.1.le, h.2.1.le, h.2.2.1.le, h.2.2.2.le⟩

lemma gaussLambda_mem_Icc {γ : ℝ} (hγ : |γ| < 1) {a b : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    gaussLambda γ a b ∈ Icc (0 : ℝ) 1 := by
  have h := gaussLambda_bounds hγ ha hb
  exact ⟨h.1, h.2.2.1.trans ha.2⟩

theorem gaussLambda_symm {γ : ℝ} (hγ : |γ| < 1) {a b : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    gaussLambda γ b a = gaussLambda γ a b := by
  rcases eq_or_lt_of_le ha.1 with rfl | ha0
  · rw [gaussLambda_zero_left, gaussLambda_zero_right]
  rcases eq_or_lt_of_le hb.1 with rfl | hb0
  · rw [gaussLambda_zero_left, gaussLambda_zero_right]
  rcases eq_or_lt_of_le ha.2 with rfl | ha1
  · rw [gaussLambda_one_left γ hb.1, gaussLambda_one_right γ hb.1 hb.2]
  rcases eq_or_lt_of_le hb.2 with rfl | hb1
  · rw [gaussLambda_one_right γ ha.1 ha.2, gaussLambda_one_left γ ha.1]
  rw [gaussLambda_eq_orthant hb0 hb1 ha0 ha1, gaussLambda_eq_orthant ha0 ha1 hb0 hb1]
  exact gaussOrthant_symm hγ _ _

theorem gaussLambda_complement_symm {γ : ℝ} (hγ : |γ| < 1) {a b : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    gaussLambda γ (1 - a) (1 - b) = gaussLambda γ a b + 1 - a - b := by
  rcases eq_or_lt_of_le ha.1 with rfl | ha0
  · rw [sub_zero, gaussLambda_one_left γ (by linarith [hb.2]), gaussLambda_zero_left]; ring
  rcases eq_or_lt_of_le hb.1 with rfl | hb0
  · rw [sub_zero, gaussLambda_one_right γ (by linarith [ha.2]) (by linarith [ha.1]),
      gaussLambda_zero_right]; ring
  rcases eq_or_lt_of_le ha.2 with rfl | ha1
  · rw [sub_self, gaussLambda_zero_left, gaussLambda_one_left γ hb.1]; ring
  rcases eq_or_lt_of_le hb.2 with rfl | hb1
  · rw [sub_self, gaussLambda_zero_right, gaussLambda_one_right γ ha.1 ha.2]; ring
  rw [gaussLambda_eq_orthant (by linarith) (by linarith) (by linarith) (by linarith),
    gaussLambda_eq_orthant ha0 ha1 hb0 hb1,
    gaussInv_one_sub ha0 ha1, gaussInv_one_sub hb0 hb1,
    gaussOrthant_neg_neg hγ, gaussCdf_gaussInv ha0 ha1, gaussCdf_gaussInv hb0 hb1]

theorem gaussLambda_neg_gamma {γ : ℝ} {a b : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    gaussLambda (-γ) a b = a - gaussLambda γ a (1 - b) := by
  rcases eq_or_lt_of_le ha.1 with rfl | ha0
  · rw [gaussLambda_zero_left, gaussLambda_zero_left]; ring
  rcases eq_or_lt_of_le hb.1 with rfl | hb0
  · rw [sub_zero, gaussLambda_zero_right, gaussLambda_one_right γ ha.1 ha.2]; ring
  rcases eq_or_lt_of_le ha.2 with rfl | ha1
  · rw [gaussLambda_one_left _ hb.1, gaussLambda_one_left _ (by linarith [hb.2])]; ring
  rcases eq_or_lt_of_le hb.2 with rfl | hb1
  · rw [sub_self, gaussLambda_one_right _ ha.1 ha.2, gaussLambda_zero_right]; ring
  rw [gaussLambda_eq_orthant ha0 ha1 hb0 hb1,
    gaussLambda_eq_orthant ha0 ha1 (by linarith) (by linarith),
    gaussInv_one_sub hb0 hb1, gaussOrthant_neg_gamma, gaussCdf_gaussInv ha0 ha1]

theorem gaussLambda_mono_gamma {γ₁ γ₂ : ℝ} (h1 : -1 < γ₁) (hle : γ₁ ≤ γ₂) (h2 : γ₂ < 1)
    {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    gaussLambda γ₁ a b ≤ gaussLambda γ₂ a b := by
  rcases eq_or_lt_of_le ha.1 with rfl | ha0
  · simp [gaussLambda_zero_left]
  rcases eq_or_lt_of_le hb.1 with rfl | hb0
  · simp [gaussLambda_zero_right]
  rcases eq_or_lt_of_le ha.2 with rfl | ha1
  · simp [gaussLambda_one_left _ hb.1]
  rcases eq_or_lt_of_le hb.2 with rfl | hb1
  · simp [gaussLambda_one_right _ ha.1 ha.2]
  rw [gaussLambda_eq_orthant ha0 ha1 hb0 hb1, gaussLambda_eq_orthant ha0 ha1 hb0 hb1]
  exact gaussOrthant_mono_gamma h1 hle h2 _ _

/-- First `a`-derivative of `gaussLambda γ` on `(0, 1)²`:
`∂_a Λ_γ(a, b) = Φ((Φ⁻¹(b) - γ Φ⁻¹(a)) / √(1 - γ²))`. -/
theorem hasDerivAt_gaussLambda_a (γ : ℝ) {a b : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1) :
    HasDerivAt (fun t => gaussLambda γ t b)
      (gaussCdf ((gaussInv b - γ * gaussInv a) / Real.sqrt (1 - γ ^ 2))) a := by
  have heq : (fun t => gaussLambda γ t b) =ᶠ[𝓝 a]
      fun t => gaussOrthant γ (gaussInv t) (gaussInv b) := by
    filter_upwards [Ioo_mem_nhds ha0 ha1] with t ht
    exact gaussLambda_eq_orthant ht.1 ht.2 hb0 hb1
  refine HasDerivAt.congr_of_eventuallyEq ?_ heq
  have hcomp := (hasDerivAt_gaussOrthant_x γ (gaussInv a) (gaussInv b)).comp a
    (hasDerivAt_gaussInv ha0 ha1)
  refine hcomp.congr_deriv ?_
  have hne : gaussPdf (gaussInv a) ≠ 0 := (gaussPdf_pos _).ne'
  field_simp [hne]

/-- First `b`-derivative of `gaussLambda γ` on `(0, 1)²`:
`∂_b Λ_γ(a, b) = Φ((Φ⁻¹(a) - γ Φ⁻¹(b)) / √(1 - γ²))`. -/
theorem hasDerivAt_gaussLambda_b {γ : ℝ} (hγ : |γ| < 1) {a b : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1) :
    HasDerivAt (fun t => gaussLambda γ a t)
      (gaussCdf ((gaussInv a - γ * gaussInv b) / Real.sqrt (1 - γ ^ 2))) b := by
  have heq : (fun t => gaussLambda γ a t) =ᶠ[𝓝 b] fun t => gaussLambda γ t a := by
    filter_upwards [Ioo_mem_nhds hb0 hb1] with t ht
    exact (gaussLambda_symm hγ ⟨ha0.le, ha1.le⟩ ⟨ht.1.le, ht.2.le⟩).symm
  exact (hasDerivAt_gaussLambda_a γ hb0 hb1 ha0 ha1).congr_of_eventuallyEq heq

/-- Second `aa`-derivative of `gaussLambda γ` on `(0, 1)²`:
`∂_{aa} Λ_γ(a, b) = (-γ) * φ₂(x, y; γ) / φ(x)²`. -/
theorem hasDerivAt_gaussLambda_aa {γ : ℝ} (hγ : |γ| < 1) {a b : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (_hb0 : 0 < b) (_hb1 : b < 1) :
    HasDerivAt (fun t => gaussCdf ((gaussInv b - γ * gaussInv t) / Real.sqrt (1 - γ ^ 2)))
      ((-γ) * gaussPdf2 γ (gaussInv a) (gaussInv b) / gaussPdf (gaussInv a) ^ 2) a := by
  have hs : 0 < 1 - γ ^ 2 := one_sub_sq_pos hγ
  have hsr : Real.sqrt (1 - γ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hs).ne'
  have hphi : gaussPdf (gaussInv a) ≠ 0 := (gaussPdf_pos _).ne'
  have harg : HasDerivAt (fun t => (gaussInv b - γ * gaussInv t) / Real.sqrt (1 - γ ^ 2))
      ((-γ / Real.sqrt (1 - γ ^ 2)) * (1 / gaussPdf (gaussInv a))) a := by
    have h1 := ((hasDerivAt_gaussInv ha0 ha1).const_mul γ).const_sub (gaussInv b)
    exact (h1.div_const (Real.sqrt (1 - γ ^ 2))).congr_deriv (by ring)
  refine ((hasDerivAt_gaussCdf _).comp a harg).congr_deriv ?_
  rw [gaussPdf2_eq_cond_x hγ (gaussInv a) (gaussInv b)]
  field_simp [hsr, hphi]

/-- Mixed `ab`-derivative of `gaussLambda γ` on `(0, 1)²`:
`∂_b (∂_a Λ_γ(a, b)) = φ₂(x, y; γ) / (φ(x) φ(y))`. -/
theorem hasDerivAt_gaussLambda_ab {γ : ℝ} (hγ : |γ| < 1) {a b : ℝ}
    (_ha0 : 0 < a) (_ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1) :
    HasDerivAt (fun t => gaussCdf ((gaussInv t - γ * gaussInv a) / Real.sqrt (1 - γ ^ 2)))
      (gaussPdf2 γ (gaussInv a) (gaussInv b) / (gaussPdf (gaussInv a) * gaussPdf (gaussInv b))) b := by
  have hs : 0 < 1 - γ ^ 2 := one_sub_sq_pos hγ
  have hsr : Real.sqrt (1 - γ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hs).ne'
  have hpx : gaussPdf (gaussInv a) ≠ 0 := (gaussPdf_pos _).ne'
  have hpy : gaussPdf (gaussInv b) ≠ 0 := (gaussPdf_pos _).ne'
  have harg : HasDerivAt (fun t => (gaussInv t - γ * gaussInv a) / Real.sqrt (1 - γ ^ 2))
      ((1 / Real.sqrt (1 - γ ^ 2)) * (1 / gaussPdf (gaussInv b))) b := by
    exact (((hasDerivAt_gaussInv hb0 hb1).sub_const _).div_const _).congr_deriv (by ring)
  refine ((hasDerivAt_gaussCdf _).comp b harg).congr_deriv ?_
  rw [gaussPdf2_eq_cond_x hγ (gaussInv a) (gaussInv b)]
  field_simp [hsr, hpx, hpy]

/-- Coordinatewise `1`-Lipschitz property of `gaussLambda γ` on `[0, 1]²` for every `|γ| < 1`. -/
theorem coordOneLipschitzOn01_gaussLambda {γ : ℝ} (hγ : |γ| < 1) :
    CoordOneLipschitzOn01 (gaussLambda γ) := by
  have hleft : ∀ a a' b : ℝ, a ∈ Icc (0 : ℝ) 1 → a' ∈ Icc (0 : ℝ) 1 → a ≤ a' →
      b ∈ Icc (0 : ℝ) 1 → 0 ≤ gaussLambda γ a' b - gaussLambda γ a b ∧
        gaussLambda γ a' b - gaussLambda γ a b ≤ a' - a := by
    intro a a' b ha ha' haa' hb
    rcases eq_or_lt_of_le hb.1 with rfl | hb0
    · rw [gaussLambda_zero_right, gaussLambda_zero_right]; exact ⟨by linarith, by linarith⟩
    rcases eq_or_lt_of_le hb.2 with rfl | hb1
    · rw [gaussLambda_one_right γ ha.1 ha.2, gaussLambda_one_right γ ha'.1 ha'.2]
      exact ⟨by linarith, le_rfl⟩
    rcases eq_or_lt_of_le ha.1 with rfl | ha0
    · rw [gaussLambda_zero_left]
      have h := gaussLambda_bounds hγ ha' hb
      exact ⟨by linarith [h.1], by linarith [h.2.2.1]⟩
    rcases eq_or_lt_of_le ha'.2 with rfl | ha'1
    · rw [gaussLambda_one_left γ hb.1]
      have h := gaussLambda_bounds hγ ha hb
      exact ⟨by linarith [h.2.2.2], by linarith [h.2.1]⟩
    rcases eq_or_lt_of_le haa' with rfl | hlt
    · simp
    have hd : ∀ t ∈ Icc a a', HasDerivAt (fun s => gaussLambda γ s b)
        (gaussCdf ((gaussInv b - γ * gaussInv t) / Real.sqrt (1 - γ ^ 2))) t := fun t ht =>
      hasDerivAt_gaussLambda_a γ (lt_of_lt_of_le ha0 ht.1) (lt_of_le_of_lt ht.2 ha'1) hb0 hb1
    obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope (fun s => gaussLambda γ s b)
      (fun t => gaussCdf ((gaussInv b - γ * gaussInv t) / Real.sqrt (1 - γ ^ 2)))
      hlt (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => hd t ⟨ht.1.le, ht.2.le⟩)
    have hdiff : gaussLambda γ a' b - gaussLambda γ a b =
        gaussCdf ((gaussInv b - γ * gaussInv c) / Real.sqrt (1 - γ ^ 2)) * (a' - a) := by
      have hne : a' - a ≠ 0 := sub_ne_zero.mpr hlt.ne'
      rw [eq_div_iff hne] at hmv; linarith
    rw [hdiff]
    have hc0 : 0 ≤ gaussCdf ((gaussInv b - γ * gaussInv c) / Real.sqrt (1 - γ ^ 2)) :=
      (gaussCdf_pos _).le
    have hc1 : gaussCdf ((gaussInv b - γ * gaussInv c) / Real.sqrt (1 - γ ^ 2)) ≤ 1 :=
      (gaussCdf_lt_one _).le
    exact ⟨mul_nonneg hc0 (by linarith), by nlinarith⟩
  refine ⟨hleft, fun a b b' ha hb hb' hbb' => ?_⟩
  rw [gaussLambda_symm hγ hb' ha, gaussLambda_symm hγ hb ha]
  exact hleft b b' a hb hb' hbb' ha

/-- Joint `1`-Lipschitz continuity of `gaussLambda γ` on `[0, 1]²`. -/
theorem continuousOn_gaussLambda {γ : ℝ} (hγ : |γ| < 1) :
    ContinuousOn (fun p : ℝ × ℝ => gaussLambda γ p.1 p.2) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
  have hlip := coordOneLipschitzOn01_gaussLambda hγ
  rw [Metric.continuousOn_iff]
  intro p hp ε hε
  refine ⟨ε / 2, by linarith, fun q hq hdist => ?_⟩
  rw [Real.dist_eq]
  have hda : |q.1 - p.1| < ε / 2 := (le_max_left _ _).trans_lt (by simpa [Prod.dist_eq, Real.dist_eq] using hdist)
  have hdb : |q.2 - p.2| < ε / 2 := (le_max_right _ _).trans_lt (by simpa [Prod.dist_eq, Real.dist_eq] using hdist)
  have h1 : |gaussLambda γ q.1 q.2 - gaussLambda γ p.1 q.2| ≤ |q.1 - p.1| := by
    rcases le_total p.1 q.1 with h | h
    · have := hlip.1 p.1 q.1 q.2 hp.1 hq.1 h hq.2
      rw [abs_of_nonneg this.1, abs_of_nonneg (by linarith)]; exact this.2
    · have := hlip.1 q.1 p.1 q.2 hq.1 hp.1 h hq.2
      rw [abs_sub_comm, abs_of_nonneg this.1, abs_sub_comm, abs_of_nonneg (by linarith)]; exact this.2
  have h2 : |gaussLambda γ p.1 q.2 - gaussLambda γ p.1 p.2| ≤ |q.2 - p.2| := by
    rcases le_total p.2 q.2 with h | h
    · have := hlip.2 p.1 p.2 q.2 hp.1 hp.2 hq.2 h
      rw [abs_of_nonneg this.1, abs_of_nonneg (by linarith)]; exact this.2
    · have := hlip.2 p.1 q.2 p.2 hp.1 hq.2 hp.2 h
      rw [abs_sub_comm, abs_of_nonneg this.1, abs_sub_comm, abs_of_nonneg (by linarith)]; exact this.2
  have htri : |gaussLambda γ q.1 q.2 - gaussLambda γ p.1 p.2| ≤
      |gaussLambda γ q.1 q.2 - gaussLambda γ p.1 q.2| +
      |gaussLambda γ p.1 q.2 - gaussLambda γ p.1 p.2| := by
    have := abs_add_le (gaussLambda γ q.1 q.2 - gaussLambda γ p.1 q.2)
      (gaussLambda γ p.1 q.2 - gaussLambda γ p.1 p.2)
    simpa [sub_add_sub_cancel] using this
  linarith

/-- Supermodularity of `gaussLambda γ` on `[0, 1]²` for EVERY `|γ| < 1`! -/
theorem supermodularOn01_gaussLambda {γ : ℝ} (hγ : |γ| < 1) :
    SupermodularOn01 (gaussLambda γ) := by
  have hint_open : ∀ a a' b b' : ℝ, 0 < a → a ≤ a' → a' < 1 → 0 < b → b ≤ b' → b' < 1 →
      0 ≤ gaussLambda γ a' b' - gaussLambda γ a' b - gaussLambda γ a b' + gaussLambda γ a b := by
    intro a a' b b' ha0 haa' ha'1 hb0 hbb' hb'1
    let g : ℝ → ℝ := fun t => gaussLambda γ t b' - gaussLambda γ t b
    have hg_deriv : ∀ t ∈ Icc a a', HasDerivAt g
        (gaussCdf ((gaussInv b' - γ * gaussInv t) / Real.sqrt (1 - γ ^ 2)) -
         gaussCdf ((gaussInv b - γ * gaussInv t) / Real.sqrt (1 - γ ^ 2))) t := fun t ht =>
      (hasDerivAt_gaussLambda_a γ (lt_of_lt_of_le ha0 ht.1) (lt_of_le_of_lt ht.2 ha'1)
        (lt_of_lt_of_le hb0 hbb') hb'1).sub
      (hasDerivAt_gaussLambda_a γ (lt_of_lt_of_le ha0 ht.1) (lt_of_le_of_lt ht.2 ha'1)
        hb0 (lt_of_le_of_lt hbb' hb'1))
    have hmono : MonotoneOn g (Icc a a') :=
      monotoneOn_of_deriv_nonneg (convex_Icc a a')
        (fun t ht => (hg_deriv t ht).continuousAt.continuousWithinAt)
        (fun t ht => (hg_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          rw [(hg_deriv t (interior_subset ht)).deriv]
          have hsr : 0 < Real.sqrt (1 - γ ^ 2) := Real.sqrt_pos.mpr (one_sub_sq_pos hγ)
          have hinv_le : gaussInv b ≤ gaussInv b' :=
            strictMonoOn_gaussInv.monotoneOn ⟨hb0, lt_of_le_of_lt hbb' hb'1⟩
              ⟨lt_of_lt_of_le hb0 hbb', hb'1⟩ hbb'
          have hle : (gaussInv b - γ * gaussInv t) / Real.sqrt (1 - γ ^ 2) ≤
              (gaussInv b' - γ * gaussInv t) / Real.sqrt (1 - γ ^ 2) :=
            div_le_div_of_nonneg_right (by linarith) hsr.le
          linarith [strictMono_gaussCdf.monotone hle])
    have hle := hmono ⟨le_rfl, haa'⟩ ⟨haa', le_rfl⟩ haa'
    dsimp [g] at hle; linarith
  intro a a' b b' ha ha' haa' hb hb' hbb'
  let shrink : ℕ → ℝ → ℝ := fun n x => (1 - 1 / ((n : ℝ) + 2)) * x + (1 / (2 * ((n : ℝ) + 2)))
  have hsh_mem : ∀ n x, x ∈ Icc (0 : ℝ) 1 → shrink n x ∈ Ioo (0 : ℝ) 1 := fun n x hx => by
    dsimp [shrink]
    have hn : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have h1 : 0 < 1 / (2 * ((n : ℝ) + 2)) := by positivity
    have h2 : 0 ≤ 1 - 1 / ((n : ℝ) + 2) := by
      have : 1 / ((n : ℝ) + 2) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      linarith
    constructor
    · nlinarith [hx.1]
    · have : (1 - 1 / ((n : ℝ) + 2)) * x ≤ 1 - 1 / ((n : ℝ) + 2) := by nlinarith [hx.2]
      have h3 : 1 / (2 * ((n : ℝ) + 2)) < 1 / ((n : ℝ) + 2) := by
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith
      linarith
  have hsh_mono : ∀ n x y, x ≤ y → shrink n x ≤ shrink n y := fun n x y hxy => by
    dsimp [shrink]
    have hn : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have h2 : 0 ≤ 1 - 1 / ((n : ℝ) + 2) := by
      have : 1 / ((n : ℝ) + 2) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      linarith
    nlinarith
  have hsh_tend : ∀ x : ℝ, Tendsto (fun n => shrink n x) atTop (𝓝 x) := fun x => by
    have h0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have h0' : Tendsto (fun n : ℕ => 1 / (2 * ((n : ℝ) + 2))) atTop (𝓝 0) := by
      have : (fun n : ℕ => 1 / (2 * ((n : ℝ) + 2))) =
          fun n : ℕ => (1 / 2 : ℝ) * (1 / ((n : ℝ) + 2)) := by ext n; field_simp
      rw [this]; simpa using h0.const_mul (1 / 2 : ℝ)
    have hcomb := (((tendsto_const_nhds (x := (1 : ℝ))).sub h0).mul_const x).add h0'
    simpa [shrink] using hcomb
  have hcont := continuousOn_gaussLambda hγ
  have hlim : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
      Tendsto (fun n => gaussLambda γ (shrink n x) (shrink n y)) atTop (𝓝 (gaussLambda γ x y)) := by
    intro x hx y hy
    have hp : Tendsto (fun n => (shrink n x, shrink n y)) atTop
        (𝓝[Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1] (x, y)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨(hsh_tend x).prodMk_nhds (hsh_tend y), Eventually.of_forall fun n => ?_⟩
      exact ⟨⟨(hsh_mem n x hx).1.le, (hsh_mem n x hx).2.le⟩,
             ⟨(hsh_mem n y hy).1.le, (hsh_mem n y hy).2.le⟩⟩
    exact (hcont (x, y) ⟨hx, hy⟩).tendsto.comp hp
  have hcomb := (((hlim a' ha' b' hb').sub (hlim a' ha' b hb)).sub (hlim a ha b' hb')).add (hlim a ha b hb)
  exact ge_of_tendsto hcomb (Eventually.of_forall fun n =>
    hint_open _ _ _ _ (hsh_mem n a ha).1 (hsh_mono n a a' haa') (hsh_mem n a' ha').2
      (hsh_mem n b hb).1 (hsh_mono n b b' hbb') (hsh_mem n b' hb').2)

/-- Separate convexity of `gaussLambda (-γ)` on `[0, 1]²` for `γ ∈ [0, 1)`. -/
theorem separatelyConvexOn01_gaussLambda_neg {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    SeparatelyConvexOn01 (gaussLambda (-γ)) := by
  have hγ : |-γ| < 1 := by rw [abs_neg, abs_of_nonneg hγ0]; exact hγ1
  have hleft : ∀ b ∈ Icc (0 : ℝ) 1, ConvexOn ℝ (Icc (0 : ℝ) 1) (fun a => gaussLambda (-γ) a b) := by
    intro b hb
    rcases eq_or_lt_of_le hb.1 with rfl | hb0
    · have : (fun a => gaussLambda (-γ) a 0) = fun _ => 0 := funext fun a => gaussLambda_zero_right _ a
      rw [this]; exact convexOn_const 0 (convex_Icc 0 1)
    rcases eq_or_lt_of_le hb.2 with rfl | hb1
    · refine ⟨convex_Icc 0 1, fun x hx y hy s t hs ht hst => ?_⟩
      have hx' := gaussLambda_one_right (-γ) hx.1 hx.2
      have hy' := gaussLambda_one_right (-γ) hy.1 hy.2
      have hxy : s * x + t * y ∈ Icc (0 : ℝ) 1 := by
        constructor <;> nlinarith [hx.1, hx.2, hy.1, hy.2]
      have hxy' := gaussLambda_one_right (-γ) hxy.1 hxy.2
      simp only [smul_eq_mul, hx', hy', hxy']; exact le_rfl
    have hcont : ContinuousOn (fun a => gaussLambda (-γ) a b) (Icc (0 : ℝ) 1) :=
      (continuousOn_gaussLambda hγ).comp (f := fun a : ℝ => (a, b))
        (continuous_id.prodMk continuous_const).continuousOn
        (fun a ha => ⟨ha, hb⟩)
    have hmono_deriv : MonotoneOn (deriv (fun a => gaussLambda (-γ) a b)) (Ioo (0 : ℝ) 1) := by
      intro a₁ ha₁ a₂ ha₂ hle
      rw [(hasDerivAt_gaussLambda_a (-γ) ha₁.1 ha₁.2 hb0 hb1).deriv,
        (hasDerivAt_gaussLambda_a (-γ) ha₂.1 ha₂.2 hb0 hb1).deriv]
      have hsr : 0 < Real.sqrt (1 - (-γ) ^ 2) := Real.sqrt_pos.mpr (one_sub_sq_pos hγ)
      have hinv := strictMonoOn_gaussInv.monotoneOn ha₁ ha₂ hle
      have harg : (gaussInv b - -γ * gaussInv a₁) / Real.sqrt (1 - (-γ) ^ 2) ≤
          (gaussInv b - -γ * gaussInv a₂) / Real.sqrt (1 - (-γ) ^ 2) := by
        apply div_le_div_of_nonneg_right _ hsr.le
        nlinarith
      exact strictMono_gaussCdf.monotone harg
    exact MonotoneOn.convexOn_of_deriv (convex_Icc 0 1) hcont
      (fun a ha => by
        rw [interior_Icc] at ha
        exact (hasDerivAt_gaussLambda_a (-γ) ha.1 ha.2 hb0 hb1).differentiableAt.differentiableWithinAt)
      (by simpa [interior_Icc] using hmono_deriv)
  refine ⟨hleft, fun a ha => ?_⟩
  refine (hleft a ha).congr fun b hb => ?_
  exact gaussLambda_symm hγ ha hb

end YuQ9.Ell
