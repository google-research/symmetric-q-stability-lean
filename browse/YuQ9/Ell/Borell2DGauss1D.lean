/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Bochner.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import YuQ9.Cert.Ball96ExtSound

/-!
# `YuQ9.Ell.Borell2DGauss1D`: 1D Improper FTC/IBP and 1D Standard Gaussian Calculus

Foundational 1D real analysis and standard Gaussian (`φ`, `Φ`, `Φ⁻¹`) lemmas used by
`YuQ9.Ell.Borell2DAux`, `YuQ9.Ell.Borell2D`, and `YuQ9.Ell.Hessian`:

1. Elementary exponential decay bounds and improper FTC / IBP on `ℝ`.
2. Standard 1D Gaussian PDF `gaussPdf`, CDF `gaussCdf` (`= YuHalf.Cert.PhiReal`),
   and exact inverse `gaussInv` on `(0, 1)`.
-/

namespace YuQ9.Ell

open Set Filter MeasureTheory
open scoped Topology

/-! ## 1. Elementary Exponential Decay & Improper FTC / IBP on `ℝ` -/

lemma abs_mul_exp_neg_mul_sq_le {a : ℝ} (ha : 0 < a) (u : ℝ) :
    |u| * Real.exp (-a * u ^ 2) ≤ (1 / Real.sqrt a) * Real.exp (-(a / 2) * u ^ 2) := by
  have hsq : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  have h1 : |u| * Real.sqrt a ≤ 1 + (a / 4) * u ^ 2 := by
    have hnn : 0 ≤ (|u| * Real.sqrt a - 2) ^ 2 := sq_nonneg _
    have hsq2 : (|u| * Real.sqrt a) ^ 2 = a * u ^ 2 := by
      rw [mul_pow, sq_abs, Real.sq_sqrt ha.le]; ring
    nlinarith
  have h2 : |u| * Real.sqrt a ≤ Real.exp ((a / 2) * u ^ 2) := by
    have hle : 1 + (a / 4) * u ^ 2 ≤ 1 + (a / 2) * u ^ 2 := by nlinarith [sq_nonneg u]
    exact le_trans (le_trans h1 hle) (by linarith [Real.add_one_le_exp ((a / 2) * u ^ 2)])
  have h3 : |u| ≤ (1 / Real.sqrt a) * Real.exp ((a / 2) * u ^ 2) := by
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hsq]; exact h2
  calc |u| * Real.exp (-a * u ^ 2)
      ≤ ((1 / Real.sqrt a) * Real.exp ((a / 2) * u ^ 2)) * Real.exp (-a * u ^ 2) :=
        mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
    _ = (1 / Real.sqrt a) * (Real.exp ((a / 2) * u ^ 2) * Real.exp (-a * u ^ 2)) := by ring
    _ = (1 / Real.sqrt a) * Real.exp (-(a / 2) * u ^ 2) := by
        rw [← Real.exp_add]; congr 2; ring

lemma sq_mul_exp_neg_mul_sq_le {a : ℝ} (ha : 0 < a) (u : ℝ) :
    u ^ 2 * Real.exp (-a * u ^ 2) ≤ (2 / a) * Real.exp (-(a / 2) * u ^ 2) := by
  have h1 : (a / 2) * u ^ 2 ≤ Real.exp ((a / 2) * u ^ 2) := by
    linarith [Real.add_one_le_exp ((a / 2) * u ^ 2)]
  have h2 : u ^ 2 ≤ (2 / a) * Real.exp ((a / 2) * u ^ 2) := by
    calc u ^ 2 = (2 / a) * ((a / 2) * u ^ 2) := by field_simp [ha.ne']
      _ ≤ (2 / a) * Real.exp ((a / 2) * u ^ 2) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
  calc u ^ 2 * Real.exp (-a * u ^ 2)
      ≤ ((2 / a) * Real.exp ((a / 2) * u ^ 2)) * Real.exp (-a * u ^ 2) :=
        mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    _ = (2 / a) * (Real.exp ((a / 2) * u ^ 2) * Real.exp (-a * u ^ 2)) := by ring
    _ = (2 / a) * Real.exp (-(a / 2) * u ^ 2) := by
        rw [← Real.exp_add]; congr 2; ring

lemma tendsto_exp_neg_mul_sq_atTop {a : ℝ} (ha : 0 < a) :
    Tendsto (fun u : ℝ => Real.exp (-a * u ^ 2)) atTop (𝓝 0) := by
  have hsq : Tendsto (fun u : ℝ => u ^ 2) atTop atTop :=
    Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)
  have hmul : Tendsto (fun u : ℝ => a * u ^ 2) atTop atTop :=
    Tendsto.const_mul_atTop ha hsq
  have hneg : Tendsto (fun u : ℝ => -(a * u ^ 2)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp hmul
  exact (Real.tendsto_exp_atBot.comp hneg).congr fun u => by simp [neg_mul]

lemma tendsto_exp_neg_mul_sq_atBot {a : ℝ} (ha : 0 < a) :
    Tendsto (fun u : ℝ => Real.exp (-a * u ^ 2)) atBot (𝓝 0) := by
  have h := (tendsto_exp_neg_mul_sq_atTop ha).comp tendsto_neg_atBot_atTop
  exact h.congr fun u => by simp

lemma integrable_abs_mul_exp_neg_mul_sq {a : ℝ} (ha : 0 < a) :
    Integrable (fun u : ℝ => |u| * Real.exp (-a * u ^ 2)) volume := by
  have hdom : Integrable (fun u : ℝ => (1 / Real.sqrt a) * Real.exp (-(a / 2) * u ^ 2)) volume :=
    (integrable_exp_neg_mul_sq (by linarith : 0 < a / 2)).const_mul _
  refine hdom.mono' (Continuous.aestronglyMeasurable (by fun_prop)) (Eventually.of_forall fun u => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)]
  exact abs_mul_exp_neg_mul_sq_le ha u

lemma integrable_sq_mul_exp_neg_mul_sq {a : ℝ} (ha : 0 < a) :
    Integrable (fun u : ℝ => u ^ 2 * Real.exp (-a * u ^ 2)) volume := by
  have hdom : Integrable (fun u : ℝ => (2 / a) * Real.exp (-(a / 2) * u ^ 2)) volume :=
    (integrable_exp_neg_mul_sq (by linarith : 0 < a / 2)).const_mul _
  refine hdom.mono' (Continuous.aestronglyMeasurable (by fun_prop)) (Eventually.of_forall fun u => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
  exact sq_mul_exp_neg_mul_sq_le ha u

/-- Improper FTC on `(-∞, x]`: if `f` is continuous and integrable on `ℝ`, `F' = f` everywhere,
and `F(t) → 0` as `t → -∞`, then `F(x) = ∫ t in Iic x, f t`. -/
theorem eq_integral_Iic_of_hasDerivAt_of_tendsto_atBot {F f : ℝ → ℝ}
    (hf_cont : Continuous f) (hf_int : Integrable f volume)
    (hF : ∀ t : ℝ, HasDerivAt F (f t) t) (hbot : Tendsto F atBot (𝓝 0)) (x : ℝ) :
    F x = ∫ t in Iic x, f t := by
  have hseq : Tendsto (fun n : ℕ => x - (n : ℝ)) atTop atBot := by
    have hnat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    have hneg : Tendsto (fun n : ℕ => -(n : ℝ)) atTop atBot := tendsto_neg_atTop_atBot.comp hnat
    exact (tendsto_const_nhds.add_atBot hneg).congr fun n => by ring
  have hLHS : Tendsto (fun n : ℕ => F x - F (x - (n : ℝ))) atTop (𝓝 (F x)) := by
    simpa [sub_zero] using tendsto_const_nhds.sub (hbot.comp hseq)
  have hRHS : Tendsto (fun n : ℕ => ∫ t in Ioc (x - (n : ℝ)) x, f t) atTop (𝓝 (∫ t in Iic x, f t)) := by
    have hrew : ∀ n : ℕ, ∫ t in Ioc (x - (n : ℝ)) x, f t =
        ∫ t, (Ioc (x - (n : ℝ)) x).indicator f t := fun n =>
      (integral_indicator measurableSet_Ioc).symm
    have hlim : ∫ t in Iic x, f t = ∫ t, (Iic x).indicator f t :=
      (integral_indicator measurableSet_Iic).symm
    simp_rw [hrew, hlim]
    refine tendsto_integral_of_dominated_convergence (fun t => ‖f t‖)
      (fun n => hf_cont.aestronglyMeasurable.indicator measurableSet_Ioc)
      hf_int.norm
      (fun n => Eventually.of_forall fun t => norm_indicator_le_norm_self f t)
      (Eventually.of_forall fun t => ?_)
    by_cases htx : t ≤ x
    · rw [Set.indicator_of_mem (show t ∈ Iic x from htx)]
      refine tendsto_const_nhds.congr' ?_
      obtain ⟨N, hN⟩ := exists_nat_gt (x - t)
      filter_upwards [eventually_ge_atTop N] with n hn
      have hn' : x - t < (n : ℝ) := lt_of_lt_of_le hN (Nat.cast_le.mpr hn)
      rw [Set.indicator_of_mem (show t ∈ Ioc (x - (n : ℝ)) x from ⟨by linarith, htx⟩)]
    · rw [Set.indicator_of_notMem (show t ∉ Iic x from htx)]
      refine tendsto_const_nhds.congr fun n => ?_
      rw [Set.indicator_of_notMem (show t ∉ Ioc (x - (n : ℝ)) x from fun h => htx h.2)]
  have heq : ∀ n : ℕ, F x - F (x - (n : ℝ)) = ∫ t in Ioc (x - (n : ℝ)) x, f t := fun n => by
    have hle : x - (n : ℝ) ≤ x := by linarith [Nat.cast_nonneg (α := ℝ) n]
    rw [← intervalIntegral.integral_of_le hle,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hF t) (hf_cont.intervalIntegrable _ _)]
  exact tendsto_nhds_unique hLHS (hRHS.congr fun n => (heq n).symm)

/-- Improper FTC on all of `ℝ`: if `f` is continuous and integrable on `ℝ`, `F' = f` everywhere,
`F → L` at `-∞`, and `F → R` at `+∞`, then `∫ t, f t = R - L`. -/
theorem eq_integral_of_hasDerivAt_of_tendsto {F f : ℝ → ℝ} {L R : ℝ}
    (hf_cont : Continuous f) (hf_int : Integrable f volume)
    (hF : ∀ t : ℝ, HasDerivAt F (f t) t)
    (hbot : Tendsto F atBot (𝓝 L)) (htop : Tendsto F atTop (𝓝 R)) :
    ∫ t : ℝ, f t = R - L := by
  have hnat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hneg : Tendsto (fun n : ℕ => -(n : ℝ)) atTop atBot := tendsto_neg_atTop_atBot.comp hnat
  have hLHS : Tendsto (fun n : ℕ => F (n : ℝ) - F (-(n : ℝ))) atTop (𝓝 (R - L)) :=
    (htop.comp hnat).sub (hbot.comp hneg)
  have hRHS : Tendsto (fun n : ℕ => ∫ t in Ioc (-(n : ℝ)) (n : ℝ), f t) atTop (𝓝 (∫ t : ℝ, f t)) := by
    have hrew : ∀ n : ℕ, ∫ t in Ioc (-(n : ℝ)) (n : ℝ), f t =
        ∫ t, (Ioc (-(n : ℝ)) (n : ℝ)).indicator f t := fun n =>
      (integral_indicator measurableSet_Ioc).symm
    simp_rw [hrew]
    refine tendsto_integral_of_dominated_convergence (fun t => ‖f t‖)
      (fun n => hf_cont.aestronglyMeasurable.indicator measurableSet_Ioc)
      hf_int.norm
      (fun n => Eventually.of_forall fun t => norm_indicator_le_norm_self f t)
      (Eventually.of_forall fun t => ?_)
    refine tendsto_const_nhds.congr' ?_
    obtain ⟨N, hN⟩ := exists_nat_gt |t|
    filter_upwards [eventually_ge_atTop N] with n hn
    have hn' : |t| < (n : ℝ) := lt_of_lt_of_le hN (Nat.cast_le.mpr hn)
    have hab := abs_lt.mp hn'
    rw [Set.indicator_of_mem (show t ∈ Ioc (-(n : ℝ)) (n : ℝ) from ⟨hab.1, hab.2.le⟩)]
  have heq : ∀ n : ℕ, F (n : ℝ) - F (-(n : ℝ)) = ∫ t in Ioc (-(n : ℝ)) (n : ℝ), f t := fun n => by
    have hle : -(n : ℝ) ≤ (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
    rw [← intervalIntegral.integral_of_le hle,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hF t) (hf_cont.intervalIntegrable _ _)]
  exact (tendsto_nhds_unique hLHS (hRHS.congr fun n => (heq n).symm)).symm

/-- 1D Integration by Parts on all of `ℝ` when boundary terms vanish at `±∞`. -/
theorem integral_mul_deriv_eq_neg_deriv_mul_real {F F' G G' : ℝ → ℝ}
    (hF' : Continuous F') (hG' : Continuous G')
    (hF : ∀ x : ℝ, HasDerivAt F (F' x) x) (hG : ∀ x : ℝ, HasDerivAt G (G' x) x)
    (hi1 : Integrable (fun x => F' x * G x) volume)
    (hi2 : Integrable (fun x => F x * G' x) volume)
    (hbot : Tendsto (fun x => F x * G x) atBot (𝓝 0))
    (htop : Tendsto (fun x => F x * G x) atTop (𝓝 0)) :
    ∫ x : ℝ, F' x * G x = - ∫ x : ℝ, F x * G' x := by
  have hFc : Continuous F := continuous_iff_continuousAt.mpr fun x => (hF x).continuousAt
  have hGc : Continuous G := continuous_iff_continuousAt.mpr fun x => (hG x).continuousAt
  have hsum : ∫ x : ℝ, (F' x * G x + F x * G' x) = 0 := by
    have h := eq_integral_of_hasDerivAt_of_tendsto (F := fun x => F x * G x)
      (f := fun x => F' x * G x + F x * G' x) (L := 0) (R := 0)
      ((hF'.mul hGc).add (hFc.mul hG')) (hi1.add hi2)
      (fun x => (hF x).mul (hG x)) hbot htop
    linarith
  rw [integral_add hi1 hi2] at hsum
  linarith

/-! ## 2. Standard 1D Gaussian PDF `gaussPdf`, CDF `gaussCdf`, and Inverse `gaussInv` -/

/-- Standard 1D Gaussian density `φ(x) = (1 / √(2π)) exp(-x² / 2)`. -/
noncomputable def gaussPdf (x : ℝ) : ℝ :=
  (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(x ^ 2) / 2)

/-- Standard 1D Gaussian CDF `Φ(x) = YuHalf.Cert.PhiReal x`. -/
noncomputable def gaussCdf (x : ℝ) : ℝ :=
  YuHalf.Cert.PhiReal x

lemma gaussPdf_pos (x : ℝ) : 0 < gaussPdf x := by
  unfold gaussPdf
  have hpi : 0 < 2 * Real.pi := by positivity
  positivity

lemma gaussPdf_neg (x : ℝ) : gaussPdf (-x) = gaussPdf x := by
  unfold gaussPdf; rw [neg_sq]

lemma gaussPdf_le_inv_sqrt_two_pi (x : ℝ) : gaussPdf x ≤ 1 / Real.sqrt (2 * Real.pi) := by
  unfold gaussPdf
  have hexp : Real.exp (-(x ^ 2) / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x])
  have hpos : 0 ≤ 1 / Real.sqrt (2 * Real.pi) := by positivity
  nlinarith

lemma gaussPdf_le_one (x : ℝ) : gaussPdf x ≤ 1 := by
  refine (gaussPdf_le_inv_sqrt_two_pi x).trans ?_
  have h1 : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  have h2 : (1 : ℝ) ≤ Real.sqrt (2 * Real.pi) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt h1
  exact (div_le_one (by positivity)).mpr h2

lemma continuous_gaussPdf : Continuous gaussPdf := by
  unfold gaussPdf; fun_prop

lemma hasDerivAt_gaussPdf (x : ℝ) : HasDerivAt gaussPdf (-x * gaussPdf x) x := by
  unfold gaussPdf
  have h1 : HasDerivAt (fun t : ℝ => -(t ^ 2) / 2) (-x) x := by
    refine (((hasDerivAt_pow 2 x).neg).div_const 2).congr_deriv ?_; ring
  exact (h1.exp.const_mul (1 / Real.sqrt (2 * Real.pi))).congr_deriv (by ring)

lemma integrable_gaussPdf : Integrable gaussPdf volume := by
  unfold gaussPdf
  have h : (fun x : ℝ => (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(x ^ 2) / 2)) =
      fun x : ℝ => (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(1 / 2 : ℝ) * x ^ 2) := by
    ext x; congr 2; ring
  rw [h]
  exact (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul _

lemma integral_gaussPdf : ∫ x : ℝ, gaussPdf x = 1 := by
  unfold gaussPdf
  rw [integral_const_mul]
  have h : (fun x : ℝ => Real.exp (-(x ^ 2) / 2)) =
      fun x : ℝ => Real.exp (-(1 / 2 : ℝ) * x ^ 2) := by
    ext x; congr 1; ring
  rw [h, integral_gaussian (1 / 2 : ℝ)]
  have hpi : Real.pi / (1 / 2 : ℝ) = 2 * Real.pi := by ring
  rw [hpi]
  have hsq : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp [hsq]

lemma gaussCdf_zero : gaussCdf 0 = 1 / 2 := by
  unfold gaussCdf YuHalf.Cert.PhiReal
  simp [YuHalf.Cert.erfcReal_zero]

lemma gaussCdf_neg (x : ℝ) : gaussCdf (-x) = 1 - gaussCdf x := by
  unfold gaussCdf YuHalf.Cert.PhiReal
  have h2 : (-(-x)) / Real.sqrt 2 = x / Real.sqrt 2 := by ring
  have h3 : -x / Real.sqrt 2 = -(x / Real.sqrt 2) := by ring
  rw [h2, h3, YuHalf.Cert.erfcReal_neg]
  ring

lemma hasDerivAt_gaussCdf (x : ℝ) : HasDerivAt gaussCdf (gaussPdf x) x := by
  unfold gaussCdf YuHalf.Cert.PhiReal gaussPdf
  have hlin : HasDerivAt (fun t : ℝ => -t / Real.sqrt 2) (-1 / Real.sqrt 2) x := by
    refine (((hasDerivAt_id x).neg).div_const (Real.sqrt 2)).congr_deriv ?_; ring
  have hcomp := (YuHalf.Cert.hasDerivAt_erfcReal (-x / Real.sqrt 2)).comp x hlin
  refine (hcomp.const_mul (1 / 2 : ℝ)).congr_deriv ?_
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hpow : (-x / Real.sqrt 2) ^ 2 = x ^ 2 / 2 := by
    rw [div_pow, neg_sq, hsq2]
  have hmul : Real.sqrt (2 * Real.pi) = Real.sqrt 2 * Real.sqrt Real.pi :=
    Real.sqrt_mul (by norm_num) Real.pi
  rw [hpow, hmul]
  have h2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hneg : -(x ^ 2 / 2) = -(x ^ 2) / 2 := by ring
  rw [hneg]
  field_simp [h2, hpi]

lemma continuous_gaussCdf : Continuous gaussCdf :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_gaussCdf x).continuousAt

lemma strictMono_gaussCdf : StrictMono gaussCdf :=
  strictMono_of_deriv_pos fun x => by
    rw [(hasDerivAt_gaussCdf x).deriv]; exact gaussPdf_pos x

lemma tendsto_gaussCdf_atBot : Tendsto gaussCdf atBot (𝓝 0) := by
  unfold gaussCdf YuHalf.Cert.PhiReal
  have harg : Tendsto (fun x : ℝ => -x / Real.sqrt 2) atBot atTop := by
    have h1 : Tendsto (fun x : ℝ => -x) atBot atTop := tendsto_neg_atBot_atTop
    have h2 : 0 < (Real.sqrt 2)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num))
    simpa [div_eq_mul_inv] using h1.atTop_mul_const h2
  have hcomp := YuHalf.Cert.tendsto_erfcReal_atTop.comp harg
  simpa [mul_zero] using hcomp.const_mul (1 / 2 : ℝ)

lemma tendsto_gaussCdf_atTop : Tendsto gaussCdf atTop (𝓝 1) := by
  have h : gaussCdf = fun x => 1 - gaussCdf (-x) := funext fun x => by
    rw [gaussCdf_neg]; ring
  rw [h]
  simpa [sub_zero] using tendsto_const_nhds.sub (tendsto_gaussCdf_atBot.comp tendsto_neg_atTop_atBot)

lemma gaussCdf_pos (x : ℝ) : 0 < gaussCdf x := by
  have hlt : gaussCdf (x - 1) < gaussCdf x := strictMono_gaussCdf (by linarith)
  have hle' : 0 ≤ gaussCdf (x - 1) := by
    have h := YuHalf.Cert.erfcReal_nonneg (-(x - 1) / Real.sqrt 2)
    unfold gaussCdf YuHalf.Cert.PhiReal; linarith
  linarith

lemma gaussCdf_lt_one (x : ℝ) : gaussCdf x < 1 := by
  have h := gaussCdf_pos (-x)
  rw [gaussCdf_neg] at h
  linarith

lemma gaussCdf_mem_Ioo (x : ℝ) : gaussCdf x ∈ Ioo (0 : ℝ) 1 :=
  ⟨gaussCdf_pos x, gaussCdf_lt_one x⟩

lemma gaussCdf_eq_integral_Iic (x : ℝ) : gaussCdf x = ∫ t in Iic x, gaussPdf t :=
  eq_integral_Iic_of_hasDerivAt_of_tendsto_atBot continuous_gaussPdf integrable_gaussPdf
    hasDerivAt_gaussCdf tendsto_gaussCdf_atBot x

/-- Inverse standard normal CDF `Φ⁻¹ : (0, 1) → ℝ`. -/
noncomputable def gaussInv (a : ℝ) : ℝ :=
  Function.invFun gaussCdf a

lemma gaussInv_gaussCdf (x : ℝ) : gaussInv (gaussCdf x) = x :=
  Function.leftInverse_invFun strictMono_gaussCdf.injective x

lemma exists_gaussCdf_eq {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) : ∃ x : ℝ, gaussCdf x = a := by
  obtain ⟨x₁, hx₁⟩ := (tendsto_gaussCdf_atBot.eventually (gt_mem_nhds ha0)).exists
  obtain ⟨x₂, hx₂⟩ := (tendsto_gaussCdf_atTop.eventually (lt_mem_nhds ha1)).exists
  have hxlt : x₁ ≤ x₂ := by
    by_contra h
    push Not at h
    have := strictMono_gaussCdf h
    linarith
  have hmem : a ∈ Icc (gaussCdf x₁) (gaussCdf x₂) := ⟨hx₁.le, hx₂.le⟩
  obtain ⟨x, _, hx⟩ := intermediate_value_Icc hxlt continuous_gaussCdf.continuousOn hmem
  exact ⟨x, hx⟩

lemma gaussCdf_gaussInv {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) : gaussCdf (gaussInv a) = a :=
  Function.invFun_eq (exists_gaussCdf_eq ha0 ha1)

lemma gaussInv_half : gaussInv (1 / 2) = 0 := by
  rw [← gaussCdf_zero, gaussInv_gaussCdf]

lemma gaussInv_one_sub {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) : gaussInv (1 - a) = -gaussInv a := by
  apply strictMono_gaussCdf.injective
  rw [gaussCdf_gaussInv (by linarith) (by linarith), gaussCdf_neg, gaussCdf_gaussInv ha0 ha1]

lemma strictMonoOn_gaussInv : StrictMonoOn gaussInv (Ioo (0 : ℝ) 1) := by
  intro a ha b hb hab
  by_contra h
  push Not at h
  have hle : gaussCdf (gaussInv b) ≤ gaussCdf (gaussInv a) := strictMono_gaussCdf.monotone h
  rw [gaussCdf_gaussInv ha.1 ha.2, gaussCdf_gaussInv hb.1 hb.2] at hle
  linarith

lemma continuousAt_gaussInv {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) : ContinuousAt gaussInv a := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  set x := gaussInv a
  have hlo : gaussCdf (x - ε) < a := by
    rw [← gaussCdf_gaussInv ha0 ha1]; exact strictMono_gaussCdf (by linarith)
  have hhi : a < gaussCdf (x + ε) := by
    rw [← gaussCdf_gaussInv ha0 ha1]; exact strictMono_gaussCdf (by linarith)
  set δ := min (a - gaussCdf (x - ε)) (gaussCdf (x + ε) - a)
  have hδ : 0 < δ := lt_min (by linarith) (by linarith)
  refine ⟨δ, hδ, fun b hb => ?_⟩
  rw [Real.dist_eq] at hb ⊢
  have hab := abs_lt.mp hb
  have hb_lo : gaussCdf (x - ε) < b := by
    linarith [min_le_left (a - gaussCdf (x - ε)) (gaussCdf (x + ε) - a)]
  have hb_hi : b < gaussCdf (x + ε) := by
    linarith [min_le_right (a - gaussCdf (x - ε)) (gaussCdf (x + ε) - a)]
  have hb0 : 0 < b := lt_trans (gaussCdf_pos _) hb_lo
  have hb1 : b < 1 := lt_trans hb_hi (gaussCdf_lt_one _)
  have hx1 : x - ε < gaussInv b := by
    rw [← gaussInv_gaussCdf (x - ε)]
    exact strictMonoOn_gaussInv (gaussCdf_mem_Ioo _) ⟨hb0, hb1⟩ hb_lo
  have hx2 : gaussInv b < x + ε := by
    rw [← gaussInv_gaussCdf (x + ε)]
    exact strictMonoOn_gaussInv ⟨hb0, hb1⟩ (gaussCdf_mem_Ioo _) hb_hi
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

lemma hasDerivAt_gaussInv {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    HasDerivAt gaussInv (1 / gaussPdf (gaussInv a)) a := by
  have hne : gaussPdf (gaussInv a) ≠ 0 := (gaussPdf_pos _).ne'
  have hinv : HasDerivAt gaussInv (gaussPdf (gaussInv a))⁻¹ a := by
    refine HasDerivAt.of_local_left_inverse (continuousAt_gaussInv ha0 ha1)
      (hasDerivAt_gaussCdf (gaussInv a)) hne ?_
    filter_upwards [Ioo_mem_nhds ha0 ha1] with b hb
    exact gaussCdf_gaussInv hb.1 hb.2
  simpa [one_div] using hinv

end YuQ9.Ell
