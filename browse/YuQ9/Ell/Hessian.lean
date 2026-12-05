/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/
import YuQ9.Ell.HessianCalc
import YuQ9.Ell.Borell2D

/-!
# `YuQ9.Ell.Hessian`: Lemma 6.2 Analytic Tail Bounds and Global Structural Consequences

Continuation of `YuQ9.Ell.HessianCalc`:
1. Lemma 6.2 (Part 2): Analytic tail bounds `T₁, T₂, T₃, T₃c, T₄`, `ellAtildeTail`,
   `ellCtildeLo`, `ellCtildeHi`, and `ellTail_hess_pos` on `R ≥ R₀ ≥ 1`.
2. Global Hessian positivity (`EllGlobalHessPos`) ⇒ quarter-domain symmetry reduction,
   strict `(a, b)` Hessian positivity, strict slope bounds `0 < F_a, F_b < 1`,
   `SeparatelyConvexOn01`, `SupermodularOn01`, and `CoordOneLipschitzOn01` for
   `ellF`, `ellPhiHat`, and `ellPhiHat - eps`.
3. Boundary values, symmetries, and Sheppard–Borell boundary-strip discharge for `ellPhiTilde`.
-/

namespace YuQ9.Ell

open Set Filter MeasureTheory
open scoped Topology

/-! ## 3. Lemma 6.2 (Part 2): Analytic Tail Bounds on `R ≥ R₀` -/

noncomputable def ellTailE0 (sp : EllSpec) (R₀ : ℝ) : ℝ :=
  Real.exp (-(R₀ - sp.d_ell))

noncomputable def ellTailS2 (sp : EllSpec) (R₀ : ℝ) : ℝ :=
  (|sp.a_u - sp.a_v| + (sp.a_u + sp.a_v)) / R₀

noncomputable def ellTailT1 (sp : EllSpec) (R₀ : ℝ) : ℝ :=
  (2 * (1 + sp.r_ell1) * ellDelta sp * Real.sqrt (sp.a_u + sp.a_v) /
    (Real.sqrt (2 * min sp.a_u sp.a_v) * (1 - sp.r_ell1 ^ 2))) * R₀ * ellTailE0 sp R₀

noncomputable def ellTailT2 (sp : EllSpec) (R₀ : ℝ) : ℝ :=
  (ellDelta sp ^ 2 * (sp.a_u + sp.a_v) / (1 - sp.r_ell1 ^ 2) ^ 2) *
    (sp.r_ell1 + ((2 * sp.r_ell1 + 1 + sp.r_ell1 ^ 2) / (4 * min sp.a_u sp.a_v)) * R₀ ^ 2) *
    ellTailE0 sp R₀ ^ 2

noncomputable def ellTailT3 (sp : EllSpec) (R₀ : ℝ) : ℝ :=
  ellDelta sp * (sp.a_u + sp.a_v) * (1 + 1 / R₀) * ellTailE0 sp R₀

noncomputable def ellTailT3c (sp : EllSpec) (R₀ : ℝ) : ℝ :=
  ellDelta sp * (sp.a_u + sp.a_v + ellTailS2 sp R₀) * ellTailE0 sp R₀

noncomputable def ellTailT4 (sp : EllSpec) (R₀ : ℝ) : ℝ :=
  (ellDelta sp * Real.sqrt (sp.a_u + sp.a_v) / Real.sqrt (2 * min sp.a_u sp.a_v)) *
    R₀ * ellTailE0 sp R₀

noncomputable def ellAtildeTail (sp : EllSpec) (R₀ : ℝ) : ℝ :=
  sp.r_ell0 - (ellTailT1 sp R₀ + ellTailT2 sp R₀ + ellTailT3 sp R₀ + ellTailT4 sp R₀)

noncomputable def ellCtildeLo (sp : EllSpec) (R₀ : ℝ) : ℝ :=
  1 - (ellTailT1 sp R₀ + ellTailT2 sp R₀ + ellTailT3c sp R₀)

noncomputable def ellCtildeHi (sp : EllSpec) (R₀ : ℝ) : ℝ :=
  1 + (ellTailT1 sp R₀ + ellTailT2 sp R₀ + ellTailT3c sp R₀)

private lemma mul_exp_neg_antitoneOn_Ici (d : ℝ) :
    AntitoneOn (fun R : ℝ => R * Real.exp (-(R - d))) (Ici 1) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ici 1) ?_ ?_ ?_
  · exact (continuous_id.mul (Real.continuous_exp.comp
      ((continuous_id.sub continuous_const).neg))).continuousOn
  · intro R _
    have hd : HasDerivAt (fun t : ℝ => t * Real.exp (-(t - d)))
        ((1 - R) * Real.exp (-(R - d))) R := by
      have hneg : HasDerivAt (fun t : ℝ => -(t - d)) (-1) R :=
        ((hasDerivAt_id R).sub_const d).neg
      have h1 : HasDerivAt (fun t : ℝ => Real.exp (-(t - d))) (-Real.exp (-(R - d))) R :=
        hneg.exp.congr_deriv (by ring)
      exact ((hasDerivAt_id R).mul h1).congr_deriv (by simp only [id_eq]; ring)
    exact hd.differentiableAt.differentiableWithinAt
  · intro R hR
    rw [interior_Ici] at hR
    have hd : HasDerivAt (fun t : ℝ => t * Real.exp (-(t - d)))
        ((1 - R) * Real.exp (-(R - d))) R := by
      have hneg : HasDerivAt (fun t : ℝ => -(t - d)) (-1) R :=
        ((hasDerivAt_id R).sub_const d).neg
      have h1 : HasDerivAt (fun t : ℝ => Real.exp (-(t - d))) (-Real.exp (-(R - d))) R :=
        hneg.exp.congr_deriv (by ring)
      exact ((hasDerivAt_id R).mul h1).congr_deriv (by simp only [id_eq]; ring)
    rw [hd.deriv]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith [Set.mem_Ioi.mp hR]) (Real.exp_pos _).le

private lemma sq_mul_exp_neg_two_antitoneOn_Ici (d : ℝ) :
    AntitoneOn (fun R : ℝ => R ^ 2 * Real.exp (-(R - d)) ^ 2) (Ici 1) := by
  have heq : (fun R : ℝ => R ^ 2 * Real.exp (-(R - d)) ^ 2) =
      fun R => (R * Real.exp (-(R - d))) ^ 2 := funext fun R => by ring
  rw [heq]
  intro R₁ hR₁ R₂ hR₂ hle
  have h1 := mul_exp_neg_antitoneOn_Ici d hR₁ hR₂ hle
  have hnn : 0 ≤ R₂ * Real.exp (-(R₂ - d)) :=
    mul_nonneg (by linarith [Set.mem_Ici.mp hR₂]) (Real.exp_pos _).le
  nlinarith

/-- Pointwise geometric inequalities on the elliptic cone `R = ellR sp x y`. -/
private lemma ell_geom_bounds {sp : EllSpec} (hsp : EllSpecValid sp) (x y : ℝ) :
    let R := ellR sp x y
    let ap := sp.a_u + sp.a_v
    let amin := min sp.a_u sp.a_v
    |ellSx sp x y| ≤ Real.sqrt ap ∧
    |ellSy sp x y| ≤ Real.sqrt ap ∧
    ellSx sp x y ^ 2 ≤ ap ∧
    ellSy sp x y ^ 2 ≤ ap ∧
    x ^ 2 + y ^ 2 ≤ R ^ 2 / (2 * amin) ∧
    |x| ≤ R / Real.sqrt (2 * amin) ∧
    |y| ≤ R / Real.sqrt (2 * amin) ∧
    |x * y| ≤ R ^ 2 / (4 * amin) ∧
    0 < ellSxx sp x y ∧ ellSxx sp x y ≤ ap / R ∧
    |ellSxy sp x y| ≤ (|sp.a_u - sp.a_v| + ap) / R := by
  dsimp only
  set R := ellR sp x y
  set ap := sp.a_u + sp.a_v
  set amin := min sp.a_u sp.a_v
  have hR : 0 < R := ellR_pos hsp.d_pos hsp.au_pos.le hsp.av_pos.le x y
  have hR2 : R ^ 2 = sp.a_u * (x + y) ^ 2 + sp.a_v * (x - y) ^ 2 + sp.d_ell ^ 2 :=
    ellR_sq hsp.au_pos.le hsp.av_pos.le x y
  have hap : 0 < ap := by linarith [hsp.au_pos, hsp.av_pos]
  have hamin : 0 < amin := lt_min hsp.au_pos hsp.av_pos
  have hsx2 : ellSx sp x y ^ 2 ≤ ap := by
    unfold ellSx; rw [div_pow, div_le_iff₀ (sq_pos_of_pos hR)]
    have hcs : (sp.a_u * (x + y) + sp.a_v * (x - y)) ^ 2 ≤
        ap * (sp.a_u * (x + y) ^ 2 + sp.a_v * (x - y) ^ 2) := by
      have hid : ap * (sp.a_u * (x + y) ^ 2 + sp.a_v * (x - y) ^ 2) -
          (sp.a_u * (x + y) + sp.a_v * (x - y)) ^ 2 =
          sp.a_u * sp.a_v * ((x + y) - (x - y)) ^ 2 := by dsimp [ap]; ring
      nlinarith [mul_nonneg (mul_nonneg hsp.au_pos.le hsp.av_pos.le) (sq_nonneg ((x + y) - (x - y)))]
    nlinarith [sq_nonneg sp.d_ell]
  have hsy2 : ellSy sp x y ^ 2 ≤ ap := by
    unfold ellSy; rw [div_pow, div_le_iff₀ (sq_pos_of_pos hR)]
    have hcs : (sp.a_u * (x + y) - sp.a_v * (x - y)) ^ 2 ≤
        ap * (sp.a_u * (x + y) ^ 2 + sp.a_v * (x - y) ^ 2) := by
      have hid : ap * (sp.a_u * (x + y) ^ 2 + sp.a_v * (x - y) ^ 2) -
          (sp.a_u * (x + y) - sp.a_v * (x - y)) ^ 2 =
          sp.a_u * sp.a_v * ((x + y) + (x - y)) ^ 2 := by dsimp [ap]; ring
      nlinarith [mul_nonneg (mul_nonneg hsp.au_pos.le hsp.av_pos.le) (sq_nonneg ((x + y) + (x - y)))]
    nlinarith [sq_nonneg sp.d_ell]
  have hsx_abs : |ellSx sp x y| ≤ Real.sqrt ap := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hsx2
  have hsy_abs : |ellSy sp x y| ≤ Real.sqrt ap := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hsy2
  have hxy2 : x ^ 2 + y ^ 2 ≤ R ^ 2 / (2 * amin) := by
    rw [le_div_iff₀ (by positivity : 0 < 2 * amin)]
    have h1 : amin ≤ sp.a_u := min_le_left _ _
    have h2 : amin ≤ sp.a_v := min_le_right _ _
    have h3 : (x ^ 2 + y ^ 2) * (2 * amin) = amin * (x + y) ^ 2 + amin * (x - y) ^ 2 := by ring
    nlinarith [sq_nonneg (x + y), sq_nonneg (x - y), sq_nonneg sp.d_ell]
  have hx_abs : |x| ≤ R / Real.sqrt (2 * amin) := by
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hR.le, ← Real.sqrt_div (sq_nonneg R)]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg y])
  have hy_abs : |y| ≤ R / Real.sqrt (2 * amin) := by
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hR.le, ← Real.sqrt_div (sq_nonneg R)]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg x])
  have hxy_abs : |x * y| ≤ R ^ 2 / (4 * amin) := by
    have h1 : |x * y| ≤ (x ^ 2 + y ^ 2) / 2 := by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg (x - y), sq_nonneg (x + y)]
    calc |x * y| ≤ (x ^ 2 + y ^ 2) / 2 := h1
      _ ≤ (R ^ 2 / (2 * amin)) / 2 := by linarith
      _ = R ^ 2 / (4 * amin) := by ring
  have hsxx_pos : 0 < ellSxx sp x y := by
    unfold ellSxx
    have hnum : 0 < 4 * sp.a_u * sp.a_v * y ^ 2 + (sp.a_u + sp.a_v) * sp.d_ell ^ 2 := by
      nlinarith [mul_nonneg (mul_nonneg hsp.au_pos.le hsp.av_pos.le) (sq_nonneg y),
        sq_pos_of_pos hsp.d_pos]
    exact div_pos hnum (pow_pos hR 3)
  have hsxx_le : ellSxx sp x y ≤ ap / R := by
    unfold ellSxx
    rw [div_le_div_iff₀ (pow_pos hR 3) hR]
    have hid : ap * R ^ 2 - (4 * sp.a_u * sp.a_v * y ^ 2 + ap * sp.d_ell ^ 2) =
        (ap * x + (sp.a_u - sp.a_v) * y) ^ 2 := by rw [hR2]; dsimp [ap]; ring
    have hle : 4 * sp.a_u * sp.a_v * y ^ 2 + ap * sp.d_ell ^ 2 ≤ ap * R ^ 2 := by
      linarith [sq_nonneg (ap * x + (sp.a_u - sp.a_v) * y)]
    have hR3 : R ^ 3 = R ^ 2 * R := by ring
    nlinarith [sq_pos_of_pos hR]
  have hsxy_le : |ellSxy sp x y| ≤ (|sp.a_u - sp.a_v| + ap) / R := by
    unfold ellSxy
    rw [abs_div, abs_of_pos (pow_pos hR 3), div_le_div_iff₀ (pow_pos hR 3) hR]
    have h1 : 4 * sp.a_u * sp.a_v * |x * y| ≤ ap * (sp.a_u * (x + y) ^ 2 + sp.a_v * (x - y) ^ 2) := by
      have ha : 4 * |x * y| ≤ (x + y) ^ 2 + (x - y) ^ 2 := by
        rw [show 4 * |x * y| = |4 * (x * y)| by
          rw [abs_mul (4 : ℝ) (x * y), abs_of_pos (by norm_num : (0 : ℝ) < 4)]]
        rw [abs_le]; constructor <;> nlinarith [sq_nonneg (x - y), sq_nonneg (x + y)]
      have hb : sp.a_u * sp.a_v * ((x + y) ^ 2 + (x - y) ^ 2) ≤
          ap * (sp.a_u * (x + y) ^ 2 + sp.a_v * (x - y) ^ 2) := by
        have : ap * (sp.a_u * (x + y) ^ 2 + sp.a_v * (x - y) ^ 2) -
            sp.a_u * sp.a_v * ((x + y) ^ 2 + (x - y) ^ 2) =
            sp.a_u ^ 2 * (x + y) ^ 2 + sp.a_v ^ 2 * (x - y) ^ 2 := by dsimp [ap]; ring
        nlinarith [sq_nonneg (sp.a_u * (x + y)), sq_nonneg (sp.a_v * (x - y))]
      have h4 : 4 * sp.a_u * sp.a_v * |x * y| ≤ sp.a_u * sp.a_v * ((x + y) ^ 2 + (x - y) ^ 2) := by
        rw [show 4 * sp.a_u * sp.a_v * |x * y| = (sp.a_u * sp.a_v) * (4 * |x * y|) by ring]
        exact mul_le_mul_of_nonneg_left ha (mul_nonneg hsp.au_pos.le hsp.av_pos.le)
      linarith
    have h2 : |-4 * sp.a_u * sp.a_v * x * y + (sp.a_u - sp.a_v) * sp.d_ell ^ 2| ≤
        (|sp.a_u - sp.a_v| + ap) * R ^ 2 := by
      have htri := abs_add_le (-4 * sp.a_u * sp.a_v * x * y) ((sp.a_u - sp.a_v) * sp.d_ell ^ 2)
      have h4pos : 0 < 4 * sp.a_u * sp.a_v := by
        have := hsp.au_pos; have := hsp.av_pos; positivity
      have ha1 : |-4 * sp.a_u * sp.a_v * x * y| = 4 * sp.a_u * sp.a_v * |x * y| := by
        rw [show -4 * sp.a_u * sp.a_v * x * y = -(4 * sp.a_u * sp.a_v) * (x * y) by ring,
          abs_mul, abs_neg, abs_of_pos h4pos]
      have ha2 : |(sp.a_u - sp.a_v) * sp.d_ell ^ 2| = |sp.a_u - sp.a_v| * sp.d_ell ^ 2 := by
        rw [abs_mul, abs_of_pos (sq_pos_of_pos hsp.d_pos)]
      have hd_le : sp.d_ell ^ 2 ≤ R ^ 2 := by
        rw [hR2]; nlinarith [mul_nonneg hsp.au_pos.le (sq_nonneg (x + y)),
          mul_nonneg hsp.av_pos.le (sq_nonneg (x - y))]
      have hq_le : sp.a_u * (x + y) ^ 2 + sp.a_v * (x - y) ^ 2 ≤ R ^ 2 := by
        rw [hR2]; linarith [sq_nonneg sp.d_ell]
      have h3 : 4 * sp.a_u * sp.a_v * |x * y| ≤ ap * R ^ 2 :=
        le_trans h1 (mul_le_mul_of_nonneg_left hq_le hap.le)
      have h4 : |sp.a_u - sp.a_v| * sp.d_ell ^ 2 ≤ |sp.a_u - sp.a_v| * R ^ 2 :=
        mul_le_mul_of_nonneg_left hd_le (abs_nonneg _)
      rw [ha1, ha2] at htri
      linarith
    calc |-4 * sp.a_u * sp.a_v * x * y + (sp.a_u - sp.a_v) * sp.d_ell ^ 2| * R
        ≤ (|sp.a_u - sp.a_v| + ap) * R ^ 2 * R := mul_le_mul_of_nonneg_right h2 hR.le
      _ = (|sp.a_u - sp.a_v| + ap) * R ^ 3 := by ring
  exact ⟨hsx_abs, hsy_abs, hsx2, hsy2, hxy2, hx_abs, hy_abs, hxy_abs, hsxx_pos, hsxx_le, hsxy_le⟩

private lemma ellXp_abs_le {sp : EllSpec} (hsp : EllSpecValid sp) (x y : ℝ) :
    |ellXp sp x y| ≤
      ((1 + sp.r_ell1) / (Real.sqrt (2 * min sp.a_u sp.a_v) * (1 - sp.r_ell1 ^ 2))) * ellR sp x y := by
  set R := ellR sp x y
  set amin := min sp.a_u sp.a_v
  set smin2 := 1 - sp.r_ell1 ^ 2
  set ρ := ellRho sp x y
  have hR_pos : 0 < R := ellR_pos hsp.d_pos hsp.au_pos.le hsp.av_pos.le x y
  have hamin : 0 < amin := lt_min hsp.au_pos hsp.av_pos
  have hr1_pos : 0 < sp.r_ell1 := lt_trans hsp.r0_pos hsp.r0_lt_r1
  have hsmin2 : 0 < smin2 := by nlinarith [hsp.r0_pos, hsp.r0_lt_r1, hsp.r1_lt_one]
  have hρ_mem := ellRho_mem_Icc hsp.r0_lt_r1.le hsp.au_pos.le hsp.av_pos.le hsp.d_pos.le x y
  have hρ_pos : 0 < ρ := lt_of_lt_of_le hsp.r0_pos hρ_mem.1
  have hρ_le : ρ ≤ sp.r_ell1 := hρ_mem.2
  have hs2_ge : smin2 ≤ 1 - ρ ^ 2 := by dsimp [smin2]; nlinarith
  have hs2_pos : 0 < 1 - ρ ^ 2 := lt_of_lt_of_le hsmin2 hs2_ge
  obtain ⟨_, _, _, _, _, hx_abs, hy_abs, _, _, _, _⟩ := ell_geom_bounds hsp x y
  unfold ellXp
  rw [abs_div, abs_of_pos hs2_pos]
  have hnum : |x + ρ * y| ≤ (1 + sp.r_ell1) * (R / Real.sqrt (2 * amin)) := by
    calc |x + ρ * y| ≤ |x| + |ρ * y| := abs_add_le _ _
      _ = |x| + ρ * |y| := by rw [abs_mul, abs_of_pos hρ_pos]
      _ ≤ R / Real.sqrt (2 * amin) + sp.r_ell1 * (R / Real.sqrt (2 * amin)) := by
          nlinarith [div_nonneg hR_pos.le (Real.sqrt_nonneg (2 * amin))]
      _ = (1 + sp.r_ell1) * (R / Real.sqrt (2 * amin)) := by ring
  calc |x + ρ * y| / (1 - ρ ^ 2)
      ≤ ((1 + sp.r_ell1) * (R / Real.sqrt (2 * amin))) / smin2 :=
        div_le_div₀ (by positivity) hnum hsmin2 hs2_ge
    _ = ((1 + sp.r_ell1) / (Real.sqrt (2 * amin) * smin2)) * R := by
        rw [← mul_div_assoc, div_div, mul_div_right_comm]

private lemma ellK_abs_le {sp : EllSpec} (hsp : EllSpecValid sp) (x y : ℝ) :
    |ellK sp x y| ≤
      (1 / (1 - sp.r_ell1 ^ 2) ^ 2) *
        (sp.r_ell1 + ((2 * sp.r_ell1 + 1 + sp.r_ell1 ^ 2) / (4 * min sp.a_u sp.a_v)) *
          ellR sp x y ^ 2) := by
  set R := ellR sp x y
  set amin := min sp.a_u sp.a_v
  set smin2 := 1 - sp.r_ell1 ^ 2
  set ρ := ellRho sp x y
  have hamin : 0 < amin := lt_min hsp.au_pos hsp.av_pos
  have hr1_pos : 0 < sp.r_ell1 := lt_trans hsp.r0_pos hsp.r0_lt_r1
  have hsmin2 : 0 < smin2 := by nlinarith [hsp.r0_pos, hsp.r0_lt_r1, hsp.r1_lt_one]
  have hρ_mem := ellRho_mem_Icc hsp.r0_lt_r1.le hsp.au_pos.le hsp.av_pos.le hsp.d_pos.le x y
  have hρ_pos : 0 < ρ := lt_of_lt_of_le hsp.r0_pos hρ_mem.1
  have hρ_le : ρ ≤ sp.r_ell1 := hρ_mem.2
  have hs2_ge : smin2 ≤ 1 - ρ ^ 2 := by dsimp [smin2]; nlinarith
  have hs2_pos : 0 < 1 - ρ ^ 2 := lt_of_lt_of_le hsmin2 hs2_ge
  obtain ⟨_, _, _, _, hxy2, _, _, hxy_abs, _, _, _⟩ := ell_geom_bounds hsp x y
  unfold ellK
  rw [abs_div, abs_of_pos (sq_pos_of_pos hs2_pos)]
  have hnum : |ρ * (1 - ρ ^ 2) - ρ * (x ^ 2 + y ^ 2) - (1 + ρ ^ 2) * x * y| ≤
      sp.r_ell1 + ((2 * sp.r_ell1 + 1 + sp.r_ell1 ^ 2) / (4 * amin)) * R ^ 2 := by
    have h1 : |ρ * (1 - ρ ^ 2)| ≤ sp.r_ell1 := by
      rw [abs_of_pos (mul_pos hρ_pos hs2_pos)]; nlinarith [sq_nonneg ρ]
    have h2 : |ρ * (x ^ 2 + y ^ 2)| ≤ sp.r_ell1 * (R ^ 2 / (2 * amin)) := by
      rw [abs_mul, abs_of_pos hρ_pos, abs_of_nonneg (by positivity)]
      exact mul_le_mul hρ_le hxy2 (by positivity) (by linarith)
    have h3 : |(1 + ρ ^ 2) * x * y| ≤ (1 + sp.r_ell1 ^ 2) * (R ^ 2 / (4 * amin)) := by
      rw [show (1 + ρ ^ 2) * x * y = (1 + ρ ^ 2) * (x * y) by ring,
        abs_mul, abs_of_pos (by positivity)]
      exact mul_le_mul (by nlinarith) hxy_abs (abs_nonneg _) (by positivity)
    have htri : |ρ * (1 - ρ ^ 2) - ρ * (x ^ 2 + y ^ 2) - (1 + ρ ^ 2) * x * y| ≤
        |ρ * (1 - ρ ^ 2)| + |ρ * (x ^ 2 + y ^ 2)| + |(1 + ρ ^ 2) * x * y| := by
      have ha := abs_sub (ρ * (1 - ρ ^ 2) - ρ * (x ^ 2 + y ^ 2)) ((1 + ρ ^ 2) * x * y)
      have hb := abs_sub (ρ * (1 - ρ ^ 2)) (ρ * (x ^ 2 + y ^ 2))
      linarith
    have hrhs : sp.r_ell1 + sp.r_ell1 * (R ^ 2 / (2 * amin)) +
        (1 + sp.r_ell1 ^ 2) * (R ^ 2 / (4 * amin)) =
        sp.r_ell1 + ((2 * sp.r_ell1 + 1 + sp.r_ell1 ^ 2) / (4 * amin)) * R ^ 2 := by ring
    linarith
  have hs4 : smin2 ^ 2 ≤ (1 - ρ ^ 2) ^ 2 := sq_le_sq' (by linarith) hs2_ge
  calc |ρ * (1 - ρ ^ 2) - ρ * (x ^ 2 + y ^ 2) - (1 + ρ ^ 2) * x * y| / (1 - ρ ^ 2) ^ 2
      ≤ (sp.r_ell1 + ((2 * sp.r_ell1 + 1 + sp.r_ell1 ^ 2) / (4 * amin)) * R ^ 2) / smin2 ^ 2 :=
        div_le_div₀ (by positivity) hnum (sq_pos_of_pos hsmin2) hs4
    _ = _ := by ring

/-- **Lemma 6.2 (Analytic Tail for `Ã`)**: for `R₀ ≥ 1` and every `(x, y)` with `ellR sp x y ≥ R₀`,
`ellAtildeTail sp R₀ ≤ ellAtilde sp x y`. -/
theorem ellAtildeTail_le_ellAtilde {sp : EllSpec} (hsp : EllSpecValid sp) {R₀ : ℝ} (hR₀ : 1 ≤ R₀)
    {x y : ℝ} (hR : R₀ ≤ ellR sp x y) :
    ellAtildeTail sp R₀ ≤ ellAtilde sp x y := by
  set R := ellR sp x y
  set ap := sp.a_u + sp.a_v
  set amin := min sp.a_u sp.a_v
  set smin2 := 1 - sp.r_ell1 ^ 2
  set E := Real.exp (-(R - sp.d_ell))
  set E₀ := ellTailE0 sp R₀
  set δ := ellDelta sp
  have hR_pos : 0 < R := lt_of_lt_of_le (by linarith) hR
  have hR₀_pos : 0 < R₀ := by linarith
  have hap : 0 < ap := by linarith [hsp.au_pos, hsp.av_pos]
  have hamin : 0 < amin := lt_min hsp.au_pos hsp.av_pos
  have hδ : 0 < δ := hsp.delta_pos
  have hr1_pos : 0 < sp.r_ell1 := lt_trans hsp.r0_pos hsp.r0_lt_r1
  have hsmin2 : 0 < smin2 := by nlinarith [hsp.r0_pos, hsp.r0_lt_r1, hsp.r1_lt_one]
  have hE_pos : 0 < E := Real.exp_pos _
  have hE₀_pos : 0 < E₀ := Real.exp_pos _
  have hE_le : E ≤ E₀ := Real.exp_le_exp.mpr (by linarith)
  have hRE_le : R * E ≤ R₀ * E₀ :=
    mul_exp_neg_antitoneOn_Ici sp.d_ell hR₀ (le_trans hR₀ hR) hR
  have hR2E2_le : R ^ 2 * E ^ 2 ≤ R₀ ^ 2 * E₀ ^ 2 :=
    sq_mul_exp_neg_two_antitoneOn_Ici sp.d_ell hR₀ (le_trans hR₀ hR) hR
  obtain ⟨hsx_abs, _, hsx2, _, _, hx_abs, _, _, hsxx_pos, hsxx_le, _⟩ :=
    ell_geom_bounds hsp x y
  have hxp_le : |ellXp sp x y| ≤ ((1 + sp.r_ell1) / (Real.sqrt (2 * amin) * smin2)) * R :=
    ellXp_abs_le hsp x y
  have hK_le : |ellK sp x y| ≤
      (1 / smin2 ^ 2) * (sp.r_ell1 + ((2 * sp.r_ell1 + 1 + sp.r_ell1 ^ 2) / (4 * amin)) * R ^ 2) :=
    ellK_abs_le hsp x y
  -- Bound the four individual perturbation terms by T₁, T₂, T₃, T₄!
  have hT1 : |ellDex sp x y * (2 * ellXp sp x y * ellSx sp x y)| ≤ ellTailT1 sp R₀ := by
    have hdex : ellDex sp x y = δ * E := rfl
    rw [hdex, abs_mul, abs_of_pos (mul_pos hδ hE_pos), abs_mul, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc δ * E * (2 * |ellXp sp x y| * |ellSx sp x y|)
        ≤ δ * E * (2 * (((1 + sp.r_ell1) / (Real.sqrt (2 * amin) * smin2)) * R) * Real.sqrt ap) := by
          gcongr
      _ = (2 * (1 + sp.r_ell1) * δ * Real.sqrt ap / (Real.sqrt (2 * amin) * smin2)) * (R * E) := by ring
      _ ≤ (2 * (1 + sp.r_ell1) * δ * Real.sqrt ap / (Real.sqrt (2 * amin) * smin2)) * (R₀ * E₀) := by
          gcongr
      _ = ellTailT1 sp R₀ := by unfold ellTailT1; dsimp only [ap, amin, smin2, δ, E₀]; ring
  have hT2 : |ellDex sp x y * (ellK sp x y * ellDex sp x y * ellSx sp x y ^ 2)| ≤ ellTailT2 sp R₀ := by
    have hdex : ellDex sp x y = δ * E := rfl
    rw [hdex, show δ * E * (ellK sp x y * (δ * E) * ellSx sp x y ^ 2) =
      (δ ^ 2 * E ^ 2 * ellSx sp x y ^ 2) * ellK sp x y by ring,
      abs_mul, abs_of_nonneg (by positivity)]
    have hE2 : E ^ 2 ≤ E₀ ^ 2 := sq_le_sq' (by linarith) hE_le
    calc δ ^ 2 * E ^ 2 * ellSx sp x y ^ 2 * |ellK sp x y|
        ≤ δ ^ 2 * E ^ 2 * ap *
          ((1 / smin2 ^ 2) * (sp.r_ell1 + ((2 * sp.r_ell1 + 1 + sp.r_ell1 ^ 2) / (4 * amin)) * R ^ 2)) := by
          gcongr
      _ = (δ ^ 2 * ap / smin2 ^ 2) *
          (sp.r_ell1 * E ^ 2 + ((2 * sp.r_ell1 + 1 + sp.r_ell1 ^ 2) / (4 * amin)) * (R ^ 2 * E ^ 2)) := by
          ring
      _ ≤ (δ ^ 2 * ap / smin2 ^ 2) *
          (sp.r_ell1 * E₀ ^ 2 + ((2 * sp.r_ell1 + 1 + sp.r_ell1 ^ 2) / (4 * amin)) * (R₀ ^ 2 * E₀ ^ 2)) := by
          gcongr
      _ = ellTailT2 sp R₀ := by unfold ellTailT2; dsimp only [ap, amin, smin2, δ, E₀]; ring
  have hT3 : |ellDex sp x y * (ellSx sp x y ^ 2 - ellSxx sp x y)| ≤ ellTailT3 sp R₀ := by
    have hdex : ellDex sp x y = δ * E := rfl
    rw [hdex, abs_mul, abs_of_pos (mul_pos hδ hE_pos)]
    have hdiff : |ellSx sp x y ^ 2 - ellSxx sp x y| ≤ ap * (1 + 1 / R₀) := by
      have h1 : |ellSx sp x y ^ 2 - ellSxx sp x y| ≤ ellSx sp x y ^ 2 + ellSxx sp x y := by
        have := abs_sub (ellSx sp x y ^ 2) (ellSxx sp x y)
        rwa [abs_of_nonneg (sq_nonneg (ellSx sp x y)), abs_of_pos hsxx_pos] at this
      have h2 : ap / R ≤ ap / R₀ := div_le_div_of_nonneg_left hap.le hR₀_pos hR
      calc |ellSx sp x y ^ 2 - ellSxx sp x y| ≤ ap + ap / R := by linarith
        _ ≤ ap + ap / R₀ := by linarith
        _ = ap * (1 + 1 / R₀) := by ring
    calc δ * E * |ellSx sp x y ^ 2 - ellSxx sp x y|
        ≤ δ * E₀ * (ap * (1 + 1 / R₀)) := by gcongr
      _ = ellTailT3 sp R₀ := by unfold ellTailT3; dsimp only [ap, δ, E₀]; ring
  have hT4 : |ellDex sp x y * (x * ellSx sp x y)| ≤ ellTailT4 sp R₀ := by
    have hdex : ellDex sp x y = δ * E := rfl
    rw [hdex, abs_mul, abs_of_pos (mul_pos hδ hE_pos), abs_mul]
    calc δ * E * (|x| * |ellSx sp x y|)
        ≤ δ * E * ((R / Real.sqrt (2 * amin)) * Real.sqrt ap) := by gcongr
      _ = (δ * Real.sqrt ap / Real.sqrt (2 * amin)) * (R * E) := by ring
      _ ≤ (δ * Real.sqrt ap / Real.sqrt (2 * amin)) * (R₀ * E₀) := by gcongr
      _ = ellTailT4 sp R₀ := by unfold ellTailT4; dsimp only [ap, amin, δ, E₀]; ring
  -- Assemble `ellAtilde ≥ ellAtildeTail`:
  unfold ellAtilde ellAtildeTail
  have hdex_pos : 0 ≤ ellDex sp x y := mul_nonneg hδ.le hE_pos.le
  have h1 := (abs_le.mp hT1).2
  have h2 := (abs_le.mp hT2).2
  have h3 := (abs_le.mp hT3).2
  have h4 := (abs_le.mp hT4).1
  have hrew : ellDex sp x y * (1 - (2 * ellXp sp x y - x) * ellSx sp x y -
      (ellSx sp x y ^ 2 - ellSxx sp x y) - ellK sp x y * ellDex sp x y * ellSx sp x y ^ 2) =
      ellDex sp x y - ellDex sp x y * (2 * ellXp sp x y * ellSx sp x y) +
      ellDex sp x y * (x * ellSx sp x y) -
      ellDex sp x y * (ellSx sp x y ^ 2 - ellSxx sp x y) -
      ellDex sp x y * (ellK sp x y * ellDex sp x y * ellSx sp x y ^ 2) := by ring
  linarith

/-- **Lemma 6.2 (Analytic Tail for `B̃`)**: for `R₀ ≥ 1` and `ellR sp x y ≥ R₀`,
`ellAtildeTail sp R₀ ≤ ellBtilde sp x y`. -/
theorem ellAtildeTail_le_ellBtilde {sp : EllSpec} (hsp : EllSpecValid sp) {R₀ : ℝ} (hR₀ : 1 ≤ R₀)
    {x y : ℝ} (hR : R₀ ≤ ellR sp x y) :
    ellAtildeTail sp R₀ ≤ ellBtilde sp x y := by
  rw [ellBtilde_eq_ellAtilde_swap]
  exact ellAtildeTail_le_ellAtilde hsp hR₀ (by rwa [ellR_symm])

/-- **Lemma 6.2 (Analytic Tail for `C̃`)**: for `R₀ ≥ 1` and `ellR sp x y ≥ R₀`,
`|ellCtilde sp x y - 1| ≤ T₁ + T₂ + T₃c`. -/
theorem abs_ellCtilde_sub_one_le {sp : EllSpec} (hsp : EllSpecValid sp) {R₀ : ℝ} (hR₀ : 1 ≤ R₀)
    {x y : ℝ} (hR : R₀ ≤ ellR sp x y) :
    |ellCtilde sp x y - 1| ≤ ellTailT1 sp R₀ + ellTailT2 sp R₀ + ellTailT3c sp R₀ := by
  set R := ellR sp x y
  set ap := sp.a_u + sp.a_v
  set amin := min sp.a_u sp.a_v
  set smin2 := 1 - sp.r_ell1 ^ 2
  set E := Real.exp (-(R - sp.d_ell))
  set E₀ := ellTailE0 sp R₀
  set δ := ellDelta sp
  have hR_pos : 0 < R := lt_of_lt_of_le (by linarith) hR
  have hR₀_pos : 0 < R₀ := by linarith
  have hap : 0 < ap := by linarith [hsp.au_pos, hsp.av_pos]
  have hamin : 0 < amin := lt_min hsp.au_pos hsp.av_pos
  have hδ : 0 < δ := hsp.delta_pos
  have hr1_pos : 0 < sp.r_ell1 := lt_trans hsp.r0_pos hsp.r0_lt_r1
  have hsmin2 : 0 < smin2 := by nlinarith [hsp.r0_pos, hsp.r0_lt_r1, hsp.r1_lt_one]
  have hE_pos : 0 < E := Real.exp_pos _
  have hE₀_pos : 0 < E₀ := Real.exp_pos _
  have hE_le : E ≤ E₀ := Real.exp_le_exp.mpr (by linarith)
  have hRE_le : R * E ≤ R₀ * E₀ :=
    mul_exp_neg_antitoneOn_Ici sp.d_ell hR₀ (le_trans hR₀ hR) hR
  have hR2E2_le : R ^ 2 * E ^ 2 ≤ R₀ ^ 2 * E₀ ^ 2 :=
    sq_mul_exp_neg_two_antitoneOn_Ici sp.d_ell hR₀ (le_trans hR₀ hR) hR
  obtain ⟨hsx_abs, hsy_abs, _, _, _, _, _, _, _, _, hsxy_le⟩ :=
    ell_geom_bounds hsp x y
  have hxp_le : |ellXp sp x y| ≤ ((1 + sp.r_ell1) / (Real.sqrt (2 * amin) * smin2)) * R :=
    ellXp_abs_le hsp x y
  have hyp_le : |ellYp sp x y| ≤ ((1 + sp.r_ell1) / (Real.sqrt (2 * amin) * smin2)) * R := by
    rw [ellYp_eq_ellXp_swap]
    simpa [R, ellR_symm] using ellXp_abs_le hsp y x
  have hK_le : |ellK sp x y| ≤
      (1 / smin2 ^ 2) * (sp.r_ell1 + ((2 * sp.r_ell1 + 1 + sp.r_ell1 ^ 2) / (4 * amin)) * R ^ 2) :=
    ellK_abs_le hsp x y
  have hsxsy : |ellSx sp x y * ellSy sp x y| ≤ ap := by
    rw [abs_mul]
    calc |ellSx sp x y| * |ellSy sp x y| ≤ Real.sqrt ap * Real.sqrt ap :=
          mul_le_mul hsx_abs hsy_abs (abs_nonneg _) (Real.sqrt_nonneg _)
      _ = ap := Real.mul_self_sqrt hap.le
  have hT1 : |ellDex sp x y * (-ellXp sp x y * ellSy sp x y - ellYp sp x y * ellSx sp x y)| ≤
      ellTailT1 sp R₀ := by
    have hdex : ellDex sp x y = δ * E := rfl
    rw [hdex, abs_mul, abs_of_pos (mul_pos hδ hE_pos)]
    have hsum : |-ellXp sp x y * ellSy sp x y - ellYp sp x y * ellSx sp x y| ≤
        2 * (((1 + sp.r_ell1) / (Real.sqrt (2 * amin) * smin2)) * R) * Real.sqrt ap := by
      have htri : |-ellXp sp x y * ellSy sp x y - ellYp sp x y * ellSx sp x y| ≤
          |ellXp sp x y| * |ellSy sp x y| + |ellYp sp x y| * |ellSx sp x y| := by
        have := abs_sub (-ellXp sp x y * ellSy sp x y) (ellYp sp x y * ellSx sp x y)
        rwa [abs_mul, abs_neg, abs_mul] at this
      have h1 : |ellXp sp x y| * |ellSy sp x y| ≤
          (((1 + sp.r_ell1) / (Real.sqrt (2 * amin) * smin2)) * R) * Real.sqrt ap :=
        mul_le_mul hxp_le hsy_abs (abs_nonneg _) (by positivity)
      have h2 : |ellYp sp x y| * |ellSx sp x y| ≤
          (((1 + sp.r_ell1) / (Real.sqrt (2 * amin) * smin2)) * R) * Real.sqrt ap :=
        mul_le_mul hyp_le hsx_abs (abs_nonneg _) (by positivity)
      linarith
    calc δ * E * |-ellXp sp x y * ellSy sp x y - ellYp sp x y * ellSx sp x y|
        ≤ δ * E * (2 * (((1 + sp.r_ell1) / (Real.sqrt (2 * amin) * smin2)) * R) * Real.sqrt ap) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = (2 * (1 + sp.r_ell1) * δ * Real.sqrt ap / (Real.sqrt (2 * amin) * smin2)) * (R * E) := by ring
      _ ≤ (2 * (1 + sp.r_ell1) * δ * Real.sqrt ap / (Real.sqrt (2 * amin) * smin2)) * (R₀ * E₀) :=
          mul_le_mul_of_nonneg_left hRE_le (by positivity)
      _ = ellTailT1 sp R₀ := by unfold ellTailT1; dsimp only [ap, amin, smin2, δ, E₀]; ring
  have hT2 : |ellDex sp x y * (ellK sp x y * ellDex sp x y * (ellSx sp x y * ellSy sp x y))| ≤
      ellTailT2 sp R₀ := by
    have hdex : ellDex sp x y = δ * E := rfl
    rw [hdex, show δ * E * (ellK sp x y * (δ * E) * (ellSx sp x y * ellSy sp x y)) =
      (δ ^ 2 * E ^ 2) * (ellSx sp x y * ellSy sp x y) * ellK sp x y by ring,
      abs_mul, abs_mul, abs_of_nonneg (by positivity)]
    have hE2 : E ^ 2 ≤ E₀ ^ 2 := sq_le_sq' (by linarith) hE_le
    calc δ ^ 2 * E ^ 2 * |ellSx sp x y * ellSy sp x y| * |ellK sp x y|
        ≤ δ ^ 2 * E ^ 2 * ap *
          ((1 / smin2 ^ 2) * (sp.r_ell1 + ((2 * sp.r_ell1 + 1 + sp.r_ell1 ^ 2) / (4 * amin)) * R ^ 2)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hsxsy (by positivity)) hK_le (abs_nonneg _) (by positivity)
      _ = (δ ^ 2 * ap / smin2 ^ 2) *
          (sp.r_ell1 * E ^ 2 + ((2 * sp.r_ell1 + 1 + sp.r_ell1 ^ 2) / (4 * amin)) * (R ^ 2 * E ^ 2)) := by
          ring
      _ ≤ (δ ^ 2 * ap / smin2 ^ 2) *
          (sp.r_ell1 * E₀ ^ 2 + ((2 * sp.r_ell1 + 1 + sp.r_ell1 ^ 2) / (4 * amin)) * (R₀ ^ 2 * E₀ ^ 2)) :=
          mul_le_mul_of_nonneg_left
            (add_le_add (mul_le_mul_of_nonneg_left hE2 hr1_pos.le)
              (mul_le_mul_of_nonneg_left hR2E2_le (by positivity))) (by positivity)
      _ = ellTailT2 sp R₀ := by unfold ellTailT2; dsimp only [ap, amin, smin2, δ, E₀]; ring
  have hT3c : |ellDex sp x y * (ellSx sp x y * ellSy sp x y - ellSxy sp x y)| ≤ ellTailT3c sp R₀ := by
    have hdex : ellDex sp x y = δ * E := rfl
    rw [hdex, abs_mul, abs_of_pos (mul_pos hδ hE_pos)]
    have hdiff : |ellSx sp x y * ellSy sp x y - ellSxy sp x y| ≤ ap + ellTailS2 sp R₀ := by
      have h1 := abs_sub (ellSx sp x y * ellSy sp x y) (ellSxy sp x y)
      have h2 : (|sp.a_u - sp.a_v| + ap) / R ≤ ellTailS2 sp R₀ := by
        unfold ellTailS2
        exact div_le_div_of_nonneg_left (by positivity) hR₀_pos hR
      linarith
    calc δ * E * |ellSx sp x y * ellSy sp x y - ellSxy sp x y|
        ≤ δ * E₀ * (ap + ellTailS2 sp R₀) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hE_le hδ.le) hdiff (abs_nonneg _) (by positivity)
      _ = ellTailT3c sp R₀ := by unfold ellTailT3c; dsimp only [ap, δ, E₀]; ring
  unfold ellCtilde
  have hrew : 1 + ellDex sp x y * (-ellXp sp x y * ellSy sp x y - ellYp sp x y * ellSx sp x y -
      (ellSx sp x y * ellSy sp x y - ellSxy sp x y) -
      ellK sp x y * ellDex sp x y * ellSx sp x y * ellSy sp x y) - 1 =
      ellDex sp x y * (-ellXp sp x y * ellSy sp x y - ellYp sp x y * ellSx sp x y) -
      ellDex sp x y * (ellSx sp x y * ellSy sp x y - ellSxy sp x y) -
      ellDex sp x y * (ellK sp x y * ellDex sp x y * (ellSx sp x y * ellSy sp x y)) := by ring
  rw [hrew]
  have htri1 := abs_sub
    (ellDex sp x y * (-ellXp sp x y * ellSy sp x y - ellYp sp x y * ellSx sp x y) -
      ellDex sp x y * (ellSx sp x y * ellSy sp x y - ellSxy sp x y))
    (ellDex sp x y * (ellK sp x y * ellDex sp x y * (ellSx sp x y * ellSy sp x y)))
  have htri2 := abs_sub
    (ellDex sp x y * (-ellXp sp x y * ellSy sp x y - ellYp sp x y * ellSx sp x y))
    (ellDex sp x y * (ellSx sp x y * ellSy sp x y - ellSxy sp x y))
  linarith

/-- Analytic tail discharge criterion (`verify_ell_global_hess` Part 1):
if `Ã_tail > 0`, `C̃_lo > 0`, and `Ã_tail² > r² C̃_hi²`, then global Hessian positivity
holds at every `(x, y)` with `ellR sp x y ≥ R₀`. -/
theorem ellTail_hess_pos {sp : EllSpec} (hsp : EllSpecValid sp) {R₀ : ℝ} (hR₀ : 1 ≤ R₀)
    (hAt : 0 < ellAtildeTail sp R₀) (hClo : 0 < ellCtildeLo sp R₀)
    (hDet : sp.r ^ 2 * ellCtildeHi sp R₀ ^ 2 < ellAtildeTail sp R₀ ^ 2)
    {x y : ℝ} (hR : R₀ ≤ ellR sp x y) :
    0 < ellAtilde sp x y ∧ 0 < ellBtilde sp x y ∧ 0 < ellCtilde sp x y ∧
    sp.r ^ 2 * ellCtilde sp x y ^ 2 < ellAtilde sp x y * ellBtilde sp x y := by
  have hA := ellAtildeTail_le_ellAtilde hsp hR₀ hR
  have hB := ellAtildeTail_le_ellBtilde hsp hR₀ hR
  have hC := abs_le.mp (abs_ellCtilde_sub_one_le hsp hR₀ hR)
  have hC_lo : ellCtildeLo sp R₀ ≤ ellCtilde sp x y := by unfold ellCtildeLo; linarith [hC.1]
  have hC_hi : ellCtilde sp x y ≤ ellCtildeHi sp R₀ := by unfold ellCtildeHi; linarith [hC.2]
  have hC_pos : 0 < ellCtilde sp x y := lt_of_lt_of_le hClo hC_lo
  have hAB : ellAtildeTail sp R₀ ^ 2 ≤ ellAtilde sp x y * ellBtilde sp x y := by
    rw [sq]; exact mul_le_mul hA hB hAt.le (lt_of_lt_of_le hAt hA).le
  have hC2 : ellCtilde sp x y ^ 2 ≤ ellCtildeHi sp R₀ ^ 2 := by nlinarith
  have hrC2 : sp.r ^ 2 * ellCtilde sp x y ^ 2 ≤ sp.r ^ 2 * ellCtildeHi sp R₀ ^ 2 :=
    mul_le_mul_of_nonneg_left hC2 (sq_nonneg _)
  exact ⟨lt_of_lt_of_le hAt hA, lt_of_lt_of_le hAt hB, hC_pos, by linarith⟩

/-! ## 4. Global Hessian Positivity ⇒ Convexity, Supermodularity, and `F_a, F_b ∈ (0, 1)` -/

/-- Predicate asserting global strict Hessian positivity on `ℝ²`. -/
def EllGlobalHessPos (sp : EllSpec) : Prop :=
  ∀ x y : ℝ, 0 < ellAtilde sp x y ∧ 0 < ellBtilde sp x y ∧ 0 < ellCtilde sp x y ∧
    sp.r ^ 2 * ellCtilde sp x y ^ 2 < ellAtilde sp x y * ellBtilde sp x y

/-- Quarter-domain reduction of `EllGlobalHessPos`: by the 4-element symmetry
`(x, y) ↦ (y, x)` and `(x, y) ↦ (-x, -y)`, it suffices to check `x ≤ y ∧ x + y ≤ 0`! -/
theorem ellGlobalHessPos_of_quarter {sp : EllSpec}
    (hq : ∀ x y : ℝ, x ≤ y → x + y ≤ 0 →
      0 < ellAtilde sp x y ∧ 0 < ellBtilde sp x y ∧ 0 < ellCtilde sp x y ∧
      sp.r ^ 2 * ellCtilde sp x y ^ 2 < ellAtilde sp x y * ellBtilde sp x y) :
    EllGlobalHessPos sp := by
  intro x y
  rcases le_total (x + y) 0 with hsum | hsum
  · rcases le_total x y with hxy | hyx
    · exact hq x y hxy hsum
    · have h := hq y x hyx (by linarith)
      rw [← ellBtilde_eq_ellAtilde_swap sp x y, ellBtilde_eq_ellAtilde_swap sp y x,
        ellCtilde_symm] at h
      exact ⟨h.2.1, h.1, h.2.2.1, by linarith [mul_comm (ellAtilde sp x y) (ellBtilde sp x y), h.2.2.2]⟩
  · rcases le_total (-x) (-y) with hxy | hyx
    · have h := hq (-x) (-y) hxy (by linarith)
      rwa [ellAtilde_neg, ellBtilde_neg, ellCtilde_neg] at h
    · have h := hq (-y) (-x) hyx (by linarith)
      rw [ellAtilde_neg, ellBtilde_neg, ellCtilde_neg,
        ← ellBtilde_eq_ellAtilde_swap sp x y, ellBtilde_eq_ellAtilde_swap sp y x,
        ellCtilde_symm] at h
      exact ⟨h.2.1, h.1, h.2.2.1, by linarith [mul_comm (ellAtilde sp x y) (ellBtilde sp x y), h.2.2.2]⟩

/-- From `EllGlobalHessPos`, the actual `(a, b)` Hessian entries on `(0, 1)²` satisfy
`F_{aa} > 0`, `F_{bb} > 0`, `F_{ab} > 0`, and `F_{aa} F_{bb} > r² F_{ab}²`. -/
theorem ellF_hess_pos {sp : EllSpec} (hsp : EllSpecValid sp) (hh : EllGlobalHessPos sp)
    {a b : ℝ} (_ha0 : 0 < a) (_ha1 : a < 1) (_hb0 : 0 < b) (_hb1 : b < 1) :
    let x := gaussInv a
    let y := gaussInv b
    let φ₂ := gaussPdf2 (-ellRho sp x y) x y
    let Faa := (φ₂ / gaussPdf x ^ 2) * ellAtilde sp x y
    let Fbb := (φ₂ / gaussPdf y ^ 2) * ellBtilde sp x y
    let Fab := (φ₂ / (gaussPdf x * gaussPdf y)) * ellCtilde sp x y
    0 < Faa ∧ 0 < Fbb ∧ 0 < Fab ∧ sp.r ^ 2 * Fab ^ 2 < Faa * Fbb := by
  dsimp only
  set x := gaussInv a
  set y := gaussInv b
  set φ₂ := gaussPdf2 (-ellRho sp x y) x y
  have hφ₂ : 0 < φ₂ := gaussPdf2_pos (hsp.abs_neg_ellRho_lt_one x y) x y
  have hpx : 0 < gaussPdf x := gaussPdf_pos x
  have hpy : 0 < gaussPdf y := gaussPdf_pos y
  obtain ⟨hA, hB, hC, hDet⟩ := hh x y
  refine ⟨by positivity, by positivity, by positivity, ?_⟩
  have hscale : 0 < φ₂ ^ 2 / (gaussPdf x ^ 2 * gaussPdf y ^ 2) := by positivity
  have h1 : sp.r ^ 2 * ((φ₂ / (gaussPdf x * gaussPdf y)) * ellCtilde sp x y) ^ 2 =
      (φ₂ ^ 2 / (gaussPdf x ^ 2 * gaussPdf y ^ 2)) * (sp.r ^ 2 * ellCtilde sp x y ^ 2) := by ring
  have h2 : ((φ₂ / gaussPdf x ^ 2) * ellAtilde sp x y) * ((φ₂ / gaussPdf y ^ 2) * ellBtilde sp x y) =
      (φ₂ ^ 2 / (gaussPdf x ^ 2 * gaussPdf y ^ 2)) * (ellAtilde sp x y * ellBtilde sp x y) := by ring
  rw [h1, h2]
  exact mul_lt_mul_of_pos_left hDet hscale

/-- Continuity of `a ↦ ellF sp a b` on `[0, 1]` (via sandwich at `0, 1` and differentiability on `(0, 1)`). -/
lemma continuousOn_ellF_left {sp : EllSpec} (hsp : EllSpecValid sp) {b : ℝ} (hb : b ∈ Icc (0 : ℝ) 1) :
    ContinuousOn (fun a => ellF sp a b) (Icc (0 : ℝ) 1) := by
  rcases eq_or_lt_of_le hb.1 with rfl | hb0
  · have : (fun a => ellF sp a 0) = fun _ => 0 := funext fun a => ellF_zero_right sp a
    rw [this]; exact continuousOn_const
  rcases eq_or_lt_of_le hb.2 with rfl | hb1
  · exact continuousOn_id.congr fun a ha => ellF_one_right sp ha.1 ha.2
  have hr1 : |-sp.r_ell1| < 1 := by
    rw [abs_neg, abs_of_pos (lt_trans hsp.r0_pos hsp.r0_lt_r1)]; exact hsp.r1_lt_one
  have hr0 : |-sp.r_ell0| < 1 := by
    rw [abs_neg, abs_of_pos hsp.r0_pos]; exact lt_trans hsp.r0_lt_r1 hsp.r1_lt_one
  have hc1 : ContinuousOn (fun a => gaussLambda (-sp.r_ell1) a b) (Icc (0 : ℝ) 1) :=
    (continuousOn_gaussLambda hr1).comp (continuous_id.prodMk continuous_const).continuousOn
      (fun a ha => ⟨ha, hb⟩)
  have hc0 : ContinuousOn (fun a => gaussLambda (-sp.r_ell0) a b) (Icc (0 : ℝ) 1) :=
    (continuousOn_gaussLambda hr0).comp (continuous_id.prodMk continuous_const).continuousOn
      (fun a ha => ⟨ha, hb⟩)
  intro a ha
  rcases eq_or_lt_of_le ha.1 with rfl | ha0
  · rw [ContinuousWithinAt, ellF_zero_left]
    have ht1 : Tendsto (fun t => gaussLambda (-sp.r_ell1) t b) (𝓝[Icc 0 1] 0) (𝓝 0) := by
      have h := hc1 0 ha; rw [ContinuousWithinAt, gaussLambda_zero_left] at h; exact h
    have ht0 : Tendsto (fun t => gaussLambda (-sp.r_ell0) t b) (𝓝[Icc 0 1] 0) (𝓝 0) := by
      have h := hc0 0 ha; rw [ContinuousWithinAt, gaussLambda_zero_left] at h; exact h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' ht1 ht0
      (eventually_nhdsWithin_of_forall fun t ht => (ellF_sandwich hsp ht hb).1)
      (eventually_nhdsWithin_of_forall fun t ht => (ellF_sandwich hsp ht hb).2)
  rcases eq_or_lt_of_le ha.2 with rfl | ha1
  · rw [ContinuousWithinAt, ellF_one_left sp hb.1]
    have ht1 : Tendsto (fun t => gaussLambda (-sp.r_ell1) t b) (𝓝[Icc 0 1] 1) (𝓝 b) := by
      have h := hc1 1 ha; rw [ContinuousWithinAt, gaussLambda_one_left _ hb.1] at h; exact h
    have ht0 : Tendsto (fun t => gaussLambda (-sp.r_ell0) t b) (𝓝[Icc 0 1] 1) (𝓝 b) := by
      have h := hc0 1 ha; rw [ContinuousWithinAt, gaussLambda_one_left _ hb.1] at h; exact h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' ht1 ht0
      (eventually_nhdsWithin_of_forall fun t ht => (ellF_sandwich hsp ht hb).1)
      (eventually_nhdsWithin_of_forall fun t ht => (ellF_sandwich hsp ht hb).2)
  exact (hasDerivAt_ellF_a hsp ha0 ha1 hb0 hb1).continuousAt.continuousWithinAt

/-- Strict convexity + strict interior bounds imply `0 < F_a(a, b) < 1` everywhere on `(0, 1)²`! -/
theorem ellFa_mem_Ioo {sp : EllSpec} (hsp : EllSpecValid sp) (hh : EllGlobalHessPos sp)
    {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1) :
    ellFa sp a b ∈ Ioo (0 : ℝ) 1 := by
  have hb : b ∈ Icc (0 : ℝ) 1 := ⟨hb0.le, hb1.le⟩
  have hcont := continuousOn_ellF_left hsp hb
  have hstrict : StrictMonoOn (fun t => ellFa sp t b) (Ioo (0 : ℝ) 1) :=
    strictMonoOn_of_deriv_pos (convex_Ioo 0 1)
      (fun t ht => (hasDerivAt_ellFa_a hsp ht.1 ht.2 hb0 hb1).continuousAt.continuousWithinAt)
      (fun t ht => by
        rw [interior_Ioo] at ht
        rw [(hasDerivAt_ellFa_a hsp ht.1 ht.2 hb0 hb1).deriv]
        exact (ellF_hess_pos hsp hh ht.1 ht.2 hb0 hb1).1)
  have hbd := ellF_strict_bounds hsp ha0 ha1 hb0 hb1
  constructor
  · obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope (fun t => ellF sp t b) (fun t => ellFa sp t b)
      ha0 (hcont.mono (Icc_subset_Icc le_rfl ha1.le))
      (fun t ht => hasDerivAt_ellF_a hsp ht.1 (lt_trans ht.2 ha1) hb0 hb1)
    rw [ellF_zero_left, sub_zero, sub_zero] at hmv
    have hlt : ellFa sp c b < ellFa sp a b := hstrict ⟨hc.1, lt_trans hc.2 ha1⟩ ⟨ha0, ha1⟩ hc.2
    have hpos : 0 < ellF sp a b / a := div_pos hbd.1 ha0
    linarith
  · obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope (fun t => ellF sp t b) (fun t => ellFa sp t b)
      ha1 (hcont.mono (Icc_subset_Icc ha0.le le_rfl))
      (fun t ht => hasDerivAt_ellF_a hsp (lt_trans ha0 ht.1) ht.2 hb0 hb1)
    rw [ellF_one_left sp hb.1] at hmv
    have hlt : ellFa sp a b < ellFa sp c b := hstrict ⟨ha0, ha1⟩ ⟨lt_trans ha0 hc.1, hc.2⟩ hc.1
    have hlt1 : (b - ellF sp a b) / (1 - a) < 1 := by
      rw [div_lt_one (by linarith)]; linarith [hbd.2.1]
    linarith

/-- Symmetric strict slope bound: `0 < F_b(a, b) < 1` everywhere on `(0, 1)²`! -/
theorem ellFb_mem_Ioo {sp : EllSpec} (hsp : EllSpecValid sp) (hh : EllGlobalHessPos sp)
    {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1) :
    ellFb sp a b ∈ Ioo (0 : ℝ) 1 := by
  rw [ellFb_eq_ellFa_swap]; exact ellFa_mem_Ioo hsp hh hb0 hb1 ha0 ha1

/-- Global Hessian positivity implies separate convexity of `ellF sp` on `[0, 1]²`. -/
theorem separatelyConvexOn01_ellF {sp : EllSpec} (hsp : EllSpecValid sp) (hh : EllGlobalHessPos sp) :
    SeparatelyConvexOn01 (ellF sp) := by
  have hleft : ∀ b ∈ Icc (0 : ℝ) 1, ConvexOn ℝ (Icc (0 : ℝ) 1) (fun a => ellF sp a b) := by
    intro b hb
    rcases eq_or_lt_of_le hb.1 with rfl | hb0
    · have : (fun a => ellF sp a 0) = fun _ => 0 := funext fun a => ellF_zero_right sp a
      rw [this]; exact convexOn_const 0 (convex_Icc 0 1)
    rcases eq_or_lt_of_le hb.2 with rfl | hb1
    · refine ⟨convex_Icc 0 1, fun x hx y hy s t hs ht hst => ?_⟩
      have hxy : s * x + t * y ∈ Icc (0 : ℝ) 1 := ⟨by nlinarith [hx.1, hy.1], by nlinarith [hx.2, hy.2]⟩
      simp only [smul_eq_mul, ellF_one_right sp hx.1 hx.2, ellF_one_right sp hy.1 hy.2,
        ellF_one_right sp hxy.1 hxy.2]; exact le_rfl
    have hmono : MonotoneOn (deriv (fun a => ellF sp a b)) (Ioo (0 : ℝ) 1) := by
      have hsm : StrictMonoOn (fun a => ellFa sp a b) (Ioo (0 : ℝ) 1) :=
        strictMonoOn_of_deriv_pos (convex_Ioo 0 1)
          (fun t ht => (hasDerivAt_ellFa_a hsp ht.1 ht.2 hb0 hb1).continuousAt.continuousWithinAt)
          (fun t ht => by
            rw [interior_Ioo] at ht
            rw [(hasDerivAt_ellFa_a hsp ht.1 ht.2 hb0 hb1).deriv]
            exact (ellF_hess_pos hsp hh ht.1 ht.2 hb0 hb1).1)
      intro a₁ ha₁ a₂ ha₂ hle
      rw [(hasDerivAt_ellF_a hsp ha₁.1 ha₁.2 hb0 hb1).deriv,
        (hasDerivAt_ellF_a hsp ha₂.1 ha₂.2 hb0 hb1).deriv]
      exact hsm.monotoneOn ha₁ ha₂ hle
    exact MonotoneOn.convexOn_of_deriv (convex_Icc 0 1) (continuousOn_ellF_left hsp hb)
      (fun a ha => by
        rw [interior_Icc] at ha
        exact (hasDerivAt_ellF_a hsp ha.1 ha.2 hb0 hb1).differentiableAt.differentiableWithinAt)
      (by simpa [interior_Icc] using hmono)
  refine ⟨hleft, fun a ha => ?_⟩
  exact (hleft a ha).congr fun b hb => ellF_symm hsp ha hb

/-- Global Hessian positivity implies `CoordOneLipschitzOn01 (ellF sp)`. -/
theorem coordOneLipschitzOn01_ellF {sp : EllSpec} (hsp : EllSpecValid sp) (hh : EllGlobalHessPos sp) :
    CoordOneLipschitzOn01 (ellF sp) := by
  have hleft : ∀ a a' b : ℝ, a ∈ Icc (0 : ℝ) 1 → a' ∈ Icc (0 : ℝ) 1 → a ≤ a' →
      b ∈ Icc (0 : ℝ) 1 → 0 ≤ ellF sp a' b - ellF sp a b ∧ ellF sp a' b - ellF sp a b ≤ a' - a := by
    intro a a' b ha ha' haa' hb
    rcases eq_or_lt_of_le hb.1 with rfl | hb0
    · rw [ellF_zero_right, ellF_zero_right]; exact ⟨by linarith, by linarith⟩
    rcases eq_or_lt_of_le hb.2 with rfl | hb1
    · rw [ellF_one_right sp ha.1 ha.2, ellF_one_right sp ha'.1 ha'.2]; exact ⟨by linarith, le_rfl⟩
    rcases eq_or_lt_of_le haa' with rfl | hlt
    · simp
    obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope (fun s => ellF sp s b) (fun s => ellFa sp s b)
      hlt ((continuousOn_ellF_left hsp hb).mono (Icc_subset_Icc ha.1 ha'.2))
      (fun s hs => hasDerivAt_ellF_a hsp (lt_of_le_of_lt ha.1 hs.1) (lt_of_lt_of_le hs.2 ha'.2) hb0 hb1)
    have hne : a' - a ≠ 0 := sub_ne_zero.mpr hlt.ne'
    have hdiff : ellF sp a' b - ellF sp a b = ellFa sp c b * (a' - a) := by
      rw [eq_div_iff hne] at hmv; linarith
    have hc_mem := ellFa_mem_Ioo hsp hh (lt_of_le_of_lt ha.1 hc.1) (lt_of_lt_of_le hc.2 ha'.2) hb0 hb1
    rw [hdiff]
    exact ⟨mul_nonneg hc_mem.1.le (by linarith), by nlinarith [hc_mem.2]⟩
  refine ⟨hleft, fun a b b' ha hb hb' hbb' => ?_⟩
  rw [ellF_symm hsp hb' ha, ellF_symm hsp hb ha]
  exact hleft b b' a hb hb' hbb' ha

/-- Joint `1`-Lipschitz continuity of `ellF sp` on `[0, 1]²`. -/
theorem continuousOn_ellF {sp : EllSpec} (hsp : EllSpecValid sp) (hh : EllGlobalHessPos sp) :
    ContinuousOn (fun p : ℝ × ℝ => ellF sp p.1 p.2) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
  have hlip := coordOneLipschitzOn01_ellF hsp hh
  rw [Metric.continuousOn_iff]
  intro p hp ε hε
  refine ⟨ε / 2, by linarith, fun q hq hdist => ?_⟩
  rw [Real.dist_eq]
  have hda : |q.1 - p.1| < ε / 2 :=
    (le_max_left _ _).trans_lt (by simpa [Prod.dist_eq, Real.dist_eq] using hdist)
  have hdb : |q.2 - p.2| < ε / 2 :=
    (le_max_right _ _).trans_lt (by simpa [Prod.dist_eq, Real.dist_eq] using hdist)
  have h1 : |ellF sp q.1 q.2 - ellF sp p.1 q.2| ≤ |q.1 - p.1| := by
    rcases le_total p.1 q.1 with h | h
    · have := hlip.1 p.1 q.1 q.2 hp.1 hq.1 h hq.2
      rw [abs_of_nonneg this.1, abs_of_nonneg (by linarith)]; exact this.2
    · have := hlip.1 q.1 p.1 q.2 hq.1 hp.1 h hq.2
      rw [abs_sub_comm, abs_of_nonneg this.1, abs_sub_comm, abs_of_nonneg (by linarith)]; exact this.2
  have h2 : |ellF sp p.1 q.2 - ellF sp p.1 p.2| ≤ |q.2 - p.2| := by
    rcases le_total p.2 q.2 with h | h
    · have := hlip.2 p.1 p.2 q.2 hp.1 hp.2 hq.2 h
      rw [abs_of_nonneg this.1, abs_of_nonneg (by linarith)]; exact this.2
    · have := hlip.2 p.1 q.2 p.2 hp.1 hq.2 hp.2 h
      rw [abs_sub_comm, abs_of_nonneg this.1, abs_sub_comm, abs_of_nonneg (by linarith)]; exact this.2
  have htri := abs_add_le (ellF sp q.1 q.2 - ellF sp p.1 q.2) (ellF sp p.1 q.2 - ellF sp p.1 p.2)
  rw [sub_add_sub_cancel] at htri
  linarith

/-- Global Hessian positivity implies `SupermodularOn01 (ellF sp)`. -/
theorem supermodularOn01_ellF {sp : EllSpec} (hsp : EllSpecValid sp) (hh : EllGlobalHessPos sp) :
    SupermodularOn01 (ellF sp) := by
  have hint_open : ∀ a a' b b' : ℝ, 0 < a → a ≤ a' → a' < 1 → 0 < b → b ≤ b' → b' < 1 →
      0 ≤ ellF sp a' b' - ellF sp a' b - ellF sp a b' + ellF sp a b := by
    intro a a' b b' ha0 haa' ha'1 hb0 hbb' hb'1
    let g : ℝ → ℝ := fun t => ellF sp t b' - ellF sp t b
    have hg_deriv : ∀ t ∈ Icc a a', HasDerivAt g (ellFa sp t b' - ellFa sp t b) t := fun t ht =>
      (hasDerivAt_ellF_a hsp (lt_of_lt_of_le ha0 ht.1) (lt_of_le_of_lt ht.2 ha'1)
        (lt_of_lt_of_le hb0 hbb') hb'1).sub
      (hasDerivAt_ellF_a hsp (lt_of_lt_of_le ha0 ht.1) (lt_of_le_of_lt ht.2 ha'1)
        hb0 (lt_of_le_of_lt hbb' hb'1))
    have hmono : MonotoneOn g (Icc a a') :=
      monotoneOn_of_deriv_nonneg (convex_Icc a a')
        (fun t ht => (hg_deriv t ht).continuousAt.continuousWithinAt)
        (fun t ht => (hg_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          have ht' := interior_subset ht
          rw [(hg_deriv t ht').deriv]
          have ht0 : 0 < t := lt_of_lt_of_le ha0 ht'.1
          have ht1 : t < 1 := lt_of_le_of_lt ht'.2 ha'1
          have hfab : MonotoneOn (fun s => ellFa sp t s) (Icc b b') :=
            monotoneOn_of_deriv_nonneg (convex_Icc b b')
              (fun s hs => (hasDerivAt_ellFa_b hsp ht0 ht1
                (lt_of_lt_of_le hb0 hs.1) (lt_of_le_of_lt hs.2 hb'1)).continuousAt.continuousWithinAt)
              (fun s hs => (hasDerivAt_ellFa_b hsp ht0 ht1
                (lt_of_lt_of_le hb0 (interior_subset hs).1)
                (lt_of_le_of_lt (interior_subset hs).2 hb'1)).differentiableAt.differentiableWithinAt)
              (fun s hs => by
                have hs' := interior_subset hs
                rw [(hasDerivAt_ellFa_b hsp ht0 ht1
                  (lt_of_lt_of_le hb0 hs'.1) (lt_of_le_of_lt hs'.2 hb'1)).deriv]
                exact (ellF_hess_pos hsp hh ht0 ht1
                  (lt_of_lt_of_le hb0 hs'.1) (lt_of_le_of_lt hs'.2 hb'1)).2.2.1.le)
          linarith [hfab ⟨le_rfl, hbb'⟩ ⟨hbb', le_rfl⟩ hbb'])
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
    simpa [shrink] using (((tendsto_const_nhds (x := (1 : ℝ))).sub h0).mul_const x).add h0'
  have hcont := continuousOn_ellF hsp hh
  have hlim : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
      Tendsto (fun n => ellF sp (shrink n x) (shrink n y)) atTop (𝓝 (ellF sp x y)) := by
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

/-! ### Lift to `max 0 (a + b - 1)`, `ellPhiHat`, `ellPhiHat - eps`, and `ellPhiTilde` -/

lemma separatelyConvexOn01_max_add_sub_one :
    SeparatelyConvexOn01 (fun a b : ℝ => max 0 (a + b - 1)) := by
  constructor
  · intro b _
    refine ⟨convex_Icc 0 1, fun x _ y _ s t hs ht hst => ?_⟩
    simp only [smul_eq_mul]
    apply max_le
    · exact add_nonneg (mul_nonneg hs (le_max_left _ _)) (mul_nonneg ht (le_max_left _ _))
    · have h1 := mul_le_mul_of_nonneg_left (le_max_right (0 : ℝ) (x + b - 1)) hs
      have h2 := mul_le_mul_of_nonneg_left (le_max_right (0 : ℝ) (y + b - 1)) ht
      have hlin : s * x + t * y + b - 1 = s * (x + b - 1) + t * (y + b - 1) := by
        linear_combination -(b - 1) * hst
      linarith
  · intro a _
    refine ⟨convex_Icc 0 1, fun x _ y _ s t hs ht hst => ?_⟩
    simp only [smul_eq_mul]
    apply max_le
    · exact add_nonneg (mul_nonneg hs (le_max_left _ _)) (mul_nonneg ht (le_max_left _ _))
    · have h1 := mul_le_mul_of_nonneg_left (le_max_right (0 : ℝ) (a + x - 1)) hs
      have h2 := mul_le_mul_of_nonneg_left (le_max_right (0 : ℝ) (a + y - 1)) ht
      have hlin : a + (s * x + t * y) - 1 = s * (a + x - 1) + t * (a + y - 1) := by
        linear_combination -(a - 1) * hst
      linarith

lemma supermodularOn01_max_add_sub_one :
    SupermodularOn01 (fun a b : ℝ => max 0 (a + b - 1)) := by
  intro a a' b b' _ _ haa' _ _ hbb'
  simp only [max_def]; split_ifs <;> linarith

lemma coordOneLipschitzOn01_max_add_sub_one :
    CoordOneLipschitzOn01 (fun a b : ℝ => max 0 (a + b - 1)) := by
  constructor
  · intro a a' b _ _ haa' _
    simp only [max_def]; split_ifs <;> constructor <;> linarith
  · intro a b b' _ _ _ hbb'
    simp only [max_def]; split_ifs <;> constructor <;> linarith

theorem separatelyConvexOn01_ellPhiHat {sp : EllSpec} (hsp : EllSpecValid sp)
    (hh : EllGlobalHessPos sp) : SeparatelyConvexOn01 (ellPhiHat sp) := by
  have hF := separatelyConvexOn01_ellF hsp hh
  have hM := separatelyConvexOn01_max_add_sub_one
  have hc0 : 0 ≤ sp.c_ell := hsp.c_pos.le
  have hc1 : 0 ≤ 1 - sp.c_ell := by linarith [hsp.c_lt_one]
  refine ⟨fun b hb => ?_, fun a ha => ?_⟩
  · exact ((hF.1 b hb).smul hc0).add ((hM.1 b hb).smul hc1)
  · exact ((hF.2 a ha).smul hc0).add ((hM.2 a ha).smul hc1)

theorem supermodularOn01_ellPhiHat {sp : EllSpec} (hsp : EllSpecValid sp)
    (hh : EllGlobalHessPos sp) : SupermodularOn01 (ellPhiHat sp) := by
  have hF := supermodularOn01_ellF hsp hh
  have hM := supermodularOn01_max_add_sub_one
  intro a a' b b' ha ha' haa' hb hb' hbb'
  have h1 := hF a a' b b' ha ha' haa' hb hb' hbb'
  have h2 := hM a a' b b' ha ha' haa' hb hb' hbb'
  unfold ellPhiHat
  nlinarith [hsp.c_pos, hsp.c_lt_one]

theorem coordOneLipschitzOn01_ellPhiHat {sp : EllSpec} (hsp : EllSpecValid sp)
    (hh : EllGlobalHessPos sp) : CoordOneLipschitzOn01 (ellPhiHat sp) := by
  have hF := coordOneLipschitzOn01_ellF hsp hh
  have hM := coordOneLipschitzOn01_max_add_sub_one
  constructor
  · intro a a' b ha ha' haa' hb
    have h1 := hF.1 a a' b ha ha' haa' hb
    have h2 := hM.1 a a' b ha ha' haa' hb
    unfold ellPhiHat
    constructor <;> nlinarith [hsp.c_pos, hsp.c_lt_one]
  · intro a b b' ha hb hb' hbb'
    have h1 := hF.2 a b b' ha hb hb' hbb'
    have h2 := hM.2 a b b' ha hb hb' hbb'
    unfold ellPhiHat
    constructor <;> nlinarith [hsp.c_pos, hsp.c_lt_one]

/-- Exact hypotheses of Lemma 6.4 (`YuQ9.Ell.LorenzSolver`) for the upper branch `Φ̂ - ε`. -/
theorem ellPhiHat_sub_eps_lorenz_hyps {sp : EllSpec} (hsp : EllSpecValid sp)
    (hh : EllGlobalHessPos sp) :
    SeparatelyConvexOn01 (fun a b => ellPhiHat sp a b - sp.eps) ∧
    SupermodularOn01 (fun a b => ellPhiHat sp a b - sp.eps) ∧
    CoordOneLipschitzOn01 (fun a b => ellPhiHat sp a b - sp.eps) := by
  have hsc := separatelyConvexOn01_ellPhiHat hsp hh
  have hsm := supermodularOn01_ellPhiHat hsp hh
  have hlip := coordOneLipschitzOn01_ellPhiHat hsp hh
  refine ⟨⟨fun b hb => (hsc.1 b hb).add (convexOn_const (-sp.eps) (convex_Icc 0 1)),
      fun a ha => (hsc.2 a ha).add (convexOn_const (-sp.eps) (convex_Icc 0 1))⟩,
    fun a a' b b' ha ha' haa' hb hb' hbb' => by linarith [hsm a a' b b' ha ha' haa' hb hb' hbb'],
    ⟨fun a a' b ha ha' haa' hb => by
        have := hlip.1 a a' b ha ha' haa' hb; exact ⟨by linarith, by linarith⟩,
     fun a b b' ha hb hb' hbb' => by
        have := hlip.2 a b b' ha hb hb' hbb'; exact ⟨by linarith, by linarith⟩⟩⟩

/-! ### Exact Boundary Values, Symmetries, and Boundary Strip Discharge of `ellPhiTilde` -/

lemma ellPhiTilde_mem_Icc {sp : EllSpec} (hsp : EllSpecValid sp) {a b : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    ellPhiTilde sp a b ∈ Icc (0 : ℝ) 1 := by
  have hrsb : |-sp.r_sb| < 1 := by
    rw [abs_neg, abs_of_pos (lt_trans (lt_trans hsp.r0_pos hsp.r0_lt_r1) hsp.r1_lt_rsb)]
    exact hsp.rsb_lt_one
  have hL := gaussLambda_mem_Icc hrsb ha hb
  have hF := ellF_bounds hsp ha hb
  have hM : max (0 : ℝ) (a + b - 1) ≤ 1 := max_le zero_le_one (by linarith [ha.2, hb.2])
  have hH : ellPhiHat sp a b - sp.eps ≤ 1 := by
    unfold ellPhiHat
    nlinarith [hsp.c_pos, hsp.c_lt_one, hsp.eps_pos, hF.2.2.1, ha.2]
  unfold ellPhiTilde
  exact ⟨le_trans hL.1 (le_max_right _ _), max_le hH hL.2⟩

lemma ellPhiTilde_zero_left {sp : EllSpec} (hsp : EllSpecValid sp) {b : ℝ} (hb : b ∈ Icc (0 : ℝ) 1) :
    ellPhiTilde sp 0 b = 0 := by
  unfold ellPhiTilde ellPhiHat
  have hm : max (0 : ℝ) (0 + b - 1) = 0 := max_eq_left (by linarith [hb.2])
  rw [ellF_zero_left, gaussLambda_zero_left, hm]
  exact max_eq_right (by linarith [hsp.eps_pos])

lemma ellPhiTilde_zero_right {sp : EllSpec} (hsp : EllSpecValid sp) {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) :
    ellPhiTilde sp a 0 = 0 := by
  unfold ellPhiTilde ellPhiHat
  have hm : max (0 : ℝ) (a + 0 - 1) = 0 := max_eq_left (by linarith [ha.2])
  rw [ellF_zero_right, gaussLambda_zero_right, hm]
  exact max_eq_right (by linarith [hsp.eps_pos])

lemma ellPhiTilde_one_left {sp : EllSpec} (hsp : EllSpecValid sp) {b : ℝ} (hb : b ∈ Icc (0 : ℝ) 1) :
    ellPhiTilde sp 1 b = b := by
  unfold ellPhiTilde ellPhiHat
  rw [ellF_one_left sp hb.1, gaussLambda_one_left _ hb.1,
    show (1 : ℝ) + b - 1 = b by ring, max_eq_right hb.1]
  exact max_eq_right (by nlinarith [hsp.eps_pos])

lemma ellPhiTilde_one_right {sp : EllSpec} (hsp : EllSpecValid sp) {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) :
    ellPhiTilde sp a 1 = a := by
  unfold ellPhiTilde ellPhiHat
  rw [ellF_one_right sp ha.1 ha.2, gaussLambda_one_right _ ha.1 ha.2,
    show a + 1 - 1 = a by ring, max_eq_right ha.1]
  exact max_eq_right (by nlinarith [hsp.eps_pos])

theorem ellPhiTilde_symm {sp : EllSpec} (hsp : EllSpecValid sp) {a b : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    ellPhiTilde sp b a = ellPhiTilde sp a b := by
  have hrsb : |-sp.r_sb| < 1 := by
    rw [abs_neg, abs_of_pos (lt_trans (lt_trans hsp.r0_pos hsp.r0_lt_r1) hsp.r1_lt_rsb)]
    exact hsp.rsb_lt_one
  unfold ellPhiTilde ellPhiHat
  rw [ellF_symm hsp ha hb, gaussLambda_symm hrsb ha hb, add_comm b a]

theorem ellPhiTilde_complement_symm {sp : EllSpec} (hsp : EllSpecValid sp) {a b : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    ellPhiTilde sp (1 - a) (1 - b) = ellPhiTilde sp a b + 1 - a - b := by
  have hrsb : |-sp.r_sb| < 1 := by
    rw [abs_neg, abs_of_pos (lt_trans (lt_trans hsp.r0_pos hsp.r0_lt_r1) hsp.r1_lt_rsb)]
    exact hsp.rsb_lt_one
  have hmax : max (0 : ℝ) ((1 - a) + (1 - b) - 1) = max 0 (a + b - 1) + 1 - a - b := by
    simp only [max_def]; split_ifs <;> linarith
  have hhat : ellPhiHat sp (1 - a) (1 - b) = ellPhiHat sp a b + 1 - a - b := by
    unfold ellPhiHat
    rw [ellF_complement_symm hsp ha hb, hmax]; ring
  unfold ellPhiTilde
  rw [hhat, gaussLambda_complement_symm hrsb ha hb]
  have hsub : ∀ u v w : ℝ, max (u + w) (v + w) = max u v + w := fun u v w => max_add_add_right u v w
  have h1 : ellPhiHat sp a b + 1 - a - b - sp.eps = (ellPhiHat sp a b - sp.eps) + (1 - a - b) := by ring
  have h2 : gaussLambda (-sp.r_sb) a b + 1 - a - b = gaussLambda (-sp.r_sb) a b + (1 - a - b) := by ring
  rw [h1, h2, hsub]; ring

/-- Boundary-strip Sheppard–Borell discharge (Section 6.2 item (2)):
whenever `a ≤ sp.eps / sp.c_ell`, `ellPhiTilde sp a b = gaussLambda (-sp.r_sb) a b`,
and hence `0 ≤ twoPtOp sp.r (ellPhiTilde sp) a b h k` automatically whenever `sp.r_sb ≥ sin(π r / 2)`. -/
theorem ellPhiTilde_twoPt_nonneg_boundary_strip {sp : EllSpec} (hsp : EllSpecValid sp)
    (hsb : Real.sin (Real.pi * sp.r / 2) ≤ sp.r_sb)
    {a b h k : ℝ} (hap : a + h ∈ Icc (0 : ℝ) 1) (ham : a - h ∈ Icc (0 : ℝ) 1)
    (hbp : b + k ∈ Icc (0 : ℝ) 1) (hbm : b - k ∈ Icc (0 : ℝ) 1)
    (hstrip : a ≤ sp.eps / sp.c_ell) :
    0 ≤ twoPtOp sp.r (ellPhiTilde sp) a b h k := by
  have ha : a ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hap.1, ham.1], by linarith [hap.2, ham.2]⟩
  have hb : b ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hbp.1, hbm.1], by linarith [hbp.2, hbm.2]⟩
  have hrsb : |-sp.r_sb| < 1 := by
    rw [abs_neg, abs_of_pos (lt_trans (lt_trans hsp.r0_pos hsp.r0_lt_r1) hsp.r1_lt_rsb)]
    exact hsp.rsb_lt_one
  have hcenter : ellPhiTilde sp a b = gaussLambda (-sp.r_sb) a b := by
    unfold ellPhiTilde
    apply max_eq_right
    have hF := ellF_bounds hsp ha hb
    have hL := gaussLambda_bounds hrsb ha hb
    have hM_le : max (0 : ℝ) (a + b - 1) ≤ gaussLambda (-sp.r_sb) a b := max_le hL.1 hL.2.1
    have hca : sp.c_ell * a ≤ sp.eps := (le_div_iff₀' hsp.c_pos).mp hstrip
    have h1 : ellPhiHat sp a b - sp.eps ≤
        sp.c_ell * a + (1 - sp.c_ell) * max 0 (a + b - 1) - sp.eps := by
      unfold ellPhiHat; nlinarith [hsp.c_pos, hF.2.2.1]
    have h2 : (1 - sp.c_ell) * max (0 : ℝ) (a + b - 1) ≤ gaussLambda (-sp.r_sb) a b := by
      have hm_nn : 0 ≤ max (0 : ℝ) (a + b - 1) := le_max_left _ _
      nlinarith [hsp.c_pos, hsp.c_lt_one]
    linarith
  have hsb_ineq := (sheppard_borell_two_point hsp.r_pos
    (lt_trans hsp.r_lt_r0 (lt_trans hsp.r0_lt_r1 hsp.r1_lt_one))
    hsb hsp.rsb_lt_one).twoPt_nonneg a b h k hap ham hbp hbm
  have hge : ∀ u v, gaussLambda (-sp.r_sb) u v ≤ ellPhiTilde sp u v := fun u v =>
    le_max_right _ _
  have hw1 : 0 ≤ (1 + sp.r) / 4 := by linarith [hsp.r_pos]
  have hw2 : 0 ≤ (1 - sp.r) / 4 := by linarith [hsp.r_lt_r0, hsp.r0_lt_r1, hsp.r1_lt_one]
  unfold twoPtOp at hsb_ineq ⊢
  rw [hcenter]
  have h1 := hge (a + h) (b + k)
  have h2 := hge (a - h) (b - k)
  have h3 := hge (a + h) (b - k)
  have h4 := hge (a - h) (b + k)
  nlinarith

end YuQ9.Ell
