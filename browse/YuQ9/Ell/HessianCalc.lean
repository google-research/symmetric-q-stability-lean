/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import YuQ9.Ell.Borell2DAux

/-!
# `YuQ9.Ell.Hessian`: Variable-Correlation Elliptic-Cone Hessian, Analytic Tail, and Global Convexity

Formalizes Lemma 6.2 and the global structural consequences of Section 6.1–6.3 of
`refs/yu_q9_end_to_end_proof.tex` (matching `certify_phi_ell_global.py` verbatim):

1. **Definitions & Exact Symmetries**:
   - `EllSpecValid`, `ellR`, `ellS`, `ellSx`, `ellSy`, `ellSxx`, `ellSyy`, `ellSxy`,
     `ellXp`, `ellYp`, `ellK`, `ellAtilde`, `ellBtilde`, `ellCtilde`.
   - `ellF`, `ellFa`, `ellFb`, `ellPhiHat`, `ellPhiTilde` (Eqs. `eq:ell_F`–`eq:ell_phitilde`).
   - Exact 4-element symmetry of `(ellAtilde, ellBtilde, ellCtilde)` under `(x, y) ↦ (y, x)` and
     `(x, y) ↦ (-x, -y)`, plus coordinate/complement symmetry and boundary values of
     `ellF`, `ellPhiHat`, and `ellPhiTilde`.
2. **Lemma 6.2 (Part 1 — Exact Variable-Correlation Hessian)**:
   - Joint differentiability `hasFDerivAt_gaussOrthant_gamma_x` of `(γ, x) ↦ gaussOrthant γ x y`.
   - Exact first partial derivatives `hasDerivAt_ellF_a`, `hasDerivAt_ellF_b`.
   - Exact second partial derivatives on `(0, 1)²`:
     - `F_{aa} = (φ₂(x, y; -ρ) / φ(x)²) * ellAtilde` (`hasDerivAt_ellFa_a`),
     - `F_{bb} = (φ₂(x, y; -ρ) / φ(y)²) * ellBtilde` (`hasDerivAt_ellFb_b`),
     - `F_{ab} = (φ₂(x, y; -ρ) / (φ(x) φ(y))) * ellCtilde` (`hasDerivAt_ellFa_b`).
3. **Lemma 6.2 (Part 2 — Analytic Tail Bounds on `R ≥ R₀`)**:
   - `ellTailT1`, `ellTailT2`, `ellTailT3`, `ellTailT3c`, `ellTailT4`,
     `ellAtildeTail`, `ellCtildeLo`, `ellCtildeHi`.
   - `ellAtildeTail_le_ellAtilde`, `ellAtildeTail_le_ellBtilde`, `abs_ellCtilde_sub_one_le`,
     and `ellTail_hess_pos`.
4. **Global Structural Consequences**:
   - From global `Ã > 0, B̃ > 0, C̃ > 0, Ã B̃ > r² C̃²`, proves strict Hessian positivity
     (`F_{aa} > 0, F_{bb} > 0, F_{ab} > 0, F_{aa} F_{bb} > r² F_{ab}²`),
     strict slope bounds `0 < F_a < 1`, `0 < F_b < 1`, and `SeparatelyConvexOn01`,
     `SupermodularOn01`, `CoordOneLipschitzOn01` for `ellF`, `ellPhiHat`, and `ellPhiHat - eps`.
   - Boundary-strip Sheppard–Borell discharge for `ellPhiTilde` when `a ≤ sp.eps / sp.c_ell`.
-/

namespace YuQ9.Ell

open Set Filter MeasureTheory
open scoped Topology

/-! ## 1. Parameter Validity, Elliptic-Cone Functions, and Exact Symmetries -/

/-- Admissible elliptic-cone anchor parameters (Section 6.1 of `yu_q9_end_to_end_proof.tex`). -/
structure EllSpecValid (sp : EllSpec) : Prop where
  r_pos : 0 < sp.r
  r_lt_r0 : sp.r < sp.r_ell0
  r0_lt_r1 : sp.r_ell0 < sp.r_ell1
  r1_lt_rsb : sp.r_ell1 < sp.r_sb
  rsb_lt_one : sp.r_sb < 1
  c_pos : 0 < sp.c_ell
  c_lt_one : sp.c_ell < 1
  au_pos : 0 < sp.a_u
  av_pos : 0 < sp.a_v
  d_pos : 0 < sp.d_ell
  eps_pos : 0 < sp.eps

lemma EllSpecValid.r0_pos {sp : EllSpec} (h : EllSpecValid sp) : 0 < sp.r_ell0 :=
  lt_trans h.r_pos h.r_lt_r0

lemma EllSpecValid.r1_lt_one {sp : EllSpec} (h : EllSpecValid sp) : sp.r_ell1 < 1 :=
  lt_trans h.r1_lt_rsb h.rsb_lt_one

lemma EllSpecValid.delta_pos {sp : EllSpec} (h : EllSpecValid sp) : 0 < sp.r_ell1 - sp.r_ell0 :=
  sub_pos.mpr h.r0_lt_r1

lemma EllSpecValid.abs_ellRho_lt_one {sp : EllSpec} (h : EllSpecValid sp) (x y : ℝ) :
    |ellRho sp x y| < 1 := by
  have hmem := ellRho_mem_Icc h.r0_lt_r1.le h.au_pos.le h.av_pos.le h.d_pos.le x y
  rw [abs_of_pos (lt_of_lt_of_le h.r0_pos hmem.1)]
  exact lt_of_le_of_lt hmem.2 h.r1_lt_one

lemma EllSpecValid.abs_neg_ellRho_lt_one {sp : EllSpec} (h : EllSpecValid sp) (x y : ℝ) :
    |-ellRho sp x y| < 1 := by
  rw [abs_neg]; exact h.abs_ellRho_lt_one x y

/-- Elliptic-cone radius `R(x, y) = √(a_u (x + y)² + a_v (x - y)² + d_ell²)`. -/
noncomputable def ellR (sp : EllSpec) (x y : ℝ) : ℝ :=
  Real.sqrt (sp.a_u * (x + y) ^ 2 + sp.a_v * (x - y) ^ 2 + sp.d_ell ^ 2)

/-- Cone decay distance `s(x, y) = R(x, y) - d_ell`. -/
noncomputable def ellS (sp : EllSpec) (x y : ℝ) : ℝ :=
  ellR sp x y - sp.d_ell

/-- Correlation amplitude `δ = r_{ell,1} - r_{ell,0}`. -/
noncomputable def ellDelta (sp : EllSpec) : ℝ :=
  sp.r_ell1 - sp.r_ell0

/-- Exponential correlation excess `δ e^{-s(x, y)}`. -/
noncomputable def ellDex (sp : EllSpec) (x y : ℝ) : ℝ :=
  ellDelta sp * Real.exp (-(ellS sp x y))

lemma ellRho_eq_add_dex (sp : EllSpec) (x y : ℝ) :
    ellRho sp x y = sp.r_ell0 + ellDex sp x y := rfl

lemma ellR_pos {sp : EllSpec} (hd : 0 < sp.d_ell) (hau : 0 ≤ sp.a_u) (hav : 0 ≤ sp.a_v) (x y : ℝ) :
    0 < ellR sp x y := by
  unfold ellR
  exact Real.sqrt_pos.mpr (by nlinarith [sq_nonneg (x + y), sq_nonneg (x - y), sq_pos_of_pos hd])

lemma ellR_ge_d {sp : EllSpec} (hd : 0 ≤ sp.d_ell) (hau : 0 ≤ sp.a_u) (hav : 0 ≤ sp.a_v) (x y : ℝ) :
    sp.d_ell ≤ ellR sp x y := by
  unfold ellR
  calc sp.d_ell = Real.sqrt (sp.d_ell ^ 2) := (Real.sqrt_sq hd).symm
    _ ≤ Real.sqrt (sp.a_u * (x + y) ^ 2 + sp.a_v * (x - y) ^ 2 + sp.d_ell ^ 2) :=
      Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (x + y), sq_nonneg (x - y)])

lemma ellR_sq {sp : EllSpec} (hau : 0 ≤ sp.a_u) (hav : 0 ≤ sp.a_v) (x y : ℝ) :
    ellR sp x y ^ 2 = sp.a_u * (x + y) ^ 2 + sp.a_v * (x - y) ^ 2 + sp.d_ell ^ 2 := by
  unfold ellR
  exact Real.sq_sqrt (by nlinarith [sq_nonneg (x + y), sq_nonneg (x - y), sq_nonneg sp.d_ell])

/-- First and second derivatives of `s(x, y)` (Lemma 6.2). -/
noncomputable def ellSx (sp : EllSpec) (x y : ℝ) : ℝ :=
  (sp.a_u * (x + y) + sp.a_v * (x - y)) / ellR sp x y

noncomputable def ellSy (sp : EllSpec) (x y : ℝ) : ℝ :=
  (sp.a_u * (x + y) - sp.a_v * (x - y)) / ellR sp x y

noncomputable def ellSxx (sp : EllSpec) (x y : ℝ) : ℝ :=
  (4 * sp.a_u * sp.a_v * y ^ 2 + (sp.a_u + sp.a_v) * sp.d_ell ^ 2) / ellR sp x y ^ 3

noncomputable def ellSyy (sp : EllSpec) (x y : ℝ) : ℝ :=
  (4 * sp.a_u * sp.a_v * x ^ 2 + (sp.a_u + sp.a_v) * sp.d_ell ^ 2) / ellR sp x y ^ 3

noncomputable def ellSxy (sp : EllSpec) (x y : ℝ) : ℝ :=
  (-4 * sp.a_u * sp.a_v * x * y + (sp.a_u - sp.a_v) * sp.d_ell ^ 2) / ellR sp x y ^ 3

/-- Auxiliary Gaussian-coordinate quantities `x_p, y_p, K` and scaled Hessian entries
`Ã, B̃, C̃` of Lemma 6.2. -/
noncomputable def ellXp (sp : EllSpec) (x y : ℝ) : ℝ :=
  (x + ellRho sp x y * y) / (1 - ellRho sp x y ^ 2)

noncomputable def ellYp (sp : EllSpec) (x y : ℝ) : ℝ :=
  (y + ellRho sp x y * x) / (1 - ellRho sp x y ^ 2)

noncomputable def ellK (sp : EllSpec) (x y : ℝ) : ℝ :=
  let ρ := ellRho sp x y
  (ρ * (1 - ρ ^ 2) - ρ * (x ^ 2 + y ^ 2) - (1 + ρ ^ 2) * x * y) / (1 - ρ ^ 2) ^ 2

noncomputable def ellAtilde (sp : EllSpec) (x y : ℝ) : ℝ :=
  let dex := ellDex sp x y
  let sx := ellSx sp x y
  let sxx := ellSxx sp x y
  let xp := ellXp sp x y
  let K := ellK sp x y
  sp.r_ell0 + dex * (1 - (2 * xp - x) * sx - (sx ^ 2 - sxx) - K * dex * sx ^ 2)

noncomputable def ellBtilde (sp : EllSpec) (x y : ℝ) : ℝ :=
  let dex := ellDex sp x y
  let sy := ellSy sp x y
  let syy := ellSyy sp x y
  let yp := ellYp sp x y
  let K := ellK sp x y
  sp.r_ell0 + dex * (1 - (2 * yp - y) * sy - (sy ^ 2 - syy) - K * dex * sy ^ 2)

noncomputable def ellCtilde (sp : EllSpec) (x y : ℝ) : ℝ :=
  let dex := ellDex sp x y
  let sx := ellSx sp x y
  let sy := ellSy sp x y
  let sxy := ellSxy sp x y
  let xp := ellXp sp x y
  let yp := ellYp sp x y
  let K := ellK sp x y
  1 + dex * (-xp * sy - yp * sx - (sx * sy - sxy) - K * dex * sx * sy)

/-- Variable-correlation Gaussian subsolution core `F(a, b)` on `[0, 1]²` (Eq. `eq:ell_F`). -/
noncomputable def ellF (sp : EllSpec) (a b : ℝ) : ℝ :=
  if a ≤ 0 ∨ b ≤ 0 then 0
  else if 1 ≤ a then b
  else if 1 ≤ b then a
  else gaussOrthant (-ellRho sp (gaussInv a) (gaussInv b)) (gaussInv a) (gaussInv b)

/-- Analytic formula for `F_a(a, b)` on `(0, 1)²`. -/
noncomputable def ellFa (sp : EllSpec) (a b : ℝ) : ℝ :=
  let x := gaussInv a
  let y := gaussInv b
  let ρ := ellRho sp x y
  gaussCdf ((y + ρ * x) / Real.sqrt (1 - ρ ^ 2)) +
    (ellDex sp x y * ellSx sp x y / gaussPdf x) * gaussPdf2 (-ρ) x y

/-- Analytic formula for `F_b(a, b)` on `(0, 1)²`. -/
noncomputable def ellFb (sp : EllSpec) (a b : ℝ) : ℝ :=
  let x := gaussInv a
  let y := gaussInv b
  let ρ := ellRho sp x y
  gaussCdf ((x + ρ * y) / Real.sqrt (1 - ρ ^ 2)) +
    (ellDex sp x y * ellSy sp x y / gaussPdf y) * gaussPdf2 (-ρ) x y

/-- Mixed elliptic-cone upper branch `Φ̂(a, b)` (Eq. `eq:ell_phihat`). -/
noncomputable def ellPhiHat (sp : EllSpec) (a b : ℝ) : ℝ :=
  sp.c_ell * ellF sp a b + (1 - sp.c_ell) * max 0 (a + b - 1)

/-- Full elliptic-cone 2-point subsolution `Φ̃_r(a, b)` (Eq. `eq:ell_phitilde`). -/
noncomputable def ellPhiTilde (sp : EllSpec) (a b : ℝ) : ℝ :=
  max (ellPhiHat sp a b - sp.eps) (gaussLambda (-sp.r_sb) a b)

/-! ### Exact 4-element symmetries and boundary identities -/

lemma ellR_symm (sp : EllSpec) (x y : ℝ) : ellR sp y x = ellR sp x y := by
  unfold ellR; congr 1; ring

lemma ellR_neg (sp : EllSpec) (x y : ℝ) : ellR sp (-x) (-y) = ellR sp x y := by
  unfold ellR; congr 1; ring

lemma ellS_symm (sp : EllSpec) (x y : ℝ) : ellS sp y x = ellS sp x y := by
  unfold ellS; rw [ellR_symm]

lemma ellS_neg (sp : EllSpec) (x y : ℝ) : ellS sp (-x) (-y) = ellS sp x y := by
  unfold ellS; rw [ellR_neg]

lemma ellDex_symm (sp : EllSpec) (x y : ℝ) : ellDex sp y x = ellDex sp x y := by
  unfold ellDex; rw [ellS_symm]

lemma ellDex_neg (sp : EllSpec) (x y : ℝ) : ellDex sp (-x) (-y) = ellDex sp x y := by
  unfold ellDex; rw [ellS_neg]

lemma ellRho_symm (sp : EllSpec) (x y : ℝ) : ellRho sp y x = ellRho sp x y := by
  rw [ellRho_eq_add_dex, ellRho_eq_add_dex, ellDex_symm]

lemma ellRho_neg (sp : EllSpec) (x y : ℝ) : ellRho sp (-x) (-y) = ellRho sp x y := by
  rw [ellRho_eq_add_dex, ellRho_eq_add_dex, ellDex_neg]

lemma ellSy_eq_ellSx_swap (sp : EllSpec) (x y : ℝ) : ellSy sp x y = ellSx sp y x := by
  unfold ellSy ellSx; rw [ellR_symm]; congr 1; ring

lemma ellSx_neg (sp : EllSpec) (x y : ℝ) : ellSx sp (-x) (-y) = -ellSx sp x y := by
  unfold ellSx; rw [ellR_neg]; ring

lemma ellSy_neg (sp : EllSpec) (x y : ℝ) : ellSy sp (-x) (-y) = -ellSy sp x y := by
  unfold ellSy; rw [ellR_neg]; ring

lemma ellSyy_eq_ellSxx_swap (sp : EllSpec) (x y : ℝ) : ellSyy sp x y = ellSxx sp y x := by
  unfold ellSyy ellSxx; rw [ellR_symm]

lemma ellSxx_neg (sp : EllSpec) (x y : ℝ) : ellSxx sp (-x) (-y) = ellSxx sp x y := by
  unfold ellSxx; rw [ellR_neg]; ring

lemma ellSyy_neg (sp : EllSpec) (x y : ℝ) : ellSyy sp (-x) (-y) = ellSyy sp x y := by
  unfold ellSyy; rw [ellR_neg]; ring

lemma ellSxy_symm (sp : EllSpec) (x y : ℝ) : ellSxy sp y x = ellSxy sp x y := by
  unfold ellSxy; rw [ellR_symm]; ring

lemma ellSxy_neg (sp : EllSpec) (x y : ℝ) : ellSxy sp (-x) (-y) = ellSxy sp x y := by
  unfold ellSxy; rw [ellR_neg]; ring

lemma ellYp_eq_ellXp_swap (sp : EllSpec) (x y : ℝ) : ellYp sp x y = ellXp sp y x := by
  unfold ellYp ellXp; rw [ellRho_symm]

lemma ellXp_neg (sp : EllSpec) (x y : ℝ) : ellXp sp (-x) (-y) = -ellXp sp x y := by
  unfold ellXp; rw [ellRho_neg]; ring

lemma ellYp_neg (sp : EllSpec) (x y : ℝ) : ellYp sp (-x) (-y) = -ellYp sp x y := by
  unfold ellYp; rw [ellRho_neg]; ring

lemma ellK_symm (sp : EllSpec) (x y : ℝ) : ellK sp y x = ellK sp x y := by
  unfold ellK; simp only [ellRho_symm]; ring

lemma ellK_neg (sp : EllSpec) (x y : ℝ) : ellK sp (-x) (-y) = ellK sp x y := by
  unfold ellK; simp only [ellRho_neg]; ring

theorem ellBtilde_eq_ellAtilde_swap (sp : EllSpec) (x y : ℝ) :
    ellBtilde sp x y = ellAtilde sp y x := by
  unfold ellBtilde ellAtilde
  simp only [ellDex_symm, ellSy_eq_ellSx_swap, ellSyy_eq_ellSxx_swap, ellYp_eq_ellXp_swap, ellK_symm]

theorem ellAtilde_neg (sp : EllSpec) (x y : ℝ) : ellAtilde sp (-x) (-y) = ellAtilde sp x y := by
  unfold ellAtilde
  simp only [ellDex_neg, ellSx_neg, ellSxx_neg, ellXp_neg, ellK_neg]
  ring

theorem ellBtilde_neg (sp : EllSpec) (x y : ℝ) : ellBtilde sp (-x) (-y) = ellBtilde sp x y := by
  rw [ellBtilde_eq_ellAtilde_swap, ellAtilde_neg, ← ellBtilde_eq_ellAtilde_swap]

theorem ellCtilde_symm (sp : EllSpec) (x y : ℝ) : ellCtilde sp y x = ellCtilde sp x y := by
  unfold ellCtilde
  simp only [ellDex_symm, ellSy_eq_ellSx_swap, ellSxy_symm, ellYp_eq_ellXp_swap, ellK_symm]
  have h1 : ellSx sp y x = ellSy sp x y := (ellSy_eq_ellSx_swap sp x y).symm
  have h2 : ellXp sp y x = ellYp sp x y := (ellYp_eq_ellXp_swap sp x y).symm
  rw [h1, h2]; ring

theorem ellCtilde_neg (sp : EllSpec) (x y : ℝ) : ellCtilde sp (-x) (-y) = ellCtilde sp x y := by
  unfold ellCtilde
  simp only [ellDex_neg, ellSx_neg, ellSy_neg, ellSxy_neg, ellXp_neg, ellYp_neg, ellK_neg]
  ring

lemma ellF_eq_orthant (sp : EllSpec) {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1) :
    ellF sp a b = gaussOrthant (-ellRho sp (gaussInv a) (gaussInv b)) (gaussInv a) (gaussInv b) := by
  unfold ellF
  rw [if_neg (by push Not; exact ⟨ha0, hb0⟩), if_neg (by linarith), if_neg (by linarith)]

lemma ellF_zero_left (sp : EllSpec) (b : ℝ) : ellF sp 0 b = 0 := by unfold ellF; simp
lemma ellF_zero_right (sp : EllSpec) (a : ℝ) : ellF sp a 0 = 0 := by unfold ellF; simp

lemma ellF_one_left (sp : EllSpec) {b : ℝ} (hb0 : 0 ≤ b) : ellF sp 1 b = b := by
  unfold ellF
  rcases eq_or_lt_of_le hb0 with rfl | hbpos
  · simp
  · rw [if_neg (by push Not; exact ⟨by norm_num, hbpos⟩), if_pos le_rfl]

lemma ellF_one_right (sp : EllSpec) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) : ellF sp a 1 = a := by
  unfold ellF
  rcases eq_or_lt_of_le ha0 with rfl | hapos
  · simp
  · rcases eq_or_lt_of_le ha1 with rfl | halt
    · rw [if_neg (by push Not; exact ⟨by norm_num, by norm_num⟩), if_pos le_rfl]
    · rw [if_neg (by push Not; exact ⟨hapos, by norm_num⟩), if_neg (by linarith), if_pos le_rfl]

theorem ellF_symm {sp : EllSpec} (hsp : EllSpecValid sp) {a b : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    ellF sp b a = ellF sp a b := by
  rcases eq_or_lt_of_le ha.1 with rfl | ha0
  · rw [ellF_zero_left, ellF_zero_right]
  rcases eq_or_lt_of_le hb.1 with rfl | hb0
  · rw [ellF_zero_left, ellF_zero_right]
  rcases eq_or_lt_of_le ha.2 with rfl | ha1
  · rw [ellF_one_left sp hb.1, ellF_one_right sp hb.1 hb.2]
  rcases eq_or_lt_of_le hb.2 with rfl | hb1
  · rw [ellF_one_right sp ha.1 ha.2, ellF_one_left sp ha.1]
  rw [ellF_eq_orthant sp hb0 hb1 ha0 ha1, ellF_eq_orthant sp ha0 ha1 hb0 hb1, ellRho_symm]
  exact gaussOrthant_symm (hsp.abs_neg_ellRho_lt_one _ _) _ _

theorem ellF_complement_symm {sp : EllSpec} (hsp : EllSpecValid sp) {a b : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    ellF sp (1 - a) (1 - b) = ellF sp a b + 1 - a - b := by
  rcases eq_or_lt_of_le ha.1 with rfl | ha0
  · rw [sub_zero, ellF_one_left sp (by linarith [hb.2]), ellF_zero_left]; ring
  rcases eq_or_lt_of_le hb.1 with rfl | hb0
  · rw [sub_zero, ellF_one_right sp (by linarith [ha.2]) (by linarith [ha.1]), ellF_zero_right]; ring
  rcases eq_or_lt_of_le ha.2 with rfl | ha1
  · rw [sub_self, ellF_zero_left, ellF_one_left sp hb.1]; ring
  rcases eq_or_lt_of_le hb.2 with rfl | hb1
  · rw [sub_self, ellF_zero_right, ellF_one_right sp ha.1 ha.2]; ring
  rw [ellF_eq_orthant sp (by linarith) (by linarith) (by linarith) (by linarith),
    ellF_eq_orthant sp ha0 ha1 hb0 hb1,
    gaussInv_one_sub ha0 ha1, gaussInv_one_sub hb0 hb1, ellRho_neg,
    gaussOrthant_neg_neg (hsp.abs_neg_ellRho_lt_one _ _),
    gaussCdf_gaussInv ha0 ha1, gaussCdf_gaussInv hb0 hb1]

lemma ellFb_eq_ellFa_swap (sp : EllSpec) (a b : ℝ) : ellFb sp a b = ellFa sp b a := by
  unfold ellFb ellFa
  simp only [ellRho_symm, ellDex_symm, ellSy_eq_ellSx_swap, gaussPdf2_symm]

/-- Sandwich of `ellF` between fixed-correlation Gaussian stabilities `Λ_{-r_ell1}` and `Λ_{-r_ell0}`. -/
theorem ellF_sandwich {sp : EllSpec} (hsp : EllSpecValid sp) {a b : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    gaussLambda (-sp.r_ell1) a b ≤ ellF sp a b ∧ ellF sp a b ≤ gaussLambda (-sp.r_ell0) a b := by
  rcases eq_or_lt_of_le ha.1 with rfl | ha0
  · simp [ellF_zero_left, gaussLambda_zero_left]
  rcases eq_or_lt_of_le hb.1 with rfl | hb0
  · simp [ellF_zero_right, gaussLambda_zero_right]
  rcases eq_or_lt_of_le ha.2 with rfl | ha1
  · simp [ellF_one_left sp hb.1, gaussLambda_one_left _ hb.1]
  rcases eq_or_lt_of_le hb.2 with rfl | hb1
  · simp [ellF_one_right sp ha.1 ha.2, gaussLambda_one_right _ ha.1 ha.2]
  rw [ellF_eq_orthant sp ha0 ha1 hb0 hb1,
    gaussLambda_eq_orthant ha0 ha1 hb0 hb1, gaussLambda_eq_orthant ha0 ha1 hb0 hb1]
  have hmem := ellRho_mem_Icc hsp.r0_lt_r1.le hsp.au_pos.le hsp.av_pos.le hsp.d_pos.le
    (gaussInv a) (gaussInv b)
  refine ⟨gaussOrthant_mono_gamma (by linarith [hsp.r1_lt_one]) (by linarith [hmem.2])
      (by linarith [hsp.r0_pos, hmem.1]) _ _,
    gaussOrthant_mono_gamma (by linarith [hsp.r1_lt_one, hmem.2]) (by linarith [hmem.1])
      (by linarith [hsp.r0_pos]) _ _⟩

lemma ellF_strict_bounds {sp : EllSpec} (hsp : EllSpecValid sp) {a b : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1) :
    0 < ellF sp a b ∧ a + b - 1 < ellF sp a b ∧ ellF sp a b < a ∧ ellF sp a b < b := by
  rw [ellF_eq_orthant sp ha0 ha1 hb0 hb1]
  have h := gaussOrthant_strict_bounds (hsp.abs_neg_ellRho_lt_one (gaussInv a) (gaussInv b))
    (gaussInv a) (gaussInv b)
  rwa [gaussCdf_gaussInv ha0 ha1, gaussCdf_gaussInv hb0 hb1] at h

lemma ellF_bounds {sp : EllSpec} (hsp : EllSpecValid sp) {a b : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    0 ≤ ellF sp a b ∧ a + b - 1 ≤ ellF sp a b ∧ ellF sp a b ≤ a ∧ ellF sp a b ≤ b := by
  have hs := ellF_sandwich hsp ha hb
  have hr1 : |-sp.r_ell1| < 1 := by
    rw [abs_neg, abs_of_pos (lt_trans hsp.r0_pos hsp.r0_lt_r1)]; exact hsp.r1_lt_one
  have hr0 : |-sp.r_ell0| < 1 := by
    rw [abs_neg, abs_of_pos hsp.r0_pos]; exact lt_trans hsp.r0_lt_r1 hsp.r1_lt_one
  have hb1 := gaussLambda_bounds hr1 ha hb
  have hb0 := gaussLambda_bounds hr0 ha hb
  exact ⟨hb1.1.trans hs.1, hb1.2.1.trans hs.1, hs.2.trans hb0.2.2.1, hs.2.trans hb0.2.2.2⟩

/-! ## 2. Lemma 6.2 (Part 1): Exact Variable-Correlation Hessian Formulas -/

/-- Joint differentiability of `(γ, x) ↦ gaussOrthant γ x y` at every `(|γ| < 1, x)`. -/
theorem hasFDerivAt_gaussOrthant_gamma_x {γ : ℝ} (hγ : |γ| < 1) (x y : ℝ) :
    HasFDerivAt (fun p : ℝ × ℝ => gaussOrthant p.1 p.2 y)
      ((gaussPdf2 γ x y) • ContinuousLinearMap.fst ℝ ℝ ℝ +
       (gaussPdf x * gaussCdf ((y - γ * x) / Real.sqrt (1 - γ ^ 2))) •
         ContinuousLinearMap.snd ℝ ℝ ℝ) (γ, x) := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  set L1 : ℝ := gaussPdf2 γ x y
  set L2 : ℝ := gaussPdf x * gaussCdf ((y - γ * x) / Real.sqrt (1 - γ ^ 2))
  let ψ : ℝ × ℝ → ℝ := fun p => gaussPdf p.2 * gaussCdf ((y - p.1 * p.2) / Real.sqrt (1 - p.1 ^ 2))
  have hψ_cont : ContinuousAt ψ (γ, x) := by
    have hs : 0 < 1 - γ ^ 2 := one_sub_sq_pos hγ
    have hsr : ContinuousAt (fun p : ℝ × ℝ => Real.sqrt (1 - p.1 ^ 2)) (γ, x) := by
      have : Continuous (fun p : ℝ × ℝ => Real.sqrt (1 - p.1 ^ 2)) := by fun_prop
      exact this.continuousAt
    have hnum : ContinuousAt (fun p : ℝ × ℝ => y - p.1 * p.2) (γ, x) := by
      have : Continuous (fun p : ℝ × ℝ => y - p.1 * p.2) := by fun_prop
      exact this.continuousAt
    have hq : ContinuousAt (fun p : ℝ × ℝ => (y - p.1 * p.2) / Real.sqrt (1 - p.1 ^ 2)) (γ, x) :=
      hnum.div hsr (Real.sqrt_pos.mpr hs).ne'
    exact (continuous_gaussPdf.comp continuous_snd).continuousAt.mul
      (continuous_gaussCdf.continuousAt.comp hq)
  have hplack : (fun dg : ℝ => gaussOrthant (γ + dg) x y - gaussOrthant γ x y - L1 * dg) =o[𝓝 0]
      (fun dg : ℝ => dg) := by
    have h := (hasDerivAt_gaussOrthant_gamma hγ x y).hasFDerivAt
    rw [hasFDerivAt_iff_isLittleO_nhds_zero] at h
    simpa [L1, ContinuousLinearMap.smulRight_apply, mul_comm] using h
  rw [Asymptotics.isLittleO_iff] at hplack ⊢
  intro c hc
  have hhalf : 0 < c / 2 := by linarith
  have h1 := hplack hhalf
  rw [Metric.eventually_nhds_iff] at h1
  obtain ⟨δ₁, hδ₁, h1⟩ := h1
  have h2 := Metric.continuousAt_iff.mp hψ_cont (c / 2) hhalf
  obtain ⟨δ₂, hδ₂, h2⟩ := h2
  set δ : ℝ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  rw [Metric.eventually_nhds_iff]
  refine ⟨δ, hδ, fun h hh => ?_⟩
  rw [dist_zero_right] at hh
  have hdg : |h.1| < δ := by
    have : ‖h.1‖ ≤ ‖h‖ := norm_fst_le h
    rw [Real.norm_eq_abs] at this; linarith
  have hdx : |h.2| < δ := by
    have : ‖h.2‖ ≤ ‖h‖ := norm_snd_le h
    rw [Real.norm_eq_abs] at this; linarith
  have hdg1 : dist h.1 0 < δ₁ := by
    rw [dist_zero_right, Real.norm_eq_abs]; exact lt_of_lt_of_le hdg (min_le_left _ _)
  have hpl := h1 hdg1
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hpl
  -- Bound `|gaussOrthant (γ + h.1) (x + h.2) y - gaussOrthant (γ + h.1) x y - L2 * h.2| ≤ (c/2) |h.2|` by MVT!
  have hmv_bd : |gaussOrthant (γ + h.1) (x + h.2) y - gaussOrthant (γ + h.1) x y - L2 * h.2| ≤
      (c / 2) * |h.2| := by
    rcases lt_trichotomy h.2 0 with hneg | hzero | hpos
    · obtain ⟨t, ht, hmv⟩ := exists_hasDerivAt_eq_slope (fun s => gaussOrthant (γ + h.1) s y)
        (fun s => ψ (γ + h.1, s)) (by linarith : x + h.2 < x)
        (fun s _ => (hasDerivAt_gaussOrthant_x (γ + h.1) s y).continuousAt.continuousWithinAt)
        (fun s _ => hasDerivAt_gaussOrthant_x (γ + h.1) s y)
      have hne : x - (x + h.2) ≠ 0 := by linarith
      have hdiff : gaussOrthant (γ + h.1) (x + h.2) y - gaussOrthant (γ + h.1) x y =
          ψ (γ + h.1, t) * h.2 := by
        rw [eq_div_iff hne] at hmv; linarith
      rw [hdiff, show ψ (γ + h.1, t) * h.2 - L2 * h.2 = (ψ (γ + h.1, t) - L2) * h.2 by ring, abs_mul]
      have hdist_pt : dist (γ + h.1, t) (γ, x) < δ₂ := by
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
        have ht' : |t - x| < |h.2| :=
          abs_lt.mpr ⟨by linarith [ht.1, abs_of_neg hneg], by linarith [ht.2, abs_of_neg hneg]⟩
        exact max_lt (by simpa using lt_of_lt_of_le hdg (min_le_right _ _))
          (lt_trans ht' (lt_of_lt_of_le hdx (min_le_right _ _)))
      have hψ := h2 hdist_pt
      rw [Real.dist_eq] at hψ
      exact mul_le_mul_of_nonneg_right hψ.le (abs_nonneg _)
    · rw [hzero]; simp
    · obtain ⟨t, ht, hmv⟩ := exists_hasDerivAt_eq_slope (fun s => gaussOrthant (γ + h.1) s y)
        (fun s => ψ (γ + h.1, s)) (by linarith : x < x + h.2)
        (fun s _ => (hasDerivAt_gaussOrthant_x (γ + h.1) s y).continuousAt.continuousWithinAt)
        (fun s _ => hasDerivAt_gaussOrthant_x (γ + h.1) s y)
      have hne : x + h.2 - x ≠ 0 := by linarith
      have hdiff : gaussOrthant (γ + h.1) (x + h.2) y - gaussOrthant (γ + h.1) x y =
          ψ (γ + h.1, t) * h.2 := by
        rw [eq_div_iff hne] at hmv; linarith
      rw [hdiff, show ψ (γ + h.1, t) * h.2 - L2 * h.2 = (ψ (γ + h.1, t) - L2) * h.2 by ring, abs_mul]
      have hdist_pt : dist (γ + h.1, t) (γ, x) < δ₂ := by
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
        have ht' : |t - x| < |h.2| := abs_lt.mpr ⟨by linarith [ht.1, abs_of_pos hpos], by linarith [ht.2, abs_of_pos hpos]⟩
        exact max_lt (by simpa using lt_of_lt_of_le hdg (min_le_right _ _))
          (lt_trans ht' (lt_of_lt_of_le hdx (min_le_right _ _)))
      have hψ := h2 hdist_pt
      rw [Real.dist_eq] at hψ
      exact mul_le_mul_of_nonneg_right hψ.le (abs_nonneg _)
  -- Combine both pieces!
  have hnorm1 : |h.1| ≤ ‖h‖ := by simpa [Real.norm_eq_abs] using norm_fst_le h
  have hnorm2 : |h.2| ≤ ‖h‖ := by simpa [Real.norm_eq_abs] using norm_snd_le h
  have hclm : ((L1 • ContinuousLinearMap.fst ℝ ℝ ℝ + L2 • ContinuousLinearMap.snd ℝ ℝ ℝ) h) =
      L1 * h.1 + L2 * h.2 := by
    simp [smul_eq_mul]
  rw [Real.norm_eq_abs, hclm]
  change |gaussOrthant (γ + h.1) (x + h.2) y - gaussOrthant γ x y - (L1 * h.1 + L2 * h.2)| ≤ c * ‖h‖
  have hsplit : gaussOrthant (γ + h.1) (x + h.2) y - gaussOrthant γ x y - (L1 * h.1 + L2 * h.2) =
      (gaussOrthant (γ + h.1) (x + h.2) y - gaussOrthant (γ + h.1) x y - L2 * h.2) +
      (gaussOrthant (γ + h.1) x y - gaussOrthant γ x y - L1 * h.1) := by ring
  rw [hsplit]
  calc |gaussOrthant (γ + h.1) (x + h.2) y - gaussOrthant (γ + h.1) x y - L2 * h.2 +
          (gaussOrthant (γ + h.1) x y - gaussOrthant γ x y - L1 * h.1)|
      ≤ |gaussOrthant (γ + h.1) (x + h.2) y - gaussOrthant (γ + h.1) x y - L2 * h.2| +
        |gaussOrthant (γ + h.1) x y - gaussOrthant γ x y - L1 * h.1| := abs_add_le _ _
    _ ≤ (c / 2) * |h.2| + (c / 2) * |h.1| := add_le_add hmv_bd hpl
    _ ≤ (c / 2) * ‖h‖ + (c / 2) * ‖h‖ := by nlinarith
    _ = c * ‖h‖ := by ring

/-! ### Exact derivatives of `ellR`, `ellRho`, `ellSx`, `ellSy` -/

lemma hasDerivAt_ellR_x {sp : EllSpec} (hd : 0 < sp.d_ell) (hau : 0 ≤ sp.a_u) (hav : 0 ≤ sp.a_v)
    (x y : ℝ) : HasDerivAt (fun t => ellR sp t y) (ellSx sp x y) x := by
  have hpos : 0 < sp.a_u * (x + y) ^ 2 + sp.a_v * (x - y) ^ 2 + sp.d_ell ^ 2 := by
    nlinarith [sq_nonneg (x + y), sq_nonneg (x - y), sq_pos_of_pos hd]
  have h1 : HasDerivAt (fun t => sp.a_u * (t + y) ^ 2) (2 * sp.a_u * (x + y)) x := by
    have hp := (hasDerivAt_pow 2 (x + y)).comp x ((hasDerivAt_id x).add_const y)
    exact (hp.const_mul sp.a_u).congr_deriv (by ring)
  have h2 : HasDerivAt (fun t => sp.a_v * (t - y) ^ 2) (2 * sp.a_v * (x - y)) x := by
    have hp := (hasDerivAt_pow 2 (x - y)).comp x ((hasDerivAt_id x).sub_const y)
    exact (hp.const_mul sp.a_v).congr_deriv (by ring)
  have h3 := (h1.add h2).add_const (sp.d_ell ^ 2)
  refine (h3.sqrt hpos.ne').congr_deriv ?_
  unfold ellSx ellR
  have hsr : Real.sqrt (sp.a_u * (x + y) ^ 2 + sp.a_v * (x - y) ^ 2 + sp.d_ell ^ 2) ≠ 0 :=
    (Real.sqrt_pos.mpr hpos).ne'
  dsimp only [Pi.add_apply]
  field_simp [hsr]

lemma hasDerivAt_ellR_y {sp : EllSpec} (hd : 0 < sp.d_ell) (hau : 0 ≤ sp.a_u) (hav : 0 ≤ sp.a_v)
    (x y : ℝ) : HasDerivAt (fun t => ellR sp x t) (ellSy sp x y) y := by
  have heq : (fun t => ellR sp x t) = fun t => ellR sp t x := funext fun t => (ellR_symm sp x t).symm
  rw [heq, ellSy_eq_ellSx_swap]
  exact hasDerivAt_ellR_x hd hau hav y x

lemma hasDerivAt_ellDex_x {sp : EllSpec} (hd : 0 < sp.d_ell) (hau : 0 ≤ sp.a_u) (hav : 0 ≤ sp.a_v)
    (x y : ℝ) : HasDerivAt (fun t => ellDex sp t y) (-(ellDex sp x y * ellSx sp x y)) x := by
  have hneg : HasDerivAt (fun t => -(ellR sp t y - sp.d_ell)) (-ellSx sp x y) x :=
    ((hasDerivAt_ellR_x hd hau hav x y).sub_const sp.d_ell).neg
  have h := (hneg.exp).const_mul (ellDelta sp)
  exact h.congr_deriv (by unfold ellDex ellS; ring)

lemma hasDerivAt_ellDex_y {sp : EllSpec} (hd : 0 < sp.d_ell) (hau : 0 ≤ sp.a_u) (hav : 0 ≤ sp.a_v)
    (x y : ℝ) : HasDerivAt (fun t => ellDex sp x t) (-(ellDex sp x y * ellSy sp x y)) y := by
  have hneg : HasDerivAt (fun t => -(ellR sp x t - sp.d_ell)) (-ellSy sp x y) y :=
    ((hasDerivAt_ellR_y hd hau hav x y).sub_const sp.d_ell).neg
  have h := (hneg.exp).const_mul (ellDelta sp)
  exact h.congr_deriv (by unfold ellDex ellS; ring)

lemma hasDerivAt_ellRho_x {sp : EllSpec} (hd : 0 < sp.d_ell) (hau : 0 ≤ sp.a_u) (hav : 0 ≤ sp.a_v)
    (x y : ℝ) : HasDerivAt (fun t => ellRho sp t y) (-(ellDex sp x y * ellSx sp x y)) x := by
  have heq : (fun t => ellRho sp t y) = fun t => sp.r_ell0 + ellDex sp t y := funext fun t => rfl
  rw [heq]
  exact (hasDerivAt_ellDex_x hd hau hav x y).const_add sp.r_ell0

lemma hasDerivAt_ellRho_y {sp : EllSpec} (hd : 0 < sp.d_ell) (hau : 0 ≤ sp.a_u) (hav : 0 ≤ sp.a_v)
    (x y : ℝ) : HasDerivAt (fun t => ellRho sp x t) (-(ellDex sp x y * ellSy sp x y)) y := by
  have heq : (fun t => ellRho sp x t) = fun t => sp.r_ell0 + ellDex sp x t := funext fun t => rfl
  rw [heq]
  exact (hasDerivAt_ellDex_y hd hau hav x y).const_add sp.r_ell0

lemma hasDerivAt_ellSx_x {sp : EllSpec} (hd : 0 < sp.d_ell) (hau : 0 ≤ sp.a_u) (hav : 0 ≤ sp.a_v)
    (x y : ℝ) : HasDerivAt (fun t => ellSx sp t y) (ellSxx sp x y) x := by
  have hR : 0 < ellR sp x y := ellR_pos hd hau hav x y
  have hnum : HasDerivAt (fun t => sp.a_u * (t + y) + sp.a_v * (t - y)) (sp.a_u + sp.a_v) x := by
    have h1 := ((hasDerivAt_id x).add_const y).const_mul sp.a_u
    have h2 := ((hasDerivAt_id x).sub_const y).const_mul sp.a_v
    exact (h1.add h2).congr_deriv (by ring)
  have hq := hnum.div (hasDerivAt_ellR_x hd hau hav x y) hR.ne'
  refine hq.congr_deriv ?_
  have hR2 := ellR_sq hau hav x y
  unfold ellSxx ellSx
  field_simp [hR.ne']
  rw [hR2]; ring

lemma hasDerivAt_ellSx_y {sp : EllSpec} (hd : 0 < sp.d_ell) (hau : 0 ≤ sp.a_u) (hav : 0 ≤ sp.a_v)
    (x y : ℝ) : HasDerivAt (fun t => ellSx sp x t) (ellSxy sp x y) y := by
  have hR : 0 < ellR sp x y := ellR_pos hd hau hav x y
  have hnum : HasDerivAt (fun t => sp.a_u * (x + t) + sp.a_v * (x - t)) (sp.a_u - sp.a_v) y := by
    have h1 := ((hasDerivAt_id y).const_add x).const_mul sp.a_u
    have h2 := ((hasDerivAt_id y).const_sub x).const_mul sp.a_v
    exact (h1.add h2).congr_deriv (by ring)
  have hq := hnum.div (hasDerivAt_ellR_y hd hau hav x y) hR.ne'
  refine hq.congr_deriv ?_
  have hR2 := ellR_sq hau hav x y
  unfold ellSxy ellSy
  field_simp [hR.ne']
  rw [hR2]; ring

/-! ### Exact first derivatives of `ellF` on `(0, 1)²` -/

theorem hasDerivAt_ellF_a {sp : EllSpec} (hsp : EllSpecValid sp) {a b : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1) :
    HasDerivAt (fun t => ellF sp t b) (ellFa sp a b) a := by
  have heq : (fun t => ellF sp t b) =ᶠ[𝓝 a]
      fun t => gaussOrthant (-ellRho sp (gaussInv t) (gaussInv b)) (gaussInv t) (gaussInv b) := by
    filter_upwards [Ioo_mem_nhds ha0 ha1] with t ht
    exact ellF_eq_orthant sp ht.1 ht.2 hb0 hb1
  refine HasDerivAt.congr_of_eventuallyEq ?_ heq
  set x := gaussInv a
  set y := gaussInv b
  have hx_d : HasDerivAt gaussInv (1 / gaussPdf x) a := hasDerivAt_gaussInv ha0 ha1
  have hg_d : HasDerivAt (fun t => -ellRho sp (gaussInv t) y)
      (ellDex sp x y * ellSx sp x y / gaussPdf x) a := by
    have h1 := ((hasDerivAt_ellRho_x hsp.d_pos hsp.au_pos.le hsp.av_pos.le x y).neg).comp a hx_d
    exact h1.congr_deriv (by ring)
  have hcomp := (hasFDerivAt_gaussOrthant_gamma_x (hsp.abs_neg_ellRho_lt_one x y) x y).comp_hasDerivAt
    a (hg_d.prodMk hx_d)
  refine hcomp.congr_deriv ?_
  have hclm : ∀ (c1 c2 d1 d2 : ℝ),
      ((c1 • ContinuousLinearMap.fst ℝ ℝ ℝ + c2 • ContinuousLinearMap.snd ℝ ℝ ℝ) (d1, d2)) =
      c1 * d1 + c2 * d2 := fun c1 c2 d1 d2 => by simp [smul_eq_mul]
  rw [hclm]
  unfold ellFa
  dsimp only [x, y]
  have hpx : gaussPdf (gaussInv a) ≠ 0 := (gaussPdf_pos _).ne'
  have harg : (gaussInv b - -ellRho sp (gaussInv a) (gaussInv b) * gaussInv a) /
      Real.sqrt (1 - (-ellRho sp (gaussInv a) (gaussInv b)) ^ 2) =
      (gaussInv b + ellRho sp (gaussInv a) (gaussInv b) * gaussInv a) /
      Real.sqrt (1 - ellRho sp (gaussInv a) (gaussInv b) ^ 2) := by
    rw [neg_sq]; ring
  rw [harg]
  field_simp [hpx]; ring

theorem hasDerivAt_ellF_b {sp : EllSpec} (hsp : EllSpecValid sp) {a b : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1) :
    HasDerivAt (fun t => ellF sp a t) (ellFb sp a b) b := by
  have heq : (fun t => ellF sp a t) =ᶠ[𝓝 b] fun t => ellF sp t a := by
    filter_upwards [Ioo_mem_nhds hb0 hb1] with t ht
    exact (ellF_symm hsp ⟨ha0.le, ha1.le⟩ ⟨ht.1.le, ht.2.le⟩).symm
  rw [ellFb_eq_ellFa_swap]
  exact (hasDerivAt_ellF_a hsp hb0 hb1 ha0 ha1).congr_of_eventuallyEq heq

/-! ### Exact second derivatives of `ellF` on `(0, 1)²` (Lemma 6.2) -/

/-- Exact helper: `x`-derivative of `φ₂(x, y; -ρ(x, y))`. -/
private lemma hasDerivAt_gaussPdf2_ellRho_x {sp : EllSpec} (hsp : EllSpecValid sp) (x y : ℝ) :
    HasDerivAt (fun u => gaussPdf2 (-ellRho sp u y) u y)
      ((-ellXp sp x y - ellK sp x y * ellDex sp x y * ellSx sp x y) *
        gaussPdf2 (-ellRho sp x y) x y) x := by
  have hρ_lt : |ellRho sp x y| < 1 := hsp.abs_ellRho_lt_one x y
  have hs : 0 < 1 - ellRho sp x y ^ 2 := one_sub_sq_pos hρ_lt
  have hsr : 0 < Real.sqrt (1 - ellRho sp x y ^ 2) := Real.sqrt_pos.mpr hs
  have hρ_d := hasDerivAt_ellRho_x hsp.d_pos hsp.au_pos.le hsp.av_pos.le x y
  have hrew : (fun u => gaussPdf2 (-ellRho sp u y) u y) = fun u =>
      (1 / (2 * Real.pi)) * (1 / Real.sqrt (1 - ellRho sp u y ^ 2)) *
        Real.exp (-(u ^ 2 + 2 * ellRho sp u y * u * y + y ^ 2) / (2 * (1 - ellRho sp u y ^ 2))) := by
    ext u; unfold gaussPdf2
    rw [neg_sq, show 1 / (2 * Real.pi * Real.sqrt (1 - ellRho sp u y ^ 2)) =
      (1 / (2 * Real.pi)) * (1 / Real.sqrt (1 - ellRho sp u y ^ 2)) from (one_div_mul_one_div _ _).symm]
    congr 2; ring
  rw [hrew]
  set ρ := ellRho sp x y
  set ρ' := -(ellDex sp x y * ellSx sp x y)
  have hs_d : HasDerivAt (fun u => 1 - ellRho sp u y ^ 2) (-2 * ρ * ρ') x := by
    have h := ((hasDerivAt_pow 2 (ellRho sp x y)).comp x hρ_d).const_sub 1
    exact h.congr_deriv (by dsimp only [ρ, ρ']; ring)
  have hsr_d : HasDerivAt (fun u => Real.sqrt (1 - ellRho sp u y ^ 2))
      (-ρ * ρ' / Real.sqrt (1 - ρ ^ 2)) x := by
    refine (hs_d.sqrt hs.ne').congr_deriv ?_
    dsimp only [ρ, ρ']; field_simp [hsr.ne']
  have hinv_d : HasDerivAt (fun u => 1 / Real.sqrt (1 - ellRho sp u y ^ 2))
      ((ρ * ρ' / (1 - ρ ^ 2)) * (1 / Real.sqrt (1 - ρ ^ 2))) x := by
    have heq : (fun u => 1 / Real.sqrt (1 - ellRho sp u y ^ 2)) =
        fun u => (Real.sqrt (1 - ellRho sp u y ^ 2))⁻¹ := funext fun u => one_div _
    rw [heq]
    refine (hsr_d.inv hsr.ne').congr_deriv ?_
    have hsq : Real.sqrt (1 - ellRho sp x y ^ 2) ^ 2 = 1 - ellRho sp x y ^ 2 := Real.sq_sqrt hs.le
    dsimp only [ρ, ρ']
    field_simp [hsr.ne', hs.ne']
    rw [show Real.sqrt (1 - ellRho sp x y ^ 2) ^ 3 =
      (1 - ellRho sp x y ^ 2) * Real.sqrt (1 - ellRho sp x y ^ 2) by rw [pow_succ, hsq]]
  have hnum_d : HasDerivAt (fun u => -(u ^ 2 + 2 * ellRho sp u y * u * y + y ^ 2))
      (-(2 * x + 2 * y * (ρ' * x + ρ))) x := by
    have ha : HasDerivAt (fun u : ℝ => u ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
    have hb : HasDerivAt (fun u : ℝ => 2 * ellRho sp u y * u * y)
        (2 * y * (ρ' * x + ρ)) x := by
      have heq : (fun u : ℝ => 2 * ellRho sp u y * u * y) =
          fun u => (2 * y) * (ellRho sp u y * u) := funext fun u => by ring
      rw [heq]
      exact ((hρ_d.mul (hasDerivAt_id x)).const_mul (2 * y)).congr_deriv
        (by simp only [id_eq]; dsimp only [ρ, ρ']; ring)
    have hsum : HasDerivAt (fun u : ℝ => u ^ 2 + 2 * ellRho sp u y * u * y + y ^ 2)
        (2 * x + 2 * y * (ρ' * x + ρ)) x := (ha.add hb).add_const (y ^ 2)
    exact hsum.neg.congr_deriv (by ring)
  have hden_d : HasDerivAt (fun u => 2 * (1 - ellRho sp u y ^ 2)) (-4 * ρ * ρ') x :=
    (hs_d.const_mul 2).congr_deriv (by ring)
  have hq_d : HasDerivAt
      (fun u => -(u ^ 2 + 2 * ellRho sp u y * u * y + y ^ 2) / (2 * (1 - ellRho sp u y ^ 2)))
      (((-(2 * x + 2 * y * (ρ' * x + ρ))) * (2 * (1 - ρ ^ 2)) -
        -(x ^ 2 + 2 * ρ * x * y + y ^ 2) * (-4 * ρ * ρ')) / (2 * (1 - ρ ^ 2)) ^ 2) x :=
    hnum_d.div hden_d (by positivity : 2 * (1 - ellRho sp x y ^ 2) ≠ 0)
  have hprod := (hinv_d.const_mul (1 / (2 * Real.pi))).mul hq_d.exp
  refine hprod.congr_deriv ?_
  unfold gaussPdf2 ellXp ellK
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  rw [neg_sq]
  dsimp only [ρ, ρ']
  have heq_exp : -(x ^ 2 - 2 * -ellRho sp x y * x * y + y ^ 2) / (2 * (1 - ellRho sp x y ^ 2)) =
      -(x ^ 2 + 2 * ellRho sp x y * x * y + y ^ 2) / (2 * (1 - ellRho sp x y ^ 2)) := by ring
  rw [heq_exp]
  field_simp [hs.ne', hsr.ne', hpi]
  ring

/-- Exact helper: `y`-derivative of `φ₂(x, y; -ρ(x, y))`. -/
private lemma hasDerivAt_gaussPdf2_ellRho_y {sp : EllSpec} (hsp : EllSpecValid sp) (x y : ℝ) :
    HasDerivAt (fun v => gaussPdf2 (-ellRho sp x v) x v)
      ((-ellYp sp x y - ellK sp x y * ellDex sp x y * ellSy sp x y) *
        gaussPdf2 (-ellRho sp x y) x y) y := by
  have heq : (fun v => gaussPdf2 (-ellRho sp x v) x v) = fun v => gaussPdf2 (-ellRho sp v x) v x :=
    funext fun v => by rw [ellRho_symm, gaussPdf2_symm]
  rw [heq, ellYp_eq_ellXp_swap, ellK_symm, ellDex_symm, ellSy_eq_ellSx_swap, ellRho_symm, gaussPdf2_symm]
  exact hasDerivAt_gaussPdf2_ellRho_x hsp y x

/-- **Lemma 6.2 (`F_{aa}`)**: on `(0, 1)²`,
`∂_a F_a(a, b) = (φ₂(x, y; -ρ) / φ(x)²) * ellAtilde sp x y`. -/
theorem hasDerivAt_ellFa_a {sp : EllSpec} (hsp : EllSpecValid sp) {a b : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (_hb0 : 0 < b) (_hb1 : b < 1) :
    HasDerivAt (fun t => ellFa sp t b)
      ((gaussPdf2 (-ellRho sp (gaussInv a) (gaussInv b)) (gaussInv a) (gaussInv b) /
        gaussPdf (gaussInv a) ^ 2) * ellAtilde sp (gaussInv a) (gaussInv b)) a := by
  set x := gaussInv a
  set y := gaussInv b
  set ρ := ellRho sp x y
  have hρ_lt : |ρ| < 1 := hsp.abs_ellRho_lt_one x y
  have hs : 0 < 1 - ρ ^ 2 := one_sub_sq_pos hρ_lt
  have hsr : 0 < Real.sqrt (1 - ρ ^ 2) := Real.sqrt_pos.mpr hs
  have hpx : 0 < gaussPdf x := gaussPdf_pos x
  -- Differentiate `u ↦ ellFa_x(u)` at `x`, then compose with `gaussInv` at `a`!
  let faX : ℝ → ℝ := fun u =>
    gaussCdf ((y + ellRho sp u y * u) / Real.sqrt (1 - ellRho sp u y ^ 2)) +
      (ellDex sp u y * ellSx sp u y / gaussPdf u) * gaussPdf2 (-ellRho sp u y) u y
  have hρ_d := hasDerivAt_ellRho_x hsp.d_pos hsp.au_pos.le hsp.av_pos.le x y
  have hdex_d := hasDerivAt_ellDex_x hsp.d_pos hsp.au_pos.le hsp.av_pos.le x y
  have hsx_d := hasDerivAt_ellSx_x hsp.d_pos hsp.au_pos.le hsp.av_pos.le x y
  -- 1. Derivative of `u ↦ Φ((y + ρ u) / √(1 - ρ²))`:
  have hnum_d : HasDerivAt (fun u => y + ellRho sp u y * u)
      (ρ - ellDex sp x y * ellSx sp x y * x) x := by
    exact ((hρ_d.mul (hasDerivAt_id x)).const_add y).congr_deriv
      (by simp only [id_eq]; dsimp only [ρ]; ring)
  have hden_d : HasDerivAt (fun u => Real.sqrt (1 - ellRho sp u y ^ 2))
      (ρ * ellDex sp x y * ellSx sp x y / Real.sqrt (1 - ρ ^ 2)) x := by
    have h1 : HasDerivAt (fun u => 1 - ellRho sp u y ^ 2)
        (2 * ρ * ellDex sp x y * ellSx sp x y) x := by
      refine (((hasDerivAt_pow 2 (ellRho sp x y)).comp x hρ_d).const_sub 1).congr_deriv ?_
      dsimp only [ρ]; ring
    refine (h1.sqrt hs.ne').congr_deriv ?_
    dsimp only [ρ]; field_simp [hsr.ne']
  have hw_d : HasDerivAt (fun u => (y + ellRho sp u y * u) / Real.sqrt (1 - ellRho sp u y ^ 2))
      ((ρ - ellXp sp x y * ellDex sp x y * ellSx sp x y) / Real.sqrt (1 - ρ ^ 2)) x := by
    refine (hnum_d.div hden_d hsr.ne').congr_deriv ?_
    have hsq : Real.sqrt (1 - ellRho sp x y ^ 2) ^ 2 = 1 - ellRho sp x y ^ 2 := Real.sq_sqrt hs.le
    unfold ellXp; dsimp only [ρ] at hs hsr ⊢
    field_simp [hsr.ne', hs.ne']
    rw [hsq]; ring
  have hterm1 : HasDerivAt
      (fun u => gaussCdf ((y + ellRho sp u y * u) / Real.sqrt (1 - ellRho sp u y ^ 2)))
      ((gaussPdf2 (-ρ) x y / gaussPdf x) * (ρ - ellXp sp x y * ellDex sp x y * ellSx sp x y)) x := by
    refine ((hasDerivAt_gaussCdf _).comp x hw_d).congr_deriv ?_
    have hcond := gaussPdf2_eq_cond_x (hsp.abs_neg_ellRho_lt_one x y) x y
    rw [neg_sq, show y - -ellRho sp x y * x = y + ellRho sp x y * x by ring] at hcond
    dsimp only [ρ]
    rw [hcond]
    field_simp [hsr.ne', hpx.ne']
  -- 2. Derivative of `u ↦ (dex * sx / φ(u)) * φ₂(u, y; -ρ)`:
  have hcoef_d : HasDerivAt (fun u => ellDex sp u y * ellSx sp u y / gaussPdf u)
      ((ellDex sp x y * (ellSxx sp x y - ellSx sp x y ^ 2 + x * ellSx sp x y)) / gaussPdf x) x := by
    have hmul : HasDerivAt (fun u => ellDex sp u y * ellSx sp u y)
        (-(ellDex sp x y * ellSx sp x y) * ellSx sp x y + ellDex sp x y * ellSxx sp x y) x :=
      hdex_d.mul hsx_d
    refine (hmul.div (hasDerivAt_gaussPdf x) hpx.ne').congr_deriv ?_
    field_simp [hpx.ne']; ring
  have hterm2 := hcoef_d.mul (hasDerivAt_gaussPdf2_ellRho_x hsp x y)
  have hfaX : HasDerivAt faX ((gaussPdf2 (-ρ) x y / gaussPdf x) * ellAtilde sp x y) x := by
    refine (hterm1.add hterm2).congr_deriv ?_
    unfold ellAtilde
    dsimp only [ρ]
    set G := gaussPdf2 (-ellRho sp x y) x y
    rw [ellRho_eq_add_dex]
    field_simp [hpx.ne']
    ring
  have hcomp := hfaX.comp a (hasDerivAt_gaussInv ha0 ha1)
  have heq_fun : (fun t => ellFa sp t b) = fun t => faX (gaussInv t) := funext fun t => rfl
  rw [heq_fun]
  refine hcomp.congr_deriv ?_
  dsimp only [x, y, ρ]
  field_simp [hpx.ne']

/-- **Lemma 6.2 (`F_{bb}`)**: on `(0, 1)²`,
`∂_b F_b(a, b) = (φ₂(x, y; -ρ) / φ(y)²) * ellBtilde sp x y`. -/
theorem hasDerivAt_ellFb_b {sp : EllSpec} (hsp : EllSpecValid sp) {a b : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1) :
    HasDerivAt (fun t => ellFb sp a t)
      ((gaussPdf2 (-ellRho sp (gaussInv a) (gaussInv b)) (gaussInv a) (gaussInv b) /
        gaussPdf (gaussInv b) ^ 2) * ellBtilde sp (gaussInv a) (gaussInv b)) b := by
  have heq : (fun t => ellFb sp a t) = fun t => ellFa sp t a :=
    funext fun t => ellFb_eq_ellFa_swap sp a t
  rw [heq, ellBtilde_eq_ellAtilde_swap, ellRho_symm, gaussPdf2_symm]
  exact hasDerivAt_ellFa_a hsp hb0 hb1 ha0 ha1

/-- **Lemma 6.2 (`F_{ab}`)**: on `(0, 1)²`,
`∂_b F_a(a, b) = (φ₂(x, y; -ρ) / (φ(x) φ(y))) * ellCtilde sp x y`. -/
theorem hasDerivAt_ellFa_b {sp : EllSpec} (hsp : EllSpecValid sp) {a b : ℝ}
    (_ha0 : 0 < a) (_ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1) :
    HasDerivAt (fun t => ellFa sp a t)
      ((gaussPdf2 (-ellRho sp (gaussInv a) (gaussInv b)) (gaussInv a) (gaussInv b) /
        (gaussPdf (gaussInv a) * gaussPdf (gaussInv b))) * ellCtilde sp (gaussInv a) (gaussInv b)) b := by
  set x := gaussInv a
  set y := gaussInv b
  set ρ := ellRho sp x y
  have hρ_lt : |ρ| < 1 := hsp.abs_ellRho_lt_one x y
  have hs : 0 < 1 - ρ ^ 2 := one_sub_sq_pos hρ_lt
  have hsr : 0 < Real.sqrt (1 - ρ ^ 2) := Real.sqrt_pos.mpr hs
  have hpx : 0 < gaussPdf x := gaussPdf_pos x
  have hpy : 0 < gaussPdf y := gaussPdf_pos y
  let faY : ℝ → ℝ := fun v =>
    gaussCdf ((v + ellRho sp x v * x) / Real.sqrt (1 - ellRho sp x v ^ 2)) +
      (ellDex sp x v * ellSx sp x v / gaussPdf x) * gaussPdf2 (-ellRho sp x v) x v
  have hρ_d := hasDerivAt_ellRho_y hsp.d_pos hsp.au_pos.le hsp.av_pos.le x y
  have hdex_d := hasDerivAt_ellDex_y hsp.d_pos hsp.au_pos.le hsp.av_pos.le x y
  have hsx_d := hasDerivAt_ellSx_y hsp.d_pos hsp.au_pos.le hsp.av_pos.le x y
  have hnum_d : HasDerivAt (fun v => v + ellRho sp x v * x)
      (1 - ellDex sp x y * ellSy sp x y * x) y := by
    exact ((hasDerivAt_id y).add (hρ_d.mul_const x)).congr_deriv (by ring)
  have hden_d : HasDerivAt (fun v => Real.sqrt (1 - ellRho sp x v ^ 2))
      (ρ * ellDex sp x y * ellSy sp x y / Real.sqrt (1 - ρ ^ 2)) y := by
    have h1 : HasDerivAt (fun v => 1 - ellRho sp x v ^ 2)
        (2 * ρ * ellDex sp x y * ellSy sp x y) y := by
      refine (((hasDerivAt_pow 2 (ellRho sp x y)).comp y hρ_d).const_sub 1).congr_deriv ?_
      dsimp only [ρ]; ring
    refine (h1.sqrt hs.ne').congr_deriv ?_
    dsimp only [ρ]; field_simp [hsr.ne']
  have hw_d : HasDerivAt (fun v => (v + ellRho sp x v * x) / Real.sqrt (1 - ellRho sp x v ^ 2))
      ((1 - ellXp sp x y * ellDex sp x y * ellSy sp x y) / Real.sqrt (1 - ρ ^ 2)) y := by
    refine (hnum_d.div hden_d hsr.ne').congr_deriv ?_
    have hsq : Real.sqrt (1 - ellRho sp x y ^ 2) ^ 2 = 1 - ellRho sp x y ^ 2 := Real.sq_sqrt hs.le
    unfold ellXp; dsimp only [ρ] at hs hsr ⊢
    field_simp [hsr.ne', hs.ne']
    rw [hsq]; ring
  have hterm1 : HasDerivAt
      (fun v => gaussCdf ((v + ellRho sp x v * x) / Real.sqrt (1 - ellRho sp x v ^ 2)))
      ((gaussPdf2 (-ρ) x y / gaussPdf x) * (1 - ellXp sp x y * ellDex sp x y * ellSy sp x y)) y := by
    refine ((hasDerivAt_gaussCdf _).comp y hw_d).congr_deriv ?_
    have hcond := gaussPdf2_eq_cond_x (hsp.abs_neg_ellRho_lt_one x y) x y
    rw [neg_sq, show y - -ellRho sp x y * x = y + ellRho sp x y * x by ring] at hcond
    dsimp only [ρ]
    rw [hcond]
    field_simp [hsr.ne', hpx.ne']
  have hcoef_d : HasDerivAt (fun v => ellDex sp x v * ellSx sp x v / gaussPdf x)
      ((ellDex sp x y * (ellSxy sp x y - ellSx sp x y * ellSy sp x y)) / gaussPdf x) y := by
    exact ((hdex_d.mul hsx_d).div_const (gaussPdf x)).congr_deriv (by ring)
  have hterm2 := hcoef_d.mul (hasDerivAt_gaussPdf2_ellRho_y hsp x y)
  have hfaY : HasDerivAt faY ((gaussPdf2 (-ρ) x y / gaussPdf x) * ellCtilde sp x y) y := by
    refine (hterm1.add hterm2).congr_deriv ?_
    unfold ellCtilde
    dsimp only [ρ]
    field_simp [hpx.ne']
    ring
  have hcomp := hfaY.comp b (hasDerivAt_gaussInv hb0 hb1)
  have heq_fun : (fun t => ellFa sp a t) = fun t => faY (gaussInv t) := funext fun t => rfl
  rw [heq_fun]
  refine hcomp.congr_deriv ?_
  dsimp only [x, y, ρ]
  field_simp [hpx.ne', hpy.ne']


end YuQ9.Ell
