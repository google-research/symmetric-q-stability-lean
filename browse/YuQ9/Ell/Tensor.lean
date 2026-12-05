/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/
import QStab.Fourier.Basic
import QStab.Fourier.HCAux
import YuQ9.Ell.Defs

/-!
# `YuQ9.Ell.Tensor`: 2-Point Tensorization to Box-Uniform, Separable, and 4-Hinge `f`-Channel Bounds

Formalizes Proposition 6.1 of `refs/yu_q9_end_to_end_proof.tex`:

1. **Correlated Expectation `corrExpect r F`** and `Option`-splitting (`corrExpect_option`).
2. **2-Point Tensorization (`two_point_tensor_corr`, `two_point_tensor_mul`)**:
   via `QStab.HC.cube_induction`, any `TwoPointValid r Φ` (`|r| ≤ 1`) satisfies
   `Φ (E A) (E B) ≤ corrExpect r (fun x y => Φ (A x) (B y)) ≤ E (fun x => A x * T r B x)`
   for all `[0, 1]`-valued `A, B : (ι → Bool) → ℝ`.
3. **Proposition 6.1(a) — 1-function Lorenz bound (`lorenz_one_func`, `lorenz_one_func_box`)**
   and all four single-step channels (`b`, `1 - b`, half-weight reflected `u`, half-weight
   reflected `v`).
4. **Proposition 6.1(b) — Separable 1-step bound `U_{b,1}(τ; β)` (`lorenz_separable_one_step`)**.
5. **Proposition 6.1(c) — Quarter-weighted 4-hinge `f`-channel cut (`lorenz_f_channel_four_hinge`)**,
   including the degenerate `r_box = 0` endpoint, partial-noise Jensen, cube reflection
   preserving `β`, and full-cube Markov contraction.
-/

namespace YuQ9.Ell

open Finset Set QStab QStab.HC

universe u v

/-! ## 1. Correlated Expectation `corrExpect` -/

section CorrExpect

variable {α : Type u} [Fintype α] [DecidableEq α]

/-- Correlated expectation `E_{(X, Y) ~ r}[F(X, Y)]` on the Boolean cube `α → Bool`. -/
noncomputable def corrExpect (r : ℝ) (F : (α → Bool) → (α → Bool) → ℝ) : ℝ :=
  E (fun x => ∑ y : α → Bool, (∏ i, kfac r (x i) (y i)) * F x y)

lemma corrExpect_mul (r : ℝ) (A B : (α → Bool) → ℝ) :
    corrExpect r (fun x y => A x * B y) = E (fun x => A x * T r B x) := by
  unfold corrExpect T
  congr 1; funext x
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => by ring

lemma corrExpect_mono {r : ℝ} (hr : |r| ≤ 1) {F G : (α → Bool) → (α → Bool) → ℝ}
    (hFG : ∀ x y, F x y ≤ G x y) : corrExpect r F ≤ corrExpect r G := by
  have hk_nn : ∀ a b : Bool, 0 ≤ kfac r a b := by
    intro a b
    have hr' := abs_le.mp hr
    unfold kfac; split_ifs <;> linarith
  unfold corrExpect
  apply E_mono
  intro x
  refine Finset.sum_le_sum fun y _ => ?_
  exact mul_le_mul_of_nonneg_left (hFG x y) (Finset.prod_nonneg fun i _ => hk_nn _ _)

lemma corrExpect_of_isEmpty [IsEmpty α] (r : ℝ) (F : (α → Bool) → (α → Bool) → ℝ)
    (x₀ : α → Bool) : corrExpect r F = F x₀ x₀ := by
  unfold corrExpect
  rw [E_of_isEmpty _ x₀, Fintype.sum_unique]
  simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul]
  congr 1
  exact Subsingleton.elim _ _

lemma corrExpect_comp_equiv {β : Type v} [Fintype β] [DecidableEq β] (e : α ≃ β)
    (r : ℝ) (F : (β → Bool) → (β → Bool) → ℝ) :
    corrExpect r (fun x y : α → Bool => F (x ∘ e.symm) (y ∘ e.symm)) = corrExpect r F := by
  unfold corrExpect
  have hinner : ∀ x : α → Bool,
      ∑ y : α → Bool, (∏ i, kfac r (x i) (y i)) * F (x ∘ e.symm) (y ∘ e.symm) =
      ∑ y : β → Bool, (∏ j, kfac r ((x ∘ e.symm) j) (y j)) * F (x ∘ e.symm) y := by
    intro x
    refine Fintype.sum_equiv (e.arrowCongr (Equiv.refl Bool)) _ _ fun y => ?_
    congr 1
    exact (Equiv.prod_comp e.symm (fun i => kfac r (x i) (y i))).symm
  simp_rw [hinner]
  exact E_comp_equiv e (fun x : β → Bool => ∑ y : β → Bool, (∏ j, kfac r (x j) (y j)) * F x y)

/-- Splitting `corrExpect` on `Option α` over the new coordinate `none`. -/
lemma corrExpect_option (r : ℝ) (F : (Option α → Bool) → (Option α → Bool) → ℝ) :
    corrExpect r F =
      ((1 + r) / 4) * (corrExpect r (fun x y => F (ocons true x) (ocons true y)) +
                       corrExpect r (fun x y => F (ocons false x) (ocons false y))) +
      ((1 - r) / 4) * (corrExpect r (fun x y => F (ocons true x) (ocons false y)) +
                       corrExpect r (fun x y => F (ocons false x) (ocons true y))) := by
  unfold corrExpect
  rw [E_option]
  have hsplit : ∀ (c : Bool) (x : α → Bool),
      ∑ y : Option α → Bool, (∏ i, kfac r (ocons c x i) (y i)) * F (ocons c x) y =
      kfac r c true * (∑ y : α → Bool, (∏ i, kfac r (x i) (y i)) * F (ocons c x) (ocons true y)) +
      kfac r c false * (∑ y : α → Bool, (∏ i, kfac r (x i) (y i)) * F (ocons c x) (ocons false y)) := by
    intro c x
    rw [sum_cube_option]
    simp only [Fintype.prod_option, ocons_none, ocons_some, mul_assoc, ← Finset.mul_sum]
  simp_rw [hsplit, E_add, E_smul]
  simp only [kfac, ite_true, Bool.false_eq_true, Bool.true_eq_false, ite_false]
  ring

end CorrExpect

/-! ## 2. General 2-Point Tensorization (`cube_induction`) -/

/-- **2-Point Tensorization (Correlated Form):**
For `|r| ≤ 1`, any `TwoPointValid r Φ`, and any `[0, 1]`-valued `A, B : (ι → Bool) → ℝ`,
`Φ (E A) (E B) ≤ E_{(X, Y) ~ r}[Φ(A(X), B(Y))]`. -/
theorem two_point_tensor_corr {ι : Type u} [Fintype ι] [DecidableEq ι]
    {r : ℝ} (hr : |r| ≤ 1) {Φ : ℝ → ℝ → ℝ} (hΦ : TwoPointValid r Φ)
    {A B : (ι → Bool) → ℝ} (hA : ∀ x, A x ∈ Icc (0 : ℝ) 1) (hB : ∀ x, B x ∈ Icc (0 : ℝ) 1) :
    Φ (E A) (E B) ≤ corrExpect r (fun x y => Φ (A x) (B y)) := by
  suffices h : ∀ (A B : (ι → Bool) → ℝ),
      (∀ x, A x ∈ Icc (0 : ℝ) 1) → (∀ x, B x ∈ Icc (0 : ℝ) 1) →
      Φ (E A) (E B) ≤ corrExpect r (fun x y => Φ (A x) (B y)) from h A B hA hB
  refine cube_induction (P := fun α [Fintype α] [DecidableEq α] =>
    ∀ (A B : (α → Bool) → ℝ), (∀ x, A x ∈ Icc (0 : ℝ) 1) → (∀ x, B x ∈ Icc (0 : ℝ) 1) →
      Φ (E A) (E B) ≤ corrExpect r (fun x y => Φ (A x) (B y))) ?_ ?_ ?_ ι
  · intro α β _ _ _ _ e hα A B hA hB
    have h1 := hα (fun x => A (x ∘ e.symm)) (fun x => B (x ∘ e.symm))
      (fun x => hA _) (fun x => hB _)
    rw [E_comp_equiv e A, E_comp_equiv e B,
      corrExpect_comp_equiv e r (fun x y => Φ (A x) (B y))] at h1
    exact h1
  · intro α _ _ _ A B _ _
    let x₀ : α → Bool := fun i => IsEmpty.elim ‹IsEmpty α› i
    rw [E_of_isEmpty A x₀, E_of_isEmpty B x₀, corrExpect_of_isEmpty r _ x₀]
  · intro α _ _ ih A B hA hB
    set AT : (α → Bool) → ℝ := fun x => A (ocons true x)
    set AF : (α → Bool) → ℝ := fun x => A (ocons false x)
    set BT : (α → Bool) → ℝ := fun x => B (ocons true x)
    set BF : (α → Bool) → ℝ := fun x => B (ocons false x)
    have hAT : ∀ x, AT x ∈ Icc (0 : ℝ) 1 := fun x => hA _
    have hAF : ∀ x, AF x ∈ Icc (0 : ℝ) 1 := fun x => hA _
    have hBT : ∀ x, BT x ∈ Icc (0 : ℝ) 1 := fun x => hB _
    have hBF : ∀ x, BF x ∈ Icc (0 : ℝ) 1 := fun x => hB _
    have hE_Icc : ∀ (f : (α → Bool) → ℝ), (∀ x, f x ∈ Icc (0 : ℝ) 1) → E f ∈ Icc (0 : ℝ) 1 := by
      intro f hf
      exact ⟨E_nonneg_of fun x => (hf x).1, by simpa [E_const] using E_mono fun x => (hf x).2⟩
    have hr' := abs_le.mp hr
    have hw1 : 0 ≤ (1 + r) / 4 := by linarith
    have hw2 : 0 ≤ (1 - r) / 4 := by linarith
    have hTT := ih AT BT hAT hBT
    have hFF := ih AF BF hAF hBF
    have hTF := ih AT BF hAT hBF
    have hFT := ih AF BT hAF hBT
    have h2pt := hΦ.twoPt_nonneg
      ((E AT + E AF) / 2) ((E BT + E BF) / 2)
      ((E AT - E AF) / 2) ((E BT - E BF) / 2)
      (by convert hE_Icc AT hAT using 1; ring)
      (by convert hE_Icc AF hAF using 1; ring)
      (by convert hE_Icc BT hBT using 1; ring)
      (by convert hE_Icc BF hBF using 1; ring)
    unfold twoPtOp at h2pt
    have ha1 : (E AT + E AF) / 2 + (E AT - E AF) / 2 = E AT := by ring
    have ha2 : (E AT + E AF) / 2 - (E AT - E AF) / 2 = E AF := by ring
    have hb1 : (E BT + E BF) / 2 + (E BT - E BF) / 2 = E BT := by ring
    have hb2 : (E BT + E BF) / 2 - (E BT - E BF) / 2 = E BF := by ring
    rw [ha1, ha2, hb1, hb2] at h2pt
    rw [E_option A, E_option B, corrExpect_option]
    calc Φ ((E AT + E AF) / 2) ((E BT + E BF) / 2)
        ≤ ((1 + r) / 4) * (Φ (E AT) (E BT) + Φ (E AF) (E BF)) +
          ((1 - r) / 4) * (Φ (E AT) (E BF) + Φ (E AF) (E BT)) := by linarith
      _ ≤ ((1 + r) / 4) * (corrExpect r (fun x y => Φ (AT x) (BT y)) +
                           corrExpect r (fun x y => Φ (AF x) (BF y))) +
          ((1 - r) / 4) * (corrExpect r (fun x y => Φ (AT x) (BF y)) +
                           corrExpect r (fun x y => Φ (AF x) (BT y))) := by
          gcongr

/-- **2-Point Tensorization (Bilinear / Product Form):**
For `|r| ≤ 1`, any `TwoPointValid r Φ`, and any `[0, 1]`-valued `A, B : (ι → Bool) → ℝ`,
`Φ (E A) (E B) ≤ E[A · T_r B]`. -/
theorem two_point_tensor_mul {ι : Type u} [Fintype ι] [DecidableEq ι]
    {r : ℝ} (hr : |r| ≤ 1) {Φ : ℝ → ℝ → ℝ} (hΦ : TwoPointValid r Φ)
    {A B : (ι → Bool) → ℝ} (hA : ∀ x, A x ∈ Icc (0 : ℝ) 1) (hB : ∀ x, B x ∈ Icc (0 : ℝ) 1) :
    Φ (E A) (E B) ≤ E (fun x => A x * T r B x) := by
  calc Φ (E A) (E B)
      ≤ corrExpect r (fun x y => Φ (A x) (B y)) := two_point_tensor_corr hr hΦ hA hB
    _ ≤ corrExpect r (fun x y => A x * B y) :=
        corrExpect_mono hr fun x y => hΦ.le_mul (hA x) (hB y)
    _ = E (fun x => A x * T r B x) := corrExpect_mul r A B

/-! ## 3. Self-Adjointness and Markov Hinge Contraction Helpers -/

section Helpers

variable {ι : Type u} [Fintype ι] [DecidableEq ι]

private lemma E_sub_fn (f g : (ι → Bool) → ℝ) : E (fun x => f x - g x) = E f - E g := by
  have : (fun x => f x - g x) = fun x => f x + (-1 : ℝ) * g x := funext fun x => by ring
  rw [this, E_add, E_smul]; ring

private lemma T_sub_fn (r : ℝ) (f g : (ι → Bool) → ℝ) (x : ι → Bool) :
    T r (fun y => f y - g y) x = T r f x - T r g x := by
  have : (fun y => f y - g y) = fun y => f y + (-1 : ℝ) * g y := funext fun y => by ring
  rw [this, T_add, T_smul]; ring

private lemma E_mul_T_selfAdj (r : ℝ) (f g : (ι → Bool) → ℝ) :
    E (fun x => f x * T r g x) = E (fun x => T r f x * g x) := by
  rw [plancherel, plancherel]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [fc_T, fc_T]; ring

private lemma T_zero_eq_E (f : (ι → Bool) → ℝ) (x : ι → Bool) : T 0 f x = E f := by
  rw [T_eq_sum_fc]
  rw [Finset.sum_eq_single ∅]
  · simp [fc_empty, chi_empty]
  · intro S _ hS
    rw [zero_pow (Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hS))]
    ring
  · intro h; exact absurd (Finset.mem_univ ∅) h

/-- Jensen's inequality for the convex hinge `x ↦ max (x - τ) 0` under `T_ρ` (`|ρ| ≤ 1`). -/
lemma E_hinge_T_le {ρ : ℝ} (hρ : |ρ| ≤ 1) (f : (ι → Bool) → ℝ) (τ : ℝ) :
    E (fun x => max (T ρ f x - τ) 0) ≤ E (fun x => max (f x - τ) 0) := by
  have hk_nn : ∀ (x y : ι → Bool), 0 ≤ ∏ i, kfac ρ (x i) (y i) := fun x y =>
    Finset.prod_nonneg fun i _ => by
      have h := abs_le.mp hρ; unfold kfac; split_ifs <;> linarith
  have hpt : ∀ x : ι → Bool, max (T ρ f x - τ) 0 ≤ T ρ (fun y => max (f y - τ) 0) x := by
    intro x
    unfold T
    apply max_le
    · calc (∑ y : ι → Bool, (∏ i, kfac ρ (x i) (y i)) * f y) - τ
          = (∑ y : ι → Bool, (∏ i, kfac ρ (x i) (y i)) * f y) - (∑ y : ι → Bool, ∏ i, kfac ρ (x i) (y i)) * τ := by
              rw [kernel_sum_one, one_mul]
        _ = ∑ y : ι → Bool, (∏ i, kfac ρ (x i) (y i)) * (f y - τ) := by
              rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
              exact Finset.sum_congr rfl fun y _ => by ring
        _ ≤ ∑ y : ι → Bool, (∏ i, kfac ρ (x i) (y i)) * max (f y - τ) 0 := by
              refine Finset.sum_le_sum fun y _ =>
                mul_le_mul_of_nonneg_left (le_max_left _ _) (hk_nn x y)
    · exact Finset.sum_nonneg fun y _ => mul_nonneg (hk_nn x y) (le_max_right _ _)
  calc E (fun x => max (T ρ f x - τ) 0)
      ≤ E (T ρ (fun y => max (f y - τ) 0)) := E_mono hpt
    _ = E (fun x => max (f x - τ) 0) := E_T ρ _

/-- Markov contraction monotonicity: for `0 ≤ r' ≤ r ≤ 1`,
`E[(T_{r'} h - τ)_+] ≤ E[(T_r h - τ)_+]`. -/
lemma E_hinge_T_mono_r {r' r : ℝ} (hr'0 : 0 ≤ r') (hrr : r' ≤ r) (hr1 : r ≤ 1)
    (h : (ι → Bool) → ℝ) (τ : ℝ) :
    E (fun x => max (T r' h x - τ) 0) ≤ E (fun x => max (T r h x - τ) 0) := by
  rcases eq_or_lt_of_le (le_trans hr'0 hrr) with rfl | hr_pos
  · have hr'eq : r' = 0 := le_antisymm hrr hr'0
    subst hr'eq; exact le_rfl
  · have hratio : |r' / r| ≤ 1 := by
      rw [abs_of_nonneg (div_nonneg hr'0 hr_pos.le)]
      exact (div_le_one hr_pos).mpr hrr
    have hcomp : (fun x => max (T r' h x - τ) 0) =
        fun x => max (T (r' / r) (T r h) x - τ) 0 := by
      funext x; rw [T_T, div_mul_cancel₀ r' hr_pos.ne']
    rw [hcomp]
    exact E_hinge_T_le hratio (T r h) τ

end Helpers

/-! ## 4. Proposition 6.1(a): 1-Function Lorenz Bound and Channel Corollaries -/

/-- **Proposition 6.1(a) — 1-Function Lorenz Tail Bound:**
For `0 ≤ r' ≤ r ≤ 1`, `TwoPointValid r Φ`, any `[0, 1]`-valued `h : (ι → Bool) → ℝ`, and `τ ∈ ℝ`:
`E[(T_{r'} h - τ)_+] ≤ U_Φ(τ; E[h])`. -/
theorem lorenz_one_func {ι : Type u} [Fintype ι] [DecidableEq ι]
    {r' r : ℝ} (hr'0 : 0 ≤ r') (hrr : r' ≤ r) (hr1 : r ≤ 1)
    {Φ : ℝ → ℝ → ℝ} (hΦ : TwoPointValid r Φ)
    {h : (ι → Bool) → ℝ} (hh : ∀ x, h x ∈ Icc (0 : ℝ) 1) (τ : ℝ) :
    E (fun x => max (T r' h x - τ) 0) ≤ U_Phi Φ τ (E h) := by
  have hr_abs : |r| ≤ 1 := abs_le.mpr ⟨by linarith, hr1⟩
  have hEh : E h ∈ Icc (0 : ℝ) 1 :=
    ⟨E_nonneg_of fun x => (hh x).1, by simpa [E_const] using E_mono fun x => (hh x).2⟩
  -- Step 1: reduce `r'` to `r` by Markov contraction.
  refine (E_hinge_T_mono_r hr'0 hrr hr1 h τ).trans ?_
  -- Step 2: indicator `ψ = 1_{T_r h > τ}` with mean `α = E[ψ] ∈ [0, 1]`.
  let ψ : (ι → Bool) → ℝ := fun x => if τ < T r h x then 1 else 0
  have hψ : ∀ x, ψ x ∈ Icc (0 : ℝ) 1 := fun x => by
    dsimp [ψ]; split_ifs <;> norm_num
  have hEψ : E ψ ∈ Icc (0 : ℝ) 1 :=
    ⟨E_nonneg_of fun x => (hψ x).1, by simpa [E_const] using E_mono fun x => (hψ x).2⟩
  have hhinge : (fun x => max (T r h x - τ) 0) = fun x => (T r h x - τ) * ψ x := by
    funext x; dsimp [ψ]
    split_ifs with hlt
    · rw [mul_one, max_eq_left (by linarith)]
    · rw [mul_zero, max_eq_right (by linarith)]
  have hrewrite : E (fun x => (T r h x - τ) * ψ x) =
      (1 - τ) * E ψ - E (fun x => (1 - h x) * T r ψ x) := by
    have h1 : (fun x => (T r h x - τ) * ψ x) = fun x => T r h x * ψ x - τ * ψ x :=
      funext fun x => by ring
    have h2 : (fun x => (1 - h x) * T r ψ x) = fun x => T r ψ x - h x * T r ψ x :=
      funext fun x => by ring
    rw [h1, E_sub_fn, E_smul, ← E_mul_T_selfAdj r h ψ, h2, E_sub_fn, E_T]
    ring
  have h1mh : ∀ x, (1 - h x) ∈ Icc (0 : ℝ) 1 := fun x => ⟨by linarith [(hh x).2], by linarith [(hh x).1]⟩
  have hE1mh : E (fun x => 1 - h x) = 1 - E h := by
    rw [E_sub_fn, E_const]
  have htensor := two_point_tensor_mul hr_abs hΦ h1mh hψ
  rw [hE1mh] at htensor
  rw [hhinge, hrewrite]
  have hobj : (1 - τ) * E ψ - E (fun x => (1 - h x) * T r ψ x) ≤ lorenzObj Φ τ (E h) (E ψ) := by
    unfold lorenzObj; linarith
  exact hobj.trans (lorenzObj_le_U_Phi hΦ τ hEh hEψ)

/-- Box-uniform 1-function Lorenz bound: if `E[h] ≤ μ_hi ≤ 1`, then
`E[(T_{r'} h - τ)_+] ≤ U_Φ(τ; μ_hi)`. -/
theorem lorenz_one_func_box {ι : Type u} [Fintype ι] [DecidableEq ι]
    {r' r : ℝ} (hr'0 : 0 ≤ r') (hrr : r' ≤ r) (hr1 : r ≤ 1)
    {Φ : ℝ → ℝ → ℝ} (hΦ : TwoPointValid r Φ)
    {h : (ι → Bool) → ℝ} (hh : ∀ x, h x ∈ Icc (0 : ℝ) 1)
    {μ_hi : ℝ} (hμ_le : E h ≤ μ_hi) (hμ_hi1 : μ_hi ≤ 1) (τ : ℝ) :
    E (fun x => max (T r' h x - τ) 0) ≤ U_Phi Φ τ μ_hi := by
  have hEh : E h ∈ Icc (0 : ℝ) 1 :=
    ⟨E_nonneg_of fun x => (hh x).1, by simpa [E_const] using E_mono fun x => (hh x).2⟩
  have hμ_mem : μ_hi ∈ Icc (0 : ℝ) 1 := ⟨le_trans hEh.1 hμ_le, hμ_hi1⟩
  exact (lorenz_one_func hr'0 hrr hr1 hΦ hh τ).trans (monotoneOn_U_Phi hΦ τ hEh hμ_mem hμ_le)

section Channels

variable {ι : Type u} [Fintype ι] [DecidableEq ι]

/-- **`b`-channel Lorenz bound** (Proposition 6.1(a)):
`E[(b - τ)_+] ≤ U_Φ(τ; B_hi)` for `b = T_{r'} d`, `d ∈ {0, 1}`, `E[d] ≤ B_hi ≤ 1`. -/
theorem lorenz_channel_b {r' r B_hi : ℝ} (hr'0 : 0 ≤ r') (hrr : r' ≤ r) (hr1 : r ≤ 1)
    {Φ : ℝ → ℝ → ℝ} (hΦ : TwoPointValid r Φ)
    {d : (ι → Bool) → ℝ} (hd : ∀ z, d z ∈ Icc (0 : ℝ) 1)
    (hB_hi : E d ≤ B_hi) (hB_hi1 : B_hi ≤ 1) (τ : ℝ) :
    E (fun z => max (T r' d z - τ) 0) ≤ U_Phi Φ τ B_hi :=
  lorenz_one_func_box hr'0 hrr hr1 hΦ hd hB_hi hB_hi1 τ

/-- **`(1 - b)`-channel Lorenz bound** (Proposition 6.1(a)):
`E[(1 - b - τ)_+] ≤ U_Φ(τ; 1 - B_lo)` for `b = T_{r'} d`, `0 ≤ B_lo ≤ E[d]`. -/
theorem lorenz_channel_one_sub_b {r' r B_lo : ℝ} (hr'0 : 0 ≤ r') (hrr : r' ≤ r) (hr1 : r ≤ 1)
    {Φ : ℝ → ℝ → ℝ} (hΦ : TwoPointValid r Φ)
    {d : (ι → Bool) → ℝ} (hd : ∀ z, d z ∈ Icc (0 : ℝ) 1)
    (hB_lo0 : 0 ≤ B_lo) (hB_lo : B_lo ≤ E d) (τ : ℝ) :
    E (fun z => max (1 - T r' d z - τ) 0) ≤ U_Phi Φ τ (1 - B_lo) := by
  have h1md : ∀ z, 1 - d z ∈ Icc (0 : ℝ) 1 := fun z => ⟨by linarith [(hd z).2], by linarith [(hd z).1]⟩
  have hT : ∀ z, T r' (fun y => 1 - d y) z = 1 - T r' d z := fun z => by
    rw [T_sub_fn, T_const]
  have hE : E (fun z => 1 - d z) = 1 - E d := by rw [E_sub_fn, E_const]
  have hrew : (fun z => max (1 - T r' d z - τ) 0) = fun z => max (T r' (fun y => 1 - d y) z - τ) 0 :=
    funext fun z => by rw [hT z]
  rw [hrew]
  exact lorenz_one_func_box hr'0 hrr hr1 hΦ h1md (by linarith) (by linarith) τ

/-- **Reflection-invariant `u`-channel Lorenz bound** (Proposition 6.1(a)):
`E[((u₁ - τ)_+ + (u₂ - τ)_+) / 2] ≤ U_Φ(τ; (1 - B_lo) / 2)`,
where `u₁ = (1 - b + a)/2`, `u₂ = (1 - b - a)/2`, `a = T_{r'} c`, `b = T_{r'} d`. -/
theorem lorenz_channel_u {r' r B_lo : ℝ} (hr'0 : 0 ≤ r') (hrr : r' ≤ r) (hr1 : r ≤ 1)
    {Φ : ℝ → ℝ → ℝ} (hΦ : TwoPointValid r Φ)
    {c d : (ι → Bool) → ℝ}
    (hcd_abs : ∀ z, |c z| + d z ≤ 1) (hd0 : ∀ z, 0 ≤ d z)
    (hc_bal : E c = 0) (hB_lo0 : 0 ≤ B_lo) (hB_lo : B_lo ≤ E d) (τ : ℝ) :
    E (fun z => (max ((1 - T r' d z + T r' c z) / 2 - τ) 0 +
                 max ((1 - T r' d z - T r' c z) / 2 - τ) 0) / 2) ≤
      U_Phi Φ τ ((1 - B_lo) / 2) := by
  let u1_src : (ι → Bool) → ℝ := fun z => (1 - d z + c z) / 2
  let u2_src : (ι → Bool) → ℝ := fun z => (1 - d z - c z) / 2
  have hu1_mem : ∀ z, u1_src z ∈ Icc (0 : ℝ) 1 := fun z => by
    have hab := abs_le.mp (le_trans (le_add_of_nonneg_right (hd0 z)) (hcd_abs z))
    have h1 := abs_le.mp (show |c z| ≤ 1 - d z by linarith [hcd_abs z])
    dsimp [u1_src]; constructor <;> linarith [hd0 z]
  have hu2_mem : ∀ z, u2_src z ∈ Icc (0 : ℝ) 1 := fun z => by
    have h1 := abs_le.mp (show |c z| ≤ 1 - d z by linarith [hcd_abs z])
    dsimp [u2_src]; constructor <;> linarith [hd0 z]
  have hTu1 : ∀ z, T r' u1_src z = (1 - T r' d z + T r' c z) / 2 := fun z => by
    have h : u1_src = fun y => (1 / 2 : ℝ) * (((fun _ => (1 : ℝ)) y - d y) + c y) :=
      funext fun y => by dsimp [u1_src]; ring
    rw [h, T_smul, T_add, T_sub_fn, T_const]; ring
  have hTu2 : ∀ z, T r' u2_src z = (1 - T r' d z - T r' c z) / 2 := fun z => by
    have h : u2_src = fun y => (1 / 2 : ℝ) * (((fun _ => (1 : ℝ)) y - d y) - c y) :=
      funext fun y => by dsimp [u2_src]; ring
    rw [h, T_smul, T_sub_fn, T_sub_fn, T_const]; ring
  have hEu1 : E u1_src = (1 - E d) / 2 := by
    have h : u1_src = fun y => (1 / 2 : ℝ) * (((fun _ => (1 : ℝ)) y - d y) + c y) :=
      funext fun y => by dsimp [u1_src]; ring
    rw [h, E_smul, E_add, E_sub_fn, E_const, hc_bal]; ring
  have hEu2 : E u2_src = (1 - E d) / 2 := by
    have h : u2_src = fun y => (1 / 2 : ℝ) * (((fun _ => (1 : ℝ)) y - d y) - c y) :=
      funext fun y => by dsimp [u2_src]; ring
    rw [h, E_smul, E_sub_fn, E_sub_fn, E_const, hc_bal]; ring
  have hb1 := lorenz_one_func_box (μ_hi := (1 - B_lo) / 2) hr'0 hrr hr1 hΦ hu1_mem (by linarith) (by linarith) τ
  have hb2 := lorenz_one_func_box (μ_hi := (1 - B_lo) / 2) hr'0 hrr hr1 hΦ hu2_mem (by linarith) (by linarith) τ
  simp_rw [hTu1] at hb1
  simp_rw [hTu2] at hb2
  rw [← E_half_add]
  linarith

/-- **Reflection-invariant `v`-channel Lorenz bound** (Proposition 6.1(a)):
`E[((v₁ - τ)_+ + (v₂ - τ)_+) / 2] ≤ U_Φ(τ; (1 + B_hi) / 2)`,
where `v₁ = (1 + b + a)/2`, `v₂ = (1 + b - a)/2`, `a = T_{r'} c`, `b = T_{r'} d`. -/
theorem lorenz_channel_v {r' r B_hi : ℝ} (hr'0 : 0 ≤ r') (hrr : r' ≤ r) (hr1 : r ≤ 1)
    {Φ : ℝ → ℝ → ℝ} (hΦ : TwoPointValid r Φ)
    {c d : (ι → Bool) → ℝ}
    (hcd_abs : ∀ z, |c z| + d z ≤ 1) (hd0 : ∀ z, 0 ≤ d z)
    (hc_bal : E c = 0) (hB_hi : E d ≤ B_hi) (hB_hi1 : B_hi ≤ 1) (τ : ℝ) :
    E (fun z => (max ((1 + T r' d z + T r' c z) / 2 - τ) 0 +
                 max ((1 + T r' d z - T r' c z) / 2 - τ) 0) / 2) ≤
      U_Phi Φ τ ((1 + B_hi) / 2) := by
  let v1_src : (ι → Bool) → ℝ := fun z => (1 + d z + c z) / 2
  let v2_src : (ι → Bool) → ℝ := fun z => (1 + d z - c z) / 2
  have hv1_mem : ∀ z, v1_src z ∈ Icc (0 : ℝ) 1 := fun z => by
    have h1 := abs_le.mp (show |c z| ≤ 1 - d z by linarith [hcd_abs z])
    dsimp [v1_src]; constructor <;> linarith [hd0 z]
  have hv2_mem : ∀ z, v2_src z ∈ Icc (0 : ℝ) 1 := fun z => by
    have h1 := abs_le.mp (show |c z| ≤ 1 - d z by linarith [hcd_abs z])
    dsimp [v2_src]; constructor <;> linarith [hd0 z]
  have hTv1 : ∀ z, T r' v1_src z = (1 + T r' d z + T r' c z) / 2 := fun z => by
    have h : v1_src = fun y => (1 / 2 : ℝ) * (((fun _ => (1 : ℝ)) y + d y) + c y) :=
      funext fun y => by dsimp [v1_src]; ring
    rw [h, T_smul, T_add, T_add, T_const]; ring
  have hTv2 : ∀ z, T r' v2_src z = (1 + T r' d z - T r' c z) / 2 := fun z => by
    have h : v2_src = fun y => (1 / 2 : ℝ) * (((fun _ => (1 : ℝ)) y + d y) - c y) :=
      funext fun y => by dsimp [v2_src]; ring
    rw [h, T_smul, T_sub_fn, T_add, T_const]; ring
  have hEv1 : E v1_src = (1 + E d) / 2 := by
    have h : v1_src = fun y => (1 / 2 : ℝ) * (((fun _ => (1 : ℝ)) y + d y) + c y) :=
      funext fun y => by dsimp [v1_src]; ring
    rw [h, E_smul, E_add, E_add, E_const, hc_bal]; ring
  have hEv2 : E v2_src = (1 + E d) / 2 := by
    have h : v2_src = fun y => (1 / 2 : ℝ) * (((fun _ => (1 : ℝ)) y + d y) - c y) :=
      funext fun y => by dsimp [v2_src]; ring
    rw [h, E_smul, E_sub_fn, E_add, E_const, hc_bal]; ring
  have hb1 := lorenz_one_func_box (μ_hi := (1 + B_hi) / 2) hr'0 hrr hr1 hΦ hv1_mem (by linarith) (by linarith) τ
  have hb2 := lorenz_one_func_box (μ_hi := (1 + B_hi) / 2) hr'0 hrr hr1 hΦ hv2_mem (by linarith) (by linarith) τ
  simp_rw [hTv1] at hb1
  simp_rw [hTv2] at hb2
  rw [← E_half_add]
  linarith

end Channels

/-! ## 5. Proposition 6.1(b): Separable 1-Step Bound `U_{b,1}(τ; β)` -/

/-- Lift of a section pair `(c, d)` on `ι → Bool` to `g(x₁, z) = c(z) + x₁ d(z)` on `Option ι → Bool`. -/
def sectionLift {ι : Type u} (c d : (ι → Bool) → ℝ) (x : Option ι → Bool) : ℝ :=
  c (fun i => x (some i)) + sgn (x none) * d (fun i => x (some i))

/-- Positive indicator `g_+(x) = (1 + g(x)) / 2` for `g(x₁, z) = c(z) + x₁ d(z)`. -/
noncomputable def sectionLiftPlus {ι : Type u} (c d : (ι → Bool) → ℝ) (x : Option ι → Bool) : ℝ :=
  (1 + sectionLift c d x) / 2

lemma T_sectionLift {ι : Type u} [Fintype ι] [DecidableEq ι]
    (r : ℝ) (c d : (ι → Bool) → ℝ) (x₁ : Bool) (z : ι → Bool) :
    T r (sectionLift c d) (ocons x₁ z) = T r c z + r * sgn x₁ * T r d z := by
  rw [T_option]
  have h1 : (fun y => (sectionLift c d (ocons true y) + sectionLift c d (ocons false y)) / 2) = c := by
    funext y; simp [sectionLift, sgn]; ring
  have h2 : (fun y => (sectionLift c d (ocons true y) - sectionLift c d (ocons false y)) / 2) = d := by
    funext y; simp [sectionLift, sgn]
  rw [h1, h2]

lemma T_sectionLiftPlus {ι : Type u} [Fintype ι] [DecidableEq ι]
    (r : ℝ) (c d : (ι → Bool) → ℝ) (x₁ : Bool) (z : ι → Bool) :
    T r (sectionLiftPlus c d) (ocons x₁ z) = (1 + T r c z + r * sgn x₁ * T r d z) / 2 := by
  have h : sectionLiftPlus c d = fun y => (1 / 2 : ℝ) * ((fun _ => (1 : ℝ)) y + sectionLift c d y) :=
    funext fun y => by dsimp [sectionLiftPlus]; ring
  rw [h, T_smul, T_add, T_const, T_sectionLift]; ring

/-- **Proposition 6.1(b) — Separable 1-Step Lorenz Bound:**
For `0 ≤ r' ≤ r ≤ 1`, `TwoPointValid r Φ`, and section functions `c, d` with `|c| + d ≤ 1`,
`0 ≤ d`, `E[c] = 0`, `β = E[d]`:
`E[(T_{r'} g_+ - τ)_+] ≤ U_{b,1}(τ; β)`. -/
theorem lorenz_separable_one_step {ι : Type u} [Fintype ι] [DecidableEq ι]
    {r' r : ℝ} (hr'0 : 0 ≤ r') (hrr : r' ≤ r) (hr1 : r ≤ 1)
    {Φ : ℝ → ℝ → ℝ} (hΦ : TwoPointValid r Φ)
    {c d : (ι → Bool) → ℝ}
    (hcd_abs : ∀ z, |c z| + d z ≤ 1) (hd0 : ∀ z, 0 ≤ d z)
    (hc_bal : E c = 0) (τ : ℝ) :
    E (fun x => max (T r' (sectionLiftPlus c d) x - τ) 0) ≤ U_b1 r Φ τ (E d) := by
  have hr_abs : |r| ≤ 1 := abs_le.mpr ⟨by linarith, hr1⟩
  have hr' := abs_le.mp hr_abs
  have hw1 : 0 ≤ (1 + r) / 4 := by linarith
  have hw2 : 0 ≤ (1 - r) / 4 := by linarith
  -- Step 1: Markov contraction reduces `r'` to `r`.
  refine (E_hinge_T_mono_r hr'0 hrr hr1 (sectionLiftPlus c d) τ).trans ?_
  -- Step 2: indicator `ψ = 1_{T_r g_+ > τ}`.
  set gP : (Option ι → Bool) → ℝ := sectionLiftPlus c d
  let ψ : (Option ι → Bool) → ℝ := fun x => if τ < T r gP x then 1 else 0
  have hψ : ∀ x, ψ x ∈ Icc (0 : ℝ) 1 := fun x => by dsimp [ψ]; split_ifs <;> norm_num
  set ψT : (ι → Bool) → ℝ := fun z => ψ (ocons true z)
  set ψF : (ι → Bool) → ℝ := fun z => ψ (ocons false z)
  set α_p : ℝ := E ψT
  set α_m : ℝ := E ψF
  have hψT : ∀ z, ψT z ∈ Icc (0 : ℝ) 1 := fun z => hψ _
  have hψF : ∀ z, ψF z ∈ Icc (0 : ℝ) 1 := fun z => hψ _
  have hαp : α_p ∈ Icc (0 : ℝ) 1 :=
    ⟨E_nonneg_of fun z => (hψT z).1, by simpa [E_const] using E_mono fun z => (hψT z).2⟩
  have hαm : α_m ∈ Icc (0 : ℝ) 1 :=
    ⟨E_nonneg_of fun z => (hψF z).1, by simpa [E_const] using E_mono fun z => (hψF z).2⟩
  -- Express `E[(T_r g_+ - τ)_+] = (1 - τ) (α_+ + α_-)/2 - E[(1 - g_+) T_r ψ]`.
  have hhinge : (fun x => max (T r gP x - τ) 0) = fun x => (T r gP x - τ) * ψ x := by
    funext x; dsimp [ψ]
    split_ifs with hlt
    · rw [mul_one, max_eq_left (by linarith)]
    · rw [mul_zero, max_eq_right (by linarith)]
  have hEψ : E ψ = (α_p + α_m) / 2 := E_option ψ
  have hrewrite : E (fun x => (T r gP x - τ) * ψ x) =
      (1 - τ) * ((α_p + α_m) / 2) - E (fun x => (1 - gP x) * T r ψ x) := by
    have h1 : (fun x => (T r gP x - τ) * ψ x) = fun x => T r gP x * ψ x - τ * ψ x :=
      funext fun x => by ring
    have h2 : (fun x => (1 - gP x) * T r ψ x) = fun x => T r ψ x - gP x * T r ψ x :=
      funext fun x => by ring
    rw [h1, E_sub_fn, E_smul, ← E_mul_T_selfAdj r gP ψ, h2, E_sub_fn, E_T, hEψ]
    ring
  -- Step 3: Condition on `(x₁, y₁)` and apply `(n - 1)`-dim tensorization to the fibers of `1 - g_+`.
  set A : (Option ι → Bool) → ℝ := fun x => 1 - gP x
  set AT : (ι → Bool) → ℝ := fun z => A (ocons true z)
  set AF : (ι → Bool) → ℝ := fun z => A (ocons false z)
  have hAT_mem : ∀ z, AT z ∈ Icc (0 : ℝ) 1 := fun z => by
    have h1 := abs_le.mp (show |c z| ≤ 1 - d z by linarith [hcd_abs z])
    dsimp [AT, A, gP, sectionLiftPlus, sectionLift, sgn]
    constructor <;> linarith [hd0 z]
  have hAF_mem : ∀ z, AF z ∈ Icc (0 : ℝ) 1 := fun z => by
    have h1 := abs_le.mp (show |c z| ≤ 1 - d z by linarith [hcd_abs z])
    dsimp [AF, A, gP, sectionLiftPlus, sectionLift, sgn]
    constructor <;> linarith [hd0 z]
  have hEAT : E AT = (1 - E d) / 2 := by
    have h : AT = fun z => (1 / 2 : ℝ) * (((fun _ => (1 : ℝ)) z - d z) - c z) :=
      funext fun z => by dsimp [AT, A, gP, sectionLiftPlus, sectionLift, sgn]; ring
    rw [h, E_smul, E_sub_fn, E_sub_fn, E_const, hc_bal]; ring
  have hEAF : E AF = (1 + E d) / 2 := by
    have h : AF = fun z => (1 / 2 : ℝ) * (((fun _ => (1 : ℝ)) z + d z) - c z) :=
      funext fun z => by dsimp [AF, A, gP, sectionLiftPlus, sectionLift, sgn]; ring
    rw [h, E_smul, E_sub_fn, E_add, E_const, hc_bal]; ring
  have hcorr : E (fun x => A x * T r ψ x) =
      ((1 + r) / 4) * (E (fun z => AT z * T r ψT z) + E (fun z => AF z * T r ψF z)) +
      ((1 - r) / 4) * (E (fun z => AT z * T r ψF z) + E (fun z => AF z * T r ψT z)) := by
    rw [← corrExpect_mul, corrExpect_option]
    simp only [corrExpect_mul]; rfl
  have hTT := two_point_tensor_mul hr_abs hΦ hAT_mem hψT
  have hFF := two_point_tensor_mul hr_abs hΦ hAF_mem hψF
  have hTF := two_point_tensor_mul hr_abs hΦ hAT_mem hψF
  have hFT := two_point_tensor_mul hr_abs hΦ hAF_mem hψT
  rw [hEAT] at hTT hTF
  rw [hEAF] at hFF hFT
  have hlower :
      ((1 + r) / 4) * (Φ ((1 - E d) / 2) α_p + Φ ((1 + E d) / 2) α_m) +
      ((1 - r) / 4) * (Φ ((1 - E d) / 2) α_m + Φ ((1 + E d) / 2) α_p) ≤
      E (fun x => A x * T r ψ x) := by
    rw [hcorr]
    gcongr
  have hβ_mem : E d ∈ Icc (-1 : ℝ) 1 := by
    have hd0' : 0 ≤ E d := E_nonneg_of hd0
    have hd1' : E d ≤ 1 := by
      simpa [E_const] using E_mono (g := fun _ => (1 : ℝ)) fun z => by linarith [abs_nonneg (c z), hcd_abs z]
    exact ⟨by linarith, hd1'⟩
  rw [hhinge, hrewrite]
  have hobj : (1 - τ) * ((α_p + α_m) / 2) - E (fun x => (1 - gP x) * T r ψ x) ≤
      lorenzB1Obj r Φ τ (E d) α_p α_m := by
    unfold lorenzB1Obj; linarith
  exact hobj.trans (lorenzB1Obj_le_U_b1 hr_abs hΦ τ hβ_mem hαp hαm)

/-! ## 6. Proposition 6.1(c): Quarter-Weighted 4-Hinge `f`-Channel Cut -/

/-- **Proposition 6.1(c) — Quarter-Weighted 4-Hinge `f`-Channel Cut (including `r_box = 0`):**
For `0 ≤ r' ≤ r_box ≤ r ≤ 1`, `TwoPointValid r Φ`, and section functions `c, d` with
`|c| + d ≤ 1`, `0 ≤ d`, `E[c] = 0`, setting
`f₁(z) = (1 + T_{r'} c(z) + r_box T_{r'} d(z)) / 2` and
`f₂(z) = (1 + T_{r'} c(z) - r_box T_{r'} d(z)) / 2`, we have:
`E[((f₁ - τ)_+ + (1 - f₁ - τ)_+ + (f₂ - τ)_+ + (1 - f₂ - τ)_+) / 4] ≤ min (U_Φ(τ; 1/2)) (U_{b,1}(τ; E[d]))`. -/
theorem lorenz_f_channel_four_hinge {ι : Type u} [Fintype ι] [DecidableEq ι]
    {r' r_box r : ℝ} (hr'0 : 0 ≤ r') (hr'box : r' ≤ r_box) (hboxr : r_box ≤ r) (hr1 : r ≤ 1)
    {Φ : ℝ → ℝ → ℝ} (hΦ : TwoPointValid r Φ)
    {c d : (ι → Bool) → ℝ}
    (hcd_abs : ∀ z, |c z| + d z ≤ 1) (hd0 : ∀ z, 0 ≤ d z)
    (hc_bal : E c = 0) (τ : ℝ) :
    let f1 : (ι → Bool) → ℝ := fun z => (1 + T r' c z + r_box * T r' d z) / 2
    let f2 : (ι → Bool) → ℝ := fun z => (1 + T r' c z - r_box * T r' d z) / 2
    E (fun z => (max (f1 z - τ) 0 + max (1 - f1 z - τ) 0 +
                 max (f2 z - τ) 0 + max (1 - f2 z - τ) 0) / 4) ≤
      min (U_Phi Φ τ (1 / 2)) (U_b1 r Φ τ (E d)) := by
  intro f1 f2
  -- Helper: bound for `g_+` (both `U_Φ(τ; 1/2)` and `U_{b,1}(τ; E d)`) at any `r'' ∈ [0, r]`.
  have hg_bounds : ∀ (c' : (ι → Bool) → ℝ),
      (∀ z, |c' z| + d z ≤ 1) → E c' = 0 →
      ∀ (r'' : ℝ), 0 ≤ r'' → r'' ≤ r →
        E (fun x => max (T r'' (sectionLiftPlus c' d) x - τ) 0) ≤
          min (U_Phi Φ τ (1 / 2)) (U_b1 r Φ τ (E d)) := by
    intro c' hc'd hc'_bal r'' hr''0 hr''r
    have hgP_mem : ∀ x, sectionLiftPlus c' d x ∈ Icc (0 : ℝ) 1 := fun x => by
      have h1 := abs_le.mp (show |c' (fun i => x (some i))| ≤ 1 - d (fun i => x (some i))
        by linarith [hc'd (fun i => x (some i))])
      dsimp [sectionLiftPlus, sectionLift]
      cases x none <;> simp only [sgn, ite_true, Bool.false_eq_true, ite_false] <;>
        constructor <;> linarith [hd0 (fun i => x (some i))]
    have hEgP : E (sectionLiftPlus c' d) = 1 / 2 := by
      rw [E_option]
      have hT : (fun z => sectionLiftPlus c' d (ocons true z)) =
          fun z => (1 / 2 : ℝ) * (((fun _ => (1 : ℝ)) z + c' z) + d z) :=
        funext fun z => by dsimp [sectionLiftPlus, sectionLift, sgn]; ring
      have hF : (fun z => sectionLiftPlus c' d (ocons false z)) =
          fun z => (1 / 2 : ℝ) * (((fun _ => (1 : ℝ)) z + c' z) - d z) :=
        funext fun z => by dsimp [sectionLiftPlus, sectionLift, sgn]; ring
      rw [hT, hF, E_smul, E_smul, E_add, E_add, E_sub_fn, E_add, E_const, hc'_bal]
      ring
    apply le_min
    · have h1 := lorenz_one_func hr''0 hr''r hr1 hΦ hgP_mem τ
      rwa [hEgP] at h1
    · exact lorenz_separable_one_step hr''0 hr''r hr1 hΦ hc'd hd0 hc'_bal τ
  -- Degenerate endpoint `r_box = 0`: `r' = 0`, `f₁ = f₂ = 1/2 = T_0 g_+`.
  rcases eq_or_lt_of_le (le_trans hr'0 hr'box) with rfl | hbox_pos
  · have hr'eq : r' = 0 := le_antisymm hr'box hr'0
    subst hr'eq
    have hf1 : ∀ z, f1 z = 1 / 2 := fun z => by
      dsimp [f1]; rw [T_zero_eq_E, hc_bal]; ring
    have hf2 : ∀ z, f2 z = 1 / 2 := fun z => by
      dsimp [f2]; rw [T_zero_eq_E, hc_bal]; ring
    have hlhs : E (fun z => (max (f1 z - τ) 0 + max (1 - f1 z - τ) 0 +
                             max (f2 z - τ) 0 + max (1 - f2 z - τ) 0) / 4) =
        max (1 / 2 - τ) 0 := by
      have hconst : (fun z => (max (f1 z - τ) 0 + max (1 - f1 z - τ) 0 +
                               max (f2 z - τ) 0 + max (1 - f2 z - τ) 0) / 4) =
          fun _ => max (1 / 2 - τ) 0 := by
        funext z; rw [hf1 z, hf2 z]; ring_nf
      rw [hconst, E_const]
    have hT0g : E (fun x => max (T 0 (sectionLiftPlus c d) x - τ) 0) = max (1 / 2 - τ) 0 := by
      have hEgP : E (sectionLiftPlus c d) = 1 / 2 := by
        rw [E_option]
        have hT : (fun z => sectionLiftPlus c d (ocons true z)) =
            fun z => (1 / 2 : ℝ) * (((fun _ => (1 : ℝ)) z + c z) + d z) :=
          funext fun z => by dsimp [sectionLiftPlus, sectionLift, sgn]; ring
        have hF : (fun z => sectionLiftPlus c d (ocons false z)) =
            fun z => (1 / 2 : ℝ) * (((fun _ => (1 : ℝ)) z + c z) - d z) :=
          funext fun z => by dsimp [sectionLiftPlus, sectionLift, sgn]; ring
        rw [hT, hF, E_smul, E_smul, E_add, E_add, E_sub_fn, E_add, E_const, hc_bal]; ring
      have hpt : (fun x => max (T 0 (sectionLiftPlus c d) x - τ) 0) = fun _ => max (1 / 2 - τ) 0 :=
        funext fun x => by rw [T_zero_eq_E, hEgP]
      rw [hpt, E_const]
    rw [hlhs, ← hT0g]
    exact hg_bounds c hcd_abs hc_bal 0 le_rfl (le_trans hr'0 (le_trans hr'box hboxr))
  -- Non-degenerate case `0 < r_box ≤ r`: 3-step proof (partial-noise Jensen + reflection + contraction).
  have hratio : |r' / r_box| ≤ 1 := by
    rw [abs_of_nonneg (div_nonneg hr'0 hbox_pos.le)]
    exact (div_le_one hbox_pos).mpr hr'box
  -- Step 1a: `E[((f₁ - τ)_+ + (f₂ - τ)_+)/2] ≤ E[(T_{r_box} g_+ - τ)_+]`.
  have hpart_pos : E (fun z => (max (f1 z - τ) 0 + max (f2 z - τ) 0) / 2) ≤
      E (fun x => max (T r_box (sectionLiftPlus c d) x - τ) 0) := by
    rw [← E_half_add, E_option]
    have h1 : ∀ z, f1 z = T (r' / r_box) (fun y => T r_box (sectionLiftPlus c d) (ocons true y)) z := by
      intro z
      have hinner : (fun y => T r_box (sectionLiftPlus c d) (ocons true y)) =
          fun y => (1 / 2 : ℝ) * (((fun _ => (1 : ℝ)) y + T r_box c y) + r_box * T r_box d y) :=
        funext fun y => by rw [T_sectionLiftPlus]; simp [sgn]; ring
      rw [hinner, T_smul, T_add, T_add, T_const, T_smul, T_T, T_T, div_mul_cancel₀ r' hbox_pos.ne']
      dsimp [f1]; ring
    have h2 : ∀ z, f2 z = T (r' / r_box) (fun y => T r_box (sectionLiftPlus c d) (ocons false y)) z := by
      intro z
      have hinner : (fun y => T r_box (sectionLiftPlus c d) (ocons false y)) =
          fun y => (1 / 2 : ℝ) * (((fun _ => (1 : ℝ)) y + T r_box c y) + (-r_box) * T r_box d y) :=
        funext fun y => by rw [T_sectionLiftPlus]; simp [sgn]; ring
      rw [hinner, T_smul, T_add, T_add, T_const, T_smul, T_T, T_T, div_mul_cancel₀ r' hbox_pos.ne']
      dsimp [f2]; ring
    have hJ1 := E_hinge_T_le hratio (fun y => T r_box (sectionLiftPlus c d) (ocons true y)) τ
    have hJ2 := E_hinge_T_le hratio (fun y => T r_box (sectionLiftPlus c d) (ocons false y)) τ
    simp_rw [← h1] at hJ1
    simp_rw [← h2] at hJ2
    linarith
  -- Step 1b + Step 2: reflection `c̃ = -c`, so `1 - f₁ = f₂(c̃)` and `1 - f₂ = f₁(c̃)`.
  let nc : (ι → Bool) → ℝ := fun z => -c z
  have hnc_abs : ∀ z, |nc z| + d z ≤ 1 := fun z => by dsimp [nc]; rw [abs_neg]; exact hcd_abs z
  have hnc_bal : E nc = 0 := by
    have : nc = fun z => (-1 : ℝ) * c z := funext fun z => by dsimp [nc]; ring
    rw [this, E_smul, hc_bal, mul_zero]
  have hTnc : ∀ (ρ : ℝ) (z : ι → Bool), T ρ nc z = -T ρ c z := fun ρ z => by
    have : nc = fun y => (-1 : ℝ) * c y := funext fun y => by dsimp [nc]; ring
    rw [this, T_smul]; ring
  have hpart_neg : E (fun z => (max (1 - f1 z - τ) 0 + max (1 - f2 z - τ) 0) / 2) ≤
      E (fun x => max (T r_box (sectionLiftPlus nc d) x - τ) 0) := by
    rw [← E_half_add, E_option]
    have h1 : ∀ z, 1 - f1 z = T (r' / r_box) (fun y => T r_box (sectionLiftPlus nc d) (ocons false y)) z := by
      intro z
      have hinner : (fun y => T r_box (sectionLiftPlus nc d) (ocons false y)) =
          fun y => (1 / 2 : ℝ) * (((fun _ => (1 : ℝ)) y + T r_box nc y) + (-r_box) * T r_box d y) :=
        funext fun y => by rw [T_sectionLiftPlus]; simp [sgn]; ring
      rw [hinner, T_smul, T_add, T_add, T_const, T_smul, T_T, T_T, div_mul_cancel₀ r' hbox_pos.ne', hTnc]
      dsimp [f1]; ring
    have h2 : ∀ z, 1 - f2 z = T (r' / r_box) (fun y => T r_box (sectionLiftPlus nc d) (ocons true y)) z := by
      intro z
      have hinner : (fun y => T r_box (sectionLiftPlus nc d) (ocons true y)) =
          fun y => (1 / 2 : ℝ) * (((fun _ => (1 : ℝ)) y + T r_box nc y) + r_box * T r_box d y) :=
        funext fun y => by rw [T_sectionLiftPlus]; simp [sgn]; ring
      rw [hinner, T_smul, T_add, T_add, T_const, T_smul, T_T, T_T, div_mul_cancel₀ r' hbox_pos.ne', hTnc]
      dsimp [f2]; ring
    have hJ1 := E_hinge_T_le hratio (fun y => T r_box (sectionLiftPlus nc d) (ocons false y)) τ
    have hJ2 := E_hinge_T_le hratio (fun y => T r_box (sectionLiftPlus nc d) (ocons true y)) τ
    simp_rw [← h1] at hJ1
    simp_rw [← h2] at hJ2
    linarith
  -- Step 3: combine via `hg_bounds` at `r'' = r_box ≤ r`.
  have hB1 := hg_bounds c hcd_abs hc_bal r_box hbox_pos.le hboxr
  have hB2 := hg_bounds nc hnc_abs hnc_bal r_box hbox_pos.le hboxr
  have havg : E (fun z => (max (f1 z - τ) 0 + max (1 - f1 z - τ) 0 +
                           max (f2 z - τ) 0 + max (1 - f2 z - τ) 0) / 4) =
      (E (fun z => (max (f1 z - τ) 0 + max (f2 z - τ) 0) / 2) +
       E (fun z => (max (1 - f1 z - τ) 0 + max (1 - f2 z - τ) 0) / 2)) / 2 := by
    rw [E_half_add]
    congr 1; funext z; ring
  rw [havg]
  linarith

end YuQ9.Ell
