/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/
import YuQ9.Spec
import YuQ9.SpecSanity
import YuQ9.Bridge.Defs
import YuQ9.Reduction.Descartes
import QStab.Stage1.Compression
import QStab.Stage1.Hull

/-!
# `YuQ9.Reduction.SortHull`: Endpoints, Sign Reflection, Monotone Rearrangement, and Convex-Hull Lifts

Provides:
1. Endpoint lemmas (`N = 0`, `N = 1`, `ρ = 0`, `|ρ| = 1`) and sign-reflection symmetry (`ρ < 0 ↦ |ρ|`)
   for arbitrary even potentials (`Sq q`, `F9`, `h2 ((1 + ·)/2)`).
2. Coordinate monotone rearrangement for `F9` via `QStab.Compression.compression_general` applied to
   `-F9`, preserving strict non-dictator separation (because equality forces `g = f ∘ reflectMask m`,
   which preserves `IsDictator`).
3. General convex-hull bounded lifts (`hull_concave_ineq`, `hull_concave_strict`, `hull_convex_ineq`,
   `hull_convex_strict`) reusing `QStab.Hull` geometry, packaged into clean master combinators
   `even_strictConcave_bounded_and_eq` and `even_strictConvex_bounded_and_eq`.
4. The clean master reduction `stageH1H2_of_monotoneQ9Strict` reducing all 7 headlines of Stage H1
   and Stage H2 (`YuQ9AtNineBoolean`, `YuQ9AtNineBounded`, `YuQ9AtNineBoundedEq`,
   `YuQ9Interval29Boolean`, `YuQ9Interval19Boolean`, `YuQ9Interval19Bounded`,
   `YuQ9Interval19BoundedEq`) to the single monotone-Boolean `q = 9` proposition `MonotoneQ9Strict`.
-/

namespace YuQ9.Reduction.SortHull

open YuQ9.Spec
open YuQ9.SpecSanity
open YuQ9.Bridge
open YuQ9.Reduction.Descartes

/-! ## Part 1: Endpoints and Sign-Reflection Symmetry for Even Potentials -/

/-- At `ρ = 0`, any balanced `f` satisfies `E[Ψ(T_0 f)] = Ψ(0)`. -/
theorem expect_noiseOp_zero_of_isBalanced {N : ℕ} (Ψ : ℝ → ℝ) {f : (Fin N → Bool) → ℝ}
    (hbal : IsBalanced f) :
    expect (fun x => Ψ (noiseOp 0 f x)) = Ψ 0 := by
  have hpt : ∀ x, Ψ (noiseOp 0 f x) = Ψ 0 := fun x => by
    rw [noiseOp_zero_of_isBalanced hbal x]
  simp_rw [hpt]
  exact expect_const (Ψ 0)

/-- At `|ρ| = 1`, `E[Ψ(T_ρ f)] = E[Ψ(f)]` for any `Ψ : ℝ → ℝ`. -/
theorem expect_noiseOp_abs_one {N : ℕ} (Ψ : ℝ → ℝ) {f : (Fin N → Bool) → ℝ} {ρ : ℝ}
    (hρ : |ρ| = 1) :
    expect (fun x => Ψ (noiseOp ρ f x)) = expect (fun x => Ψ (f x)) := by
  rw [expect_noiseOp_abs_rho Ψ ρ f, hρ]
  congr 1
  funext x
  rw [noiseOp_one]

/-- At `|ρ| = 1`, any Boolean `f` and even `Ψ` satisfy `E[Ψ(T_ρ f)] = Ψ(1)`. -/
theorem expect_noiseOp_abs_one_of_isBoolean {N : ℕ} {Ψ : ℝ → ℝ} (heven : ∀ t, Ψ (-t) = Ψ t)
    {f : (Fin N → Bool) → ℝ} (hB : IsBoolean f) {ρ : ℝ} (hρ : |ρ| = 1) :
    expect (fun x => Ψ (noiseOp ρ f x)) = Ψ 1 := by
  rw [expect_noiseOp_abs_one Ψ hρ]
  have hpt : ∀ x, Ψ (f x) = Ψ 1 := by
    intro x
    rcases hB x with h | h
    · rw [h]
    · rw [h, heven]
  simp_rw [hpt]
  exact expect_const (Ψ 1)

/-- Sign-reflection via `f̃(x) = f(-x)`: `(T_{-ρ} f)(x) = (T_ρ f̃)(x)` and `f̃` preserves
balancedness, Booleanness, boundedness, and dictatorship. -/
theorem noiseOp_neg_rho_eq_tilde {N : ℕ} (ρ : ℝ) (f : (Fin N → Bool) → ℝ) (x : Fin N → Bool) :
    noiseOp (-ρ) f x = noiseOp ρ (fun y => f (fun i => !y i)) x := by
  rw [noiseOp_neg_rho, noiseOp_eq_qstab, noiseOp_eq_qstab]
  have hmask : (fun y : Fin N → Bool => f (fun i => !y i)) =
      fun y => f (QStab.reflectMask (fun _ => true) y) := by
    funext y; congr 1; funext i; simp [QStab.reflectMask]
  rw [hmask, QStab.T_comp_reflectMask]
  congr 1
  funext i
  simp [QStab.reflectMask]

/-! ## Part 2: General Convex-Hull Bounded Lift (`ConcaveOn` and `ConvexOn`) -/

section GeneralHull

variable {N : ℕ}

private lemma E_psi_comb {Ψ : ℝ → ℝ} (hΨ : ConcaveOn ℝ (Set.Icc (-1) 1) Ψ)
    {ρ : ℝ} (hρ : |ρ| ≤ 1) {f₁ f₂ : (Fin N → Bool) → ℝ} (h₁ : QStab.IsBounded f₁)
    (h₂ : QStab.IsBounded f₂) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a * QStab.E (fun x => Ψ (QStab.T ρ f₁ x)) + b * QStab.E (fun x => Ψ (QStab.T ρ f₂ x)) ≤
      QStab.E (fun x => Ψ (QStab.T ρ (fun y => a * f₁ y + b * f₂ y) x)) := by
  rw [← QStab.E_smul, ← QStab.E_smul, ← QStab.E_add]
  apply QStab.E_mono
  intro x
  rw [QStab.Hull.T_comb]
  have hx1 : QStab.T ρ f₁ x ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp (QStab.abs_T_le_one hρ h₁ x)
  have hx2 : QStab.T ρ f₂ x ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp (QStab.abs_T_le_one hρ h₂ x)
  simpa only [smul_eq_mul] using hΨ.2 hx1 hx2 ha hb hab

private lemma E_psi_comb_strict {Ψ : ℝ → ℝ} (hΨ : StrictConcaveOn ℝ (Set.Icc (-1) 1) Ψ)
    {ρ : ℝ} (hρ : |ρ| ≤ 1) (hρ0 : ρ ≠ 0) {f₁ f₂ : (Fin N → Bool) → ℝ} (h₁ : QStab.IsBounded f₁)
    (h₂ : QStab.IsBounded f₂) (hne : f₁ ≠ f₂) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a + b = 1) :
    a * QStab.E (fun x => Ψ (QStab.T ρ f₁ x)) + b * QStab.E (fun x => Ψ (QStab.T ρ f₂ x)) <
      QStab.E (fun x => Ψ (QStab.T ρ (fun y => a * f₁ y + b * f₂ y) x)) := by
  obtain ⟨x₀, hx₀⟩ : ∃ x, QStab.T ρ f₁ x ≠ QStab.T ρ f₂ x := by
    by_contra h
    exact hne (QStab.T_injective hρ0 fun x => not_not.mp (not_exists.mp h x))
  have hI : ∀ g : (Fin N → Bool) → ℝ, QStab.IsBounded g → ∀ x, QStab.T ρ g x ∈ Set.Icc (-1 : ℝ) 1 :=
    fun g hg x => abs_le.mp (QStab.abs_T_le_one hρ hg x)
  rw [← QStab.E_smul, ← QStab.E_smul, ← QStab.E_add]
  refine QStab.E_lt_of_le_of_lt (fun x => ?_) x₀ ?_
  · rw [QStab.Hull.T_comb]
    simpa only [smul_eq_mul] using
      hΨ.concaveOn.2 (hI f₁ h₁ x) (hI f₂ h₂ x) ha.le hb.le hab
  · rw [QStab.Hull.T_comb]
    simpa only [smul_eq_mul] using hΨ.2 (hI f₁ h₁ x₀) (hI f₂ h₂ x₀) hx₀ ha hb hab

private lemma hull_concave_aux [Nonempty (Fin N)] {Ψ : ℝ → ℝ}
    (hΨ : ConcaveOn ℝ (Set.Icc (-1) 1) Ψ) {ρ B : ℝ} (hρ : |ρ| ≤ 1)
    (hBool : ∀ g : (Fin N → Bool) → ℝ, QStab.IsBoolean g → QStab.E g = 0 →
      B ≤ QStab.E (fun x => Ψ (QStab.T ρ g x))) :
    ∀ n : ℕ, ∀ f : (Fin N → Bool) → ℝ, QStab.IsBounded f → QStab.E f = 0 →
      (QStab.Hull.fracPts f).card ≤ n → B ≤ QStab.E (fun x => Ψ (QStab.T ρ f x)) := by
  intro n
  induction n with
  | zero =>
    intro f hf hbal hn
    exact hBool f (QStab.Hull.isBoolean_of_fracPts_eq_empty hf
      (Finset.card_eq_zero.mp (Nat.le_zero.mp hn))) hbal
  | succ n ih =>
    intro f hf hbal hn
    by_cases h1 : (QStab.Hull.fracPts f).card ≤ 1
    · have h0 : (QStab.Hull.fracPts f).card = 0 := by
        have := QStab.Hull.card_fracPts_ne_one hf hbal
        omega
      exact hBool f (QStab.Hull.isBoolean_of_fracPts_eq_empty hf (Finset.card_eq_zero.mp h0)) hbal
    · replace h1 : 1 < (QStab.Hull.fracPts f).card := not_le.mp h1
      obtain ⟨f₁, f₂, hf₁, hb₁, hs₁, hf₂, hb₂, hs₂, -, a, b, ha, hb, hab, hcomb⟩ :=
        QStab.Hull.exists_split hf hbal h1
      have e₁ := ih f₁ hf₁ hb₁ (by have := Finset.card_lt_card hs₁; omega)
      have e₂ := ih f₂ hf₂ hb₂ (by have := Finset.card_lt_card hs₂; omega)
      have hfeq : f = fun y => a * f₁ y + b * f₂ y := funext hcomb
      rw [hfeq]
      calc B = a * B + b * B := by rw [← add_mul, hab, one_mul]
        _ ≤ a * QStab.E (fun x => Ψ (QStab.T ρ f₁ x)) + b * QStab.E (fun x => Ψ (QStab.T ρ f₂ x)) :=
          add_le_add (mul_le_mul_of_nonneg_left e₁ ha.le) (mul_le_mul_of_nonneg_left e₂ hb.le)
        _ ≤ _ := E_psi_comb hΨ hρ hf₁ hf₂ ha.le hb.le hab

/-- **Concave convex-hull lift (inequality):** for `N > 0`, `|ρ| ≤ 1`, and concave `Ψ` on `[-1, 1]`,
a lower bound `B ≤ E[Ψ(T_ρ g)]` for all balanced Boolean `g` extends to all balanced bounded `f`. -/
theorem hull_concave_ineq (hN : 0 < N) {Ψ : ℝ → ℝ} (hΨ : ConcaveOn ℝ (Set.Icc (-1) 1) Ψ)
    {ρ B : ℝ} (hρ : |ρ| ≤ 1)
    (hBool : ∀ g : (Fin N → Bool) → ℝ, IsBalanced g → IsBoolean g →
      B ≤ expect (fun x => Ψ (noiseOp ρ g x)))
    {f : (Fin N → Bool) → ℝ} (hbal : IsBalanced f) (hbd : IsBounded f) :
    B ≤ expect (fun x => Ψ (noiseOp ρ f x)) := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  rw [expect_eq_qstab]
  refine hull_concave_aux hΨ hρ (fun g hgB hgE => ?_) _ f hbd
    ((isBalanced_iff_qstab f).mp hbal) le_rfl
  rw [← expect_eq_qstab]
  exact hBool g ((isBalanced_iff_qstab g).mpr hgE) hgB

/-- **Concave convex-hull lift (strictness):** for `N > 0`, `|ρ| ≤ 1`, `ρ ≠ 0`, and strictly concave
`Ψ` on `[-1, 1]`, any non-Boolean balanced bounded `f` strictly exceeds `B`. -/
theorem hull_concave_strict (hN : 0 < N) {Ψ : ℝ → ℝ} (hΨ : StrictConcaveOn ℝ (Set.Icc (-1) 1) Ψ)
    {ρ B : ℝ} (hρ : |ρ| ≤ 1) (hρ0 : ρ ≠ 0)
    (hBool : ∀ g : (Fin N → Bool) → ℝ, IsBalanced g → IsBoolean g →
      B ≤ expect (fun x => Ψ (noiseOp ρ g x)))
    {f : (Fin N → Bool) → ℝ} (hbal : IsBalanced f) (hbd : IsBounded f) (hnb : ¬ IsBoolean f) :
    B < expect (fun x => Ψ (noiseOp ρ f x)) := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have hbalE : QStab.E f = 0 := (isBalanced_iff_qstab f).mp hbal
  have h1 : 1 < (QStab.Hull.fracPts f).card := by
    have hne : (QStab.Hull.fracPts f).card ≠ 0 := fun h0 =>
      hnb (QStab.Hull.isBoolean_of_fracPts_eq_empty hbd (Finset.card_eq_zero.mp h0))
    have := QStab.Hull.card_fracPts_ne_one hbd hbalE
    omega
  obtain ⟨f₁, f₂, hf₁, hb₁, -, hf₂, hb₂, -, hne, a, b, ha, hb, hab, hcomb⟩ :=
    QStab.Hull.exists_split hbd hbalE h1
  have e₁ : B ≤ QStab.E (fun x => Ψ (QStab.T ρ f₁ x)) := by
    rw [← expect_eq_qstab]
    exact hull_concave_ineq hN hΨ.concaveOn hρ hBool ((isBalanced_iff_qstab f₁).mpr hb₁) hf₁
  have e₂ : B ≤ QStab.E (fun x => Ψ (QStab.T ρ f₂ x)) := by
    rw [← expect_eq_qstab]
    exact hull_concave_ineq hN hΨ.concaveOn hρ hBool ((isBalanced_iff_qstab f₂).mpr hb₂) hf₂
  have hfeq : f = fun y => a * f₁ y + b * f₂ y := funext hcomb
  rw [expect_eq_qstab, hfeq]
  calc B = a * B + b * B := by rw [← add_mul, hab, one_mul]
    _ ≤ a * QStab.E (fun x => Ψ (QStab.T ρ f₁ x)) + b * QStab.E (fun x => Ψ (QStab.T ρ f₂ x)) :=
      add_le_add (mul_le_mul_of_nonneg_left e₁ ha.le) (mul_le_mul_of_nonneg_left e₂ hb.le)
    _ < _ := E_psi_comb_strict hΨ hρ hρ0 hf₁ hf₂ hne ha hb hab

/-- **Convex convex-hull lift (inequality):** upper bound `E[Ψ(T_ρ g)] ≤ B` extends from balanced
Boolean to balanced bounded inputs when `Ψ` is convex on `[-1, 1]`. -/
theorem hull_convex_ineq (hN : 0 < N) {Ψ : ℝ → ℝ} (hΨ : ConvexOn ℝ (Set.Icc (-1) 1) Ψ)
    {ρ B : ℝ} (hρ : |ρ| ≤ 1)
    (hBool : ∀ g : (Fin N → Bool) → ℝ, IsBalanced g → IsBoolean g →
      expect (fun x => Ψ (noiseOp ρ g x)) ≤ B)
    {f : (Fin N → Bool) → ℝ} (hbal : IsBalanced f) (hbd : IsBounded f) :
    expect (fun x => Ψ (noiseOp ρ f x)) ≤ B := by
  have h := hull_concave_ineq hN (Ψ := fun t => -Ψ t) hΨ.neg hρ (B := -B) (fun g hgb hgB => by
    rw [expect_neg]; linarith [hBool g hgb hgB]) hbal hbd
  rw [expect_neg] at h
  linarith

/-- **Convex convex-hull lift (strictness):** for `ρ ≠ 0` and strictly convex `Ψ` on `[-1, 1]`,
any non-Boolean balanced bounded `f` is strictly below `B`. -/
theorem hull_convex_strict (hN : 0 < N) {Ψ : ℝ → ℝ} (hΨ : StrictConvexOn ℝ (Set.Icc (-1) 1) Ψ)
    {ρ B : ℝ} (hρ : |ρ| ≤ 1) (hρ0 : ρ ≠ 0)
    (hBool : ∀ g : (Fin N → Bool) → ℝ, IsBalanced g → IsBoolean g →
      expect (fun x => Ψ (noiseOp ρ g x)) ≤ B)
    {f : (Fin N → Bool) → ℝ} (hbal : IsBalanced f) (hbd : IsBounded f) (hnb : ¬ IsBoolean f) :
    expect (fun x => Ψ (noiseOp ρ f x)) < B := by
  have h := hull_concave_strict hN (Ψ := fun t => -Ψ t) hΨ.neg hρ hρ0 (B := -B) (fun g hgb hgB => by
    rw [expect_neg]; linarith [hBool g hgb hgB]) hbal hbd hnb
  rw [expect_neg] at h
  linarith

end GeneralHull

/-! ## Part 3: Master Even-Potential Bounded + Equality Combinators -/

/-- For any even strictly concave `Ψ` on `[-1, 1]`, strict inequality for balanced Boolean
non-dictators at `0 < ρ < 1` implies the full bounded inequality across `|ρ| ≤ 1` AND full
dictator-only equality characterization across `0 < |ρ| < 1`. -/
theorem even_strictConcave_bounded_and_eq {Ψ : ℝ → ℝ}
    (heven : ∀ t, Ψ (-t) = Ψ t) (hconc : StrictConcaveOn ℝ (Set.Icc (-1) 1) Ψ)
    (hpos : ∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ),
      IsBalanced f → IsBoolean f → ¬ IsDictator f → 0 < ρ → ρ < 1 →
        Ψ ρ < expect (fun x => Ψ (noiseOp ρ f x))) :
    (∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ),
      IsBalanced f → IsBounded f → |ρ| ≤ 1 →
        Ψ |ρ| ≤ expect (fun x => Ψ (noiseOp ρ f x))) ∧
    (∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ),
      IsBalanced f → IsBounded f → 0 < |ρ| → |ρ| < 1 →
        (expect (fun x => Ψ (noiseOp ρ f x)) = Ψ |ρ| ↔ IsDictator f)) := by
  have hanti := strictAntiOn_of_even_strictConcaveOn heven hconc
  -- First establish the Boolean inequality for all `|ρ| ≤ 1`.
  have hBoolAll : ∀ (N : ℕ) (g : (Fin N → Bool) → ℝ) (ρ : ℝ),
      IsBalanced g → IsBoolean g → |ρ| ≤ 1 →
        Ψ |ρ| ≤ expect (fun x => Ψ (noiseOp ρ g x)) := by
    intro N g ρ hbal hB hρ1
    rcases (abs_nonneg ρ).eq_or_lt with hρ0 | hρ0
    · have hzero : ρ = 0 := abs_eq_zero.mp hρ0.symm
      subst hzero
      rw [abs_zero, expect_noiseOp_zero_of_isBalanced Ψ hbal]
    · rcases hρ1.eq_or_lt with hρeq | hρlt
      · rw [expect_noiseOp_abs_one_of_isBoolean heven hB hρeq, hρeq]
      · rw [expect_noiseOp_abs_rho Ψ ρ g]
        by_cases hd : IsDictator g
        · rw [expect_noiseOp_dictator heven hd |ρ|, abs_abs]
        · exact (hpos N g |ρ| hbal hB hd hρ0 hρlt).le
  -- Lift to bounded functions across all `N` and `|ρ| ≤ 1`.
  have hBdd : ∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ),
      IsBalanced f → IsBounded f → |ρ| ≤ 1 →
        Ψ |ρ| ≤ expect (fun x => Ψ (noiseOp ρ f x)) := by
    intro N f ρ hbal hbd hρ1
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · have huniv : ∀ x : Fin 0 → Bool, (Finset.univ : Finset (Fin 0 → Bool)) = {x} := by
        intro x; ext y; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; funext i; exact i.elim0
      have h0 : ∀ x : Fin 0 → Bool, f x = 0 := by
        intro x; have h := hbal; rwa [IsBalanced, huniv x, Finset.sum_singleton] at h
      have hexp : expect (fun x => Ψ (noiseOp ρ f x)) = Ψ 0 := by
        rw [expect, huniv Fin.elim0, Finset.sum_singleton]; norm_num [noiseOp, h0]
      rw [hexp]
      exact hanti.antitoneOn ⟨le_rfl, zero_le_one⟩ ⟨abs_nonneg ρ, hρ1⟩ (abs_nonneg ρ)
    · exact hull_concave_ineq hN hconc.concaveOn hρ1
        (fun g hgb hgB => hBoolAll N g ρ hgb hgB hρ1) hbal hbd
  refine ⟨hBdd, ?_⟩
  intro N f ρ hbal hbd hρ0 hρ1
  refine ⟨fun heq => ?_, fun hd => expect_noiseOp_dictator heven hd ρ⟩
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have huniv : ∀ x : Fin 0 → Bool, (Finset.univ : Finset (Fin 0 → Bool)) = {x} := by
      intro x; ext y; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; funext i; exact i.elim0
    have h0 : ∀ x : Fin 0 → Bool, f x = 0 := by
      intro x; have h := hbal; rwa [IsBalanced, huniv x, Finset.sum_singleton] at h
    have hexp : expect (fun x => Ψ (noiseOp ρ f x)) = Ψ 0 := by
      rw [expect, huniv Fin.elim0, Finset.sum_singleton]; norm_num [noiseOp, h0]
    have hlt := hanti ⟨le_rfl, zero_le_one⟩ ⟨hρ0.le, hρ1.le⟩ hρ0
    linarith
  · by_cases hB : IsBoolean f
    · by_contra hnd
      rw [expect_noiseOp_abs_rho Ψ ρ f] at heq
      have hlt := hpos N f |ρ| hbal hB hnd hρ0 hρ1
      linarith
    · have hρne : ρ ≠ 0 := abs_pos.mp hρ0
      have hlt := hull_concave_strict hN hconc hρ1.le hρne
        (fun g hgb hgB => hBoolAll N g ρ hgb hgB hρ1.le) hbal hbd hB
      linarith

/-- Dual combinator for any even strictly convex `Ψ` on `[-1, 1]`. -/
theorem even_strictConvex_bounded_and_eq {Ψ : ℝ → ℝ}
    (heven : ∀ t, Ψ (-t) = Ψ t) (hconv : StrictConvexOn ℝ (Set.Icc (-1) 1) Ψ)
    (hneg : ∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ),
      IsBalanced f → IsBoolean f → ¬ IsDictator f → 0 < ρ → ρ < 1 →
        expect (fun x => Ψ (noiseOp ρ f x)) < Ψ ρ) :
    (∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ),
      IsBalanced f → IsBounded f → |ρ| ≤ 1 →
        expect (fun x => Ψ (noiseOp ρ f x)) ≤ Ψ |ρ|) ∧
    (∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ),
      IsBalanced f → IsBounded f → 0 < |ρ| → |ρ| < 1 →
        (expect (fun x => Ψ (noiseOp ρ f x)) = Ψ |ρ| ↔ IsDictator f)) := by
  have h := even_strictConcave_bounded_and_eq (Ψ := fun t => -Ψ t)
    (fun t => by rw [heven]) hconv.neg (fun N f ρ hbal hB hnd h0 h1 => by
      rw [expect_neg]; linarith [hneg N f ρ hbal hB hnd h0 h1])
  refine ⟨fun N f ρ hbal hbd hρ1 => ?_, fun N f ρ hbal hbd hρ0 hρ1 => ?_⟩
  · have h1 := h.1 N f ρ hbal hbd hρ1
    rw [expect_neg] at h1
    linarith
  · have h2 := h.2 N f ρ hbal hbd hρ0 hρ1
    rw [expect_neg, neg_inj] at h2
    exact h2

/-! ## Part 4: Coordinate Monotone Rearrangement for `F9` & Stage H1/H2 Master Reduction -/

/-- Dictatorship is preserved under coordinate reflections `reflectMask m`. -/
theorem isDictator_of_comp_reflectMask {N : ℕ} {f g : (Fin N → Bool) → ℝ} (m : Fin N → Bool)
    (hfg : ∀ x, g x = f (QStab.reflectMask m x)) (hg : IsDictator g) : IsDictator f := by
  obtain ⟨i, hi | hi⟩ := hg
  · refine ⟨i, ?_⟩
    cases hm : m i
    · left
      intro x
      have h1 := hfg (QStab.reflectMask m x)
      rw [QStab.reflectMask_reflectMask] at h1
      rw [← h1, hi (QStab.reflectMask m x)]
      simp [QStab.reflectMask, hm]
    · right
      intro x
      have h1 := hfg (QStab.reflectMask m x)
      rw [QStab.reflectMask_reflectMask] at h1
      rw [← h1, hi (QStab.reflectMask m x)]
      cases hx : x i <;> simp [QStab.reflectMask, hm, hx]
  · refine ⟨i, ?_⟩
    cases hm : m i
    · right
      intro x
      have h1 := hfg (QStab.reflectMask m x)
      rw [QStab.reflectMask_reflectMask] at h1
      rw [← h1, hi (QStab.reflectMask m x)]
      simp [QStab.reflectMask, hm]
    · left
      intro x
      have h1 := hfg (QStab.reflectMask m x)
      rw [QStab.reflectMask_reflectMask] at h1
      rw [← h1, hi (QStab.reflectMask m x)]
      cases hx : x i <;> simp [QStab.reflectMask, hm, hx]

/-- Coordinate monotone rearrangement for `F9` (with equality characterization via reflections). -/
theorem compression_F9 {N : ℕ} {f : (Fin N → Bool) → ℝ} (hbal : IsBalanced f) (hB : IsBoolean f)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    ∃ g : (Fin N → Bool) → ℝ,
      IsBalanced g ∧ IsBoolean g ∧ IsMonotone g ∧
      expect (fun x => F9 (noiseOp ρ f x)) ≤ expect (fun x => F9 (noiseOp ρ g x)) ∧
      (0 < ρ → ρ < 1 →
        expect (fun x => F9 (noiseOp ρ f x)) = expect (fun x => F9 (noiseOp ρ g x)) →
        ∃ m : Fin N → Bool, ∀ x, g x = f (QStab.reflectMask m x)) := by
  have hconc : StrictConcaveOn ℝ (Set.Icc (-1) 1) (fun t => -F9 t) := strictConvexOn_F9_Icc.neg
  obtain ⟨g, hgB, hgM, hgE, hgle, hgeq⟩ :=
    QStab.Compression.compression_general hconc.concaveOn hB hρ0 hρ1
  have hgbal : IsBalanced g := (isBalanced_iff_qstab g).mpr (hgE.trans ((isBalanced_iff_qstab f).mp hbal))
  have hle : expect (fun x => F9 (noiseOp ρ f x)) ≤ expect (fun x => F9 (noiseOp ρ g x)) := by
    simp_rw [← noiseOp_eq_qstab] at hgle
    rw [← expect_eq_qstab, ← expect_eq_qstab, expect_neg, expect_neg] at hgle
    linarith
  refine ⟨g, hgbal, hgB, hgM, hle, ?_⟩
  intro h0 h1 heq
  apply hgeq hconc h0 h1
  simp_rw [← noiseOp_eq_qstab]
  rw [← expect_eq_qstab, ← expect_eq_qstab, expect_neg, expect_neg, heq]

/-- **Single core monotone-Boolean `q = 9` proposition:**
every balanced monotone Boolean non-dictator `g` and `0 < ρ < 1` satisfy `E[F_9(T_ρ g)] < F_9(ρ)`. -/
def MonotoneQ9Strict : Prop :=
  ∀ (N : ℕ) (g : (Fin N → Bool) → ℝ) (ρ : ℝ),
    IsBalanced g → IsBoolean g → IsMonotone g → ¬ IsDictator g → 0 < ρ → ρ < 1 →
      expect (fun x => F9 (noiseOp ρ g x)) < F9 ρ

/-- Strict `q = 9` inequality for ALL balanced Boolean non-dictators from `MonotoneQ9Strict`. -/
theorem boolean_F9_strict_of_monotone (hM : MonotoneQ9Strict) :
    ∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ),
      IsBalanced f → IsBoolean f → ¬ IsDictator f → 0 < ρ → ρ < 1 →
        expect (fun x => F9 (noiseOp ρ f x)) < F9 ρ := by
  intro N f ρ hbal hB hnd hρ0 hρ1
  obtain ⟨g, hgbal, hgB, hgM, hle, hgeq⟩ := compression_F9 hbal hB hρ0.le hρ1.le
  by_cases hgd : IsDictator g
  · have hgval : expect (fun x => F9 (noiseOp ρ g x)) = F9 ρ := by
      rw [expect_noiseOp_dictator F9_neg hgd ρ, abs_of_pos hρ0]
    refine lt_of_le_of_ne (hle.trans_eq hgval) ?_
    intro heq
    obtain ⟨m, hm⟩ := hgeq hρ0 hρ1 (heq.trans hgval.symm)
    exact hnd (isDictator_of_comp_reflectMask m hm hgd)
  · exact lt_of_le_of_lt hle (hM N g ρ hgbal hgB hgM hgd hρ0 hρ1)

/-- Strict `S_9` inequality for all balanced Boolean non-dictators from `MonotoneQ9Strict`. -/
theorem boolean_Sq9_strict_of_monotone (hM : MonotoneQ9Strict) :
    ∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ),
      IsBalanced f → IsBoolean f → ¬ IsDictator f → 0 < ρ → ρ < 1 →
        expect (fun x => Sq 9 (noiseOp ρ f x)) < Sq 9 ρ := by
  intro N f ρ hbal hB hnd hρ0 hρ1
  have hF9 := boolean_F9_strict_of_monotone hM N f ρ hbal hB hnd hρ0 hρ1
  have hrew : expect (fun x => Sq 9 (noiseOp ρ f x)) =
      (expect (fun x => F9 (noiseOp ρ f x)) + 1) / 256 := by
    have hpt : (fun x => Sq 9 (noiseOp ρ f x)) =
        fun x => (1 / 256 : ℝ) * (F9 (noiseOp ρ f x) + 1) := by
      funext x; rw [Sq_nine_eq]; ring
    rw [hpt, expect_smul, expect_add, expect_const]
    ring
  rw [hrew, Sq_nine_eq]
  linarith

/-- Reduction to **H1b (`YuQ9AtNineBounded`)** and **H1c (`YuQ9AtNineBoundedEq`)**. -/
theorem yuQ9AtNine_of_monotone (hM : MonotoneQ9Strict) :
    YuQ9AtNineBoolean ∧ YuQ9AtNineBounded ∧ YuQ9AtNineBoundedEq := by
  have h := even_strictConvex_bounded_and_eq F9_neg strictConvexOn_F9_Icc
    (boolean_F9_strict_of_monotone hM)
  refine ⟨fun N f ρ hbal hB hρ => h.1 N f ρ hbal (isBounded_of_isBoolean hB) hρ, h.1, h.2⟩

/-- Reduction to **H2c (`YuQ9Interval19Bounded`)** and **H2d (`YuQ9Interval19BoundedEq`)**
(and hence **H2a** and **H2b**). -/
theorem yuQ9Interval19_of_monotone (hM : MonotoneQ9Strict) :
    YuQ9Interval29Boolean ∧ YuQ9Interval19Boolean ∧
    YuQ9Interval19Bounded ∧ YuQ9Interval19BoundedEq := by
  have hq_strict : ∀ q : ℝ, 1 < q → q ≤ 9 →
      (∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ),
        IsBalanced f → IsBounded f → |ρ| ≤ 1 →
          expect (fun x => Sq q (noiseOp ρ f x)) ≤ Sq q |ρ|) ∧
      (∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ),
        IsBalanced f → IsBounded f → 0 < |ρ| → |ρ| < 1 →
          (expect (fun x => Sq q (noiseOp ρ f x)) = Sq q |ρ| ↔ IsDictator f)) := by
    intro q hq1 hq9
    refine even_strictConvex_bounded_and_eq (Sq_neg q) (strictConvexOn_Sq hq1) ?_
    intro N f ρ hbal hB hnd hρ0 hρ1
    exact delta_neg_Ioc_one_nine_of_nine_neg hbal hB hnd hρ0 hρ1
      (boolean_Sq9_strict_of_monotone hM N f ρ hbal hB hnd hρ0 hρ1) q hq1 hq9
  have h19Bd : YuQ9Interval19Bounded := by
    intro N f ρ q hbal hbd hρ hq1 hq9
    rcases eq_or_lt_of_le hq1 with rfl | hq1gt
    · simp_rw [Sq_one_exp]
      rw [expect_const]
    · exact (hq_strict q hq1gt hq9).1 N f ρ hbal hbd hρ
  have h19Eq : YuQ9Interval19BoundedEq := by
    intro N f ρ q hbal hbd hρ0 hρ1 hq1 hq9
    exact (hq_strict q hq1 hq9).2 N f ρ hbal hbd hρ0 hρ1
  have h19Bool : YuQ9Interval19Boolean := fun N f ρ q hbal hB hρ hq1 hq9 =>
    h19Bd N f ρ q hbal (isBounded_of_isBoolean hB) hρ hq1 hq9
  have h29Bool : YuQ9Interval29Boolean := fun N f ρ q hbal hB hρ hq2 hq9 =>
    h19Bool N f ρ q hbal hB hρ (by linarith) hq9
  exact ⟨h29Bool, h19Bool, h19Bd, h19Eq⟩

/-- **Master Reduction Theorem (Stages H1 + H2):**
All 7 Stage H1 and Stage H2 headline statements of `YuQ9.Spec` follow unconditionally from
`MonotoneQ9Strict`. -/
theorem stageH1H2_of_monotoneQ9Strict (hM : MonotoneQ9Strict) :
    YuQ9AtNineBoolean ∧ YuQ9AtNineBounded ∧ YuQ9AtNineBoundedEq ∧
    YuQ9Interval29Boolean ∧ YuQ9Interval19Boolean ∧
    YuQ9Interval19Bounded ∧ YuQ9Interval19BoundedEq := by
  obtain ⟨h9Bool, h9Bd, h9Eq⟩ := yuQ9AtNine_of_monotone hM
  obtain ⟨h29Bool, h19Bool, h19Bd, h19Eq⟩ := yuQ9Interval19_of_monotone hM
  exact ⟨h9Bool, h9Bd, h9Eq, h29Bool, h19Bool, h19Bd, h19Eq⟩

end YuQ9.Reduction.SortHull
