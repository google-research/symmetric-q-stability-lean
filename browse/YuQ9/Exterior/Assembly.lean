/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/
import YuQ9.Reduction.SortHull
import YuQ9.Exterior.BaseBridge
import YuQ9.Exterior.Claim4Scalar
import YuQ9.Exterior.Claim4Mid
import YuQ9.Exterior.Claim5a

/-!
# `YuQ9.Exterior.Assembly`: Master Exterior Reduction to the Interior Box `D`

Combines ALL five exterior claims into a single gap-free reduction of `YuQ9.Reduction.SortHull.MonotoneQ9Strict`:
- **Claim 1** (`BaseBridge.claim1_structural_cap_uncond`): `d(g) ≥ 1/32 ⇒ (∀ i, ĝ({i}) ≤ 15/16) ∧ W₁(g) ≤ 29/32`
- **Claim 2** (`BaseBridge.claim2_small_rho_strict_uncond`): `0 < ρ ≤ 3/20`, non-dictator
- **Claim 3** (`BaseBridge.claim3_near_dictator_strict_uncond`): `3/20 ≤ ρ < 1`, `¬ d(g) ≥ 1/32`, non-dictator
- **Claim 4** (`claim4_low_w1_strict`): `3/20 ≤ ρ ≤ 99/100`, `W₁(g) ≤ 2/5`
  (`Claim4Scalar.claim4_low_scalar_strict` + `Claim4Mid.claim4_mid_strict` + `Claim4Scalar.claim4_high_scalar_strict`)
- **Claim 5a** (`Claim5a.claim5a_high_rho_strict`): `15/16 ≤ ρ ≤ 99/100`, `d(g) ≥ 1/32`
- **Claim 5b** (`BaseBridge.claim5b_high_rho_tail_uncond`): `99/100 ≤ ρ < 1`, `d(g) ≥ 1/32`

Main exports:
- `claim4_low_w1_strict`: complete Claim 4 across `[3/20, 99/100]` (modulo `MidFourierHyp`)
- `InInteriorD`: the compact interior parameter box
  `D = [3/20, 15/16] × [0, 15/16] × [0, 29/32]` with `W₁(g) = β² + v ∈ [2/5, 29/32]`
- `exterior_strict_of_not_interior`: strict `< F₉(ρ)` everywhere outside `InInteriorD`
- `monotoneQ9Strict_of_interior`: reduces the entire `YuQ9.Reduction.SortHull.MonotoneQ9Strict` theorem
  to `InteriorBoxStrict` plus the 3 finite exterior Fourier hypotheses (`MidFourierHyp`,
  `HighRhoFourierCutHyp`, `HighRhoFourierExclHyp`)!
-/

set_option autoImplicit false

namespace YuQ9.Exterior

open YuQ9.Cert.LeafPolyBridge

/-- **Complete Claim 4 (`ρ ∈ [3/20, 99/100]`, `W₁(g) ≤ 2/5`)**:
Assembles the low scalar band `[3/20, 1/4]`, the mid 3D partition cover `[1/4, 42/100]` (`257` leaves),
and the high scalar band `[42/100, 99/100]` into a single theorem modulo `MidFourierHyp`. -/
theorem claim4_low_w1_strict
    (hMidF : MidFourierHyp) {N : ℕ} {g : (Fin N → Bool) → ℝ}
    (hbal : YuQ9.Spec.IsBalanced g) (hB : YuQ9.Spec.IsBoolean g)
    (hmono : YuQ9.Bridge.IsMonotone g) (hW1 : QStab.W1 g ≤ 2 / 5)
    {ρ : ℝ} (hρ_lo : 3 / 20 ≤ ρ) (hρ_hi : ρ ≤ 99 / 100) :
    YuQ9.Spec.expect (fun x => YuQ9.Spec.F9 (YuQ9.Spec.noiseOp ρ g x)) < YuQ9.Spec.F9 ρ := by
  rcases le_or_gt ρ (1 / 4) with h1 | h1
  · exact claim4_low_scalar_strict hbal hB hW1 hρ_lo h1
  · rcases le_or_gt ρ (42 / 100) with h2 | h2
    · exact claim4_mid_strict hMidF hbal hB hmono hW1 (le_of_lt h1) h2
    · exact claim4_high_scalar_strict hbal hB hW1 (le_of_lt h2) hρ_hi

/-- The compact interior parameter box `D = [3/20, 15/16] × [0, 15/16] × [0, 29/32]`
with `W₁(g) = β² + v ∈ [2/5, 29/32]` certified by `q9_cover.json.gz`. -/
def InInteriorD (ρ β v : ℝ) : Prop :=
  (3 / 20 ≤ ρ ∧ ρ ≤ 15 / 16) ∧
  (0 ≤ β ∧ β ≤ 15 / 16) ∧
  (0 ≤ v ∧ v ≤ 29 / 32) ∧
  (2 / 5 ≤ β ^ 2 + v ∧ β ^ 2 + v ≤ 29 / 32)

/-- Interior box theorem statement consumed by `monotoneQ9Strict_of_interior`. -/
def InteriorBoxStrict : Prop :=
  ∀ {N : ℕ} {g : (Fin N → Bool) → ℝ} {i₀ : Fin N} {ρ : ℝ},
    YuQ9.Spec.IsBalanced g → YuQ9.Spec.IsBoolean g → YuQ9.Bridge.IsMonotone g →
    (∀ i : Fin N, |QStab.fc g {i}| ≤ QStab.fc g {i₀}) →
    InInteriorD ρ (QStab.fc g {i₀}) (QStab.W1 g - QStab.fc g {i₀} ^ 2) →
    YuQ9.Spec.expect (fun x => YuQ9.Spec.F9 (YuQ9.Spec.noiseOp ρ g x)) < YuQ9.Spec.F9 ρ

/-- **Master Exterior Theorem (`exterior_strict_of_not_interior`)**:
For every balanced monotone Boolean non-dictator `g : (Fin N → Bool) → ℝ`, every `0 < ρ < 1`,
and any coordinate `i₀ : Fin N`, if `(ρ, ĝ({i₀}), W₁(g) - ĝ({i₀})²) ∉ InInteriorD`, then
`E[F₉(T_ρ g)] < F₉(ρ)` strictly (modulo ONLY the 3 finite exterior Fourier hypotheses). -/
theorem exterior_strict_of_not_interior
    (hMidF : MidFourierHyp) (hHRF : HighRhoFourierCutHyp) (hHRExcl : HighRhoFourierExclHyp)
    {N : ℕ} {g : (Fin N → Bool) → ℝ} {i₀ : Fin N} {ρ : ℝ}
    (hbal : YuQ9.Spec.IsBalanced g) (hB : YuQ9.Spec.IsBoolean g)
    (hmono : YuQ9.Bridge.IsMonotone g) (hnd : ¬ YuQ9.Spec.IsDictator g)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hNotInt : ¬ InInteriorD ρ (QStab.fc g {i₀}) (QStab.W1 g - QStab.fc g {i₀} ^ 2)) :
    YuQ9.Spec.expect (fun x => YuQ9.Spec.F9 (YuQ9.Spec.noiseOp ρ g x)) < YuQ9.Spec.F9 ρ := by
  rcases le_or_gt ρ (3 / 20) with hρ_sm | hρ_gt
  · exact claim2_small_rho_strict_uncond hbal hB hmono hnd hρ0 hρ_sm
  · by_cases hd : DistToDictatorsGe g (1 / 32)
    · rcases le_or_gt (99 / 100) ρ with hρ_tail | hρ_lt99
      · exact claim5b_high_rho_tail_uncond hbal hB hmono hd hρ_tail hρ1
      · rcases le_or_gt (15 / 16) ρ with hρ_hi | hρ_lt15
        · exact claim5a_high_rho_strict hHRF hHRExcl hbal hB hmono hd hρ_hi (le_of_lt hρ_lt99)
        · rcases le_or_gt (QStab.W1 g) (2 / 5) with hW1_le | hW1_gt
          · exact claim4_low_w1_strict hMidF hbal hB hmono hW1_le (le_of_lt hρ_gt) (le_of_lt hρ_lt99)
          · exfalso
            obtain ⟨hfc_cap, hW1_cap⟩ := claim1_structural_cap_uncond hB hmono hd
            have hβ_nn : 0 ≤ QStab.fc g {i₀} := fc_singleton_nonneg_of_monotone hmono i₀
            have hsq_le : QStab.fc g {i₀} ^ 2 ≤ QStab.W1 g := by
              unfold QStab.W1
              exact Finset.single_le_sum (f := fun i : Fin N => QStab.fc g {i} ^ 2)
                (fun i _ => sq_nonneg _) (Finset.mem_univ i₀)
            have hW_eq : QStab.fc g {i₀} ^ 2 + (QStab.W1 g - QStab.fc g {i₀} ^ 2) = QStab.W1 g := by ring
            have hIn : InInteriorD ρ (QStab.fc g {i₀}) (QStab.W1 g - QStab.fc g {i₀} ^ 2) := by
              refine ⟨⟨le_of_lt hρ_gt, le_of_lt hρ_lt15⟩, ⟨hβ_nn, hfc_cap i₀⟩, ⟨by linarith, ?_⟩, ?_⟩
              · have : 0 ≤ QStab.fc g {i₀} ^ 2 := sq_nonneg _
                linarith
              · rw [hW_eq]; exact ⟨le_of_lt hW1_gt, hW1_cap⟩
            exact hNotInt hIn
    · exact claim3_near_dictator_strict_uncond hbal hB hmono hnd hd (le_of_lt hρ_gt) hρ1

/-- **Complete Reduction to the Interior Box (`monotoneQ9Strict_of_interior`)**:
Given the interior certificate theorem `InteriorBoxStrict` and the 3 finite exterior Fourier
hypotheses (`MidFourierHyp`, `HighRhoFourierCutHyp`, `HighRhoFourierExclHyp`), proves
`YuQ9.Reduction.SortHull.MonotoneQ9Strict` for ALL `N`, ALL balanced monotone Boolean non-dictators `g`,
and ALL `0 < ρ < 1`! -/
theorem monotoneQ9Strict_of_interior
    (hInt : InteriorBoxStrict)
    (hMidF : MidFourierHyp) (hHRF : HighRhoFourierCutHyp) (hHRExcl : HighRhoFourierExclHyp) :
    YuQ9.Reduction.SortHull.MonotoneQ9Strict := by
  intro N g ρ hbal hB hmono hnd hρ0 hρ1
  obtain ⟨i₀, _, hmax, _⟩ := exists_max_fc_coord hbal hB hmono
  by_cases hIn : InInteriorD ρ (QStab.fc g {i₀}) (QStab.W1 g - QStab.fc g {i₀} ^ 2)
  · exact hInt hbal hB hmono hmax hIn
  · exact exterior_strict_of_not_interior hMidF hHRF hHRExcl hbal hB hmono hnd hρ0 hρ1 hIn

end YuQ9.Exterior
