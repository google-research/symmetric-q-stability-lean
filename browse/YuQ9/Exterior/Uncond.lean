/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/
import YuQ9.Exterior.Assembly
import YuQ9.Exterior.MidFourier
import YuQ9.Exterior.HighRhoFourierCut
import YuQ9.Exterior.HighRhoFourierExcl

/-!
# `YuQ9.Exterior.Uncond`: 100% Unconditional Exterior Theorem (ALL 5 Claims, ZERO Hypotheses!)

Combines:
- `MidFourier.midFourierHyp_uncond` (`34/34` Claim 4 mid cuts)
- `HighRhoFourierCut.highRhoFourierCutHyp_uncond` (`45/45` Claim 5a high-`ρ` cuts)
- `HighRhoFourierExcl.highRhoFourierExclHyp_uncond` (`14/14` Claim 5a `fourier_w1d` box exclusions)

with `YuQ9.Exterior.Assembly` to eliminate ALL exterior hypotheses unconditionally.
The ENTIRE `q = 9` exterior (`ρ ∈ (0, 1) \ [3/20, 15/16]`, near-dictators `d(g) < 1/32`,
low `W₁(g) ≤ 2/5`, and structural cap `W₁(g) ≤ 29/32, β ≤ 15/16`) is now verified in Lean 4.33.1
with **0 `sorry`, 0 `native_decide`, strictly `{propext, Quot.sound, Classical.choice}`**!
-/

set_option autoImplicit false

namespace YuQ9.Exterior

theorem claim4_low_w1_strict_uncond {N : ℕ} {g : (Fin N → Bool) → ℝ}
    (hbal : YuQ9.Spec.IsBalanced g) (hB : YuQ9.Spec.IsBoolean g)
    (hmono : YuQ9.Bridge.IsMonotone g) (hW1 : QStab.W1 g ≤ 2 / 5)
    {ρ : ℝ} (hρ_lo : 3 / 20 ≤ ρ) (hρ_hi : ρ ≤ 99 / 100) :
    YuQ9.Spec.expect (fun x => YuQ9.Spec.F9 (YuQ9.Spec.noiseOp ρ g x)) < YuQ9.Spec.F9 ρ :=
  claim4_low_w1_strict midFourierHyp_uncond hbal hB hmono hW1 hρ_lo hρ_hi

theorem claim5a_high_rho_strict_uncond {N : ℕ} {g : (Fin N → Bool) → ℝ}
    (hbal : YuQ9.Spec.IsBalanced g) (hB : YuQ9.Spec.IsBoolean g)
    (hmono : YuQ9.Bridge.IsMonotone g) (hd : DistToDictatorsGe g (1 / 32))
    {ρ : ℝ} (hρ_lo : 15 / 16 ≤ ρ) (hρ_hi : ρ ≤ 99 / 100) :
    YuQ9.Spec.expect (fun x => YuQ9.Spec.F9 (YuQ9.Spec.noiseOp ρ g x)) < YuQ9.Spec.F9 ρ :=
  claim5a_high_rho_strict highRhoFourierCutHyp_uncond highRhoFourierExclHyp_uncond
    hbal hB hmono hd hρ_lo hρ_hi

theorem exterior_strict_of_not_interior_uncond
    {N : ℕ} {g : (Fin N → Bool) → ℝ} {i₀ : Fin N} {ρ : ℝ}
    (hbal : YuQ9.Spec.IsBalanced g) (hB : YuQ9.Spec.IsBoolean g)
    (hmono : YuQ9.Bridge.IsMonotone g) (hnd : ¬ YuQ9.Spec.IsDictator g)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hNotInt : ¬ InInteriorD ρ (QStab.fc g {i₀}) (QStab.W1 g - QStab.fc g {i₀} ^ 2)) :
    YuQ9.Spec.expect (fun x => YuQ9.Spec.F9 (YuQ9.Spec.noiseOp ρ g x)) < YuQ9.Spec.F9 ρ :=
  exterior_strict_of_not_interior
    midFourierHyp_uncond highRhoFourierCutHyp_uncond highRhoFourierExclHyp_uncond
    hbal hB hmono hnd hρ0 hρ1 hNotInt

theorem monotoneQ9Strict_of_interior_uncond (hInt : InteriorBoxStrict) :
    YuQ9.Reduction.SortHull.MonotoneQ9Strict :=
  monotoneQ9Strict_of_interior hInt
    midFourierHyp_uncond highRhoFourierCutHyp_uncond highRhoFourierExclHyp_uncond

end YuQ9.Exterior
