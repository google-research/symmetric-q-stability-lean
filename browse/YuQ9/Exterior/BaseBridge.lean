/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/
import YuQ9.Bridge.Defs
import YuQ9.Base97.Stein
import YuQ9.Exterior.Claim1
import YuQ9.Exterior.Claim2
import YuQ9.Exterior.Claim3
import YuQ9.Exterior.Claim5b

/-!
# `YuQ9.Exterior.BaseBridge`: Unconditional Exterior Claims 1, 2, 3, and 5b

Closes the `PeanoSteinKhintchine` interface of `YuQ9.Exterior.Claim1` directly from
`YuQ9.Base97.Stein.khintchine_stein_part2` (Lemma 3.2(2)) and exports 100% unconditional
exterior stability theorems with zero extra hypotheses:

- `peanoSteinKhintchine_proved` : `YuQ9.Exterior.PeanoSteinKhintchine`
- `claim1_structural_cap_uncond` : `d(g) ≥ 1/32 ⇒ (∀ i, ĝ({i}) ≤ 15/16) ∧ W_1(g) ≤ 29/32`
- `claim1_table2_envelope_uncond` : all 10 Table-2 low-`β` caps on `[k/20, (k+1)/20]`
- `claim2_small_rho_strict_uncond` : strict `< F_9(ρ)` on `0 < ρ ≤ 3/20` for non-dictators
- `claim3_near_dictator_strict_uncond` : strict `< F_9(ρ)` on `3/20 ≤ ρ < 1` when `¬ d(g) ≥ 1/32`
- `claim5b_high_rho_tail_uncond` : strict `< F_9(ρ)` on `99/100 ≤ ρ < 1` when `d(g) ≥ 1/32`
-/

namespace YuQ9.Exterior

open YuQ9.Exterior.Claim1Eval

/-- Equivalence between `YuQ9.Exterior.IsMonotone` and `YuQ9.Bridge.IsMonotone`. -/
theorem isMonotone_iff_bridge {N : ℕ} (g : (Fin N → Bool) → ℝ) :
    IsMonotone g ↔ YuQ9.Bridge.IsMonotone g :=
  Iff.rfl

/-- Unconditional proof of `YuQ9.Exterior.PeanoSteinKhintchine` directly from
`YuQ9.Base97.Stein.khintchine_stein_part2`. -/
theorem peanoSteinKhintchine_proved : PeanoSteinKhintchine := by
  intro N u δ hnorm hu hδ1
  have hδ0 : 0 < δ := by
    by_contra hle
    push Not at hle
    have hu0 : ∀ i : Fin N, u i = 0 := fun i => abs_nonpos_iff.mp (le_trans (hu i) hle)
    have hsum0 : (∑ i : Fin N, u i ^ 2) = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [hu0 i]; ring
    linarith
  simpa [YuQ9.Base97.Stein.a0] using
    YuQ9.Base97.Stein.khintchine_stein_part2 (u := u) (δ := δ) hnorm hδ0 hδ1 hu

/-- **Claim 1(1) (Unconditional Structural Cap)**:
For every monotone Boolean `g : (Fin N → Bool) → ℝ` with `d(g) ≥ 1/32`,
`(∀ i, ĝ({i}) ≤ 15/16) ∧ W_1(g) ≤ 29/32`. -/
theorem claim1_structural_cap_uncond {N : ℕ} {g : (Fin N → Bool) → ℝ}
    (hB : YuQ9.Spec.IsBoolean g) (hmono : IsMonotone g)
    (hd : DistToDictatorsGe g (1 / 32)) :
    (∀ i : Fin N, QStab.fc g {i} ≤ 15 / 16) ∧ QStab.W1 g ≤ 29 / 32 :=
  claim1_structural_cap peanoSteinKhintchine_proved hB hmono hd

/-- **Claim 1 (Unconditional Low-`β` Cap)**:
If `∀ i, |ĝ({i})| ≤ 1/2`, then `W_1(g) < 29/32`. -/
theorem claim1_low_beta_uncond {N : ℕ} {g : (Fin N → Bool) → ℝ}
    (hB : YuQ9.Spec.IsBoolean g)
    (hfc : ∀ i : Fin N, |QStab.fc g {i}| ≤ 1 / 2) :
    QStab.W1 g < 29 / 32 :=
  claim1_low_beta peanoSteinKhintchine_proved hB hfc

/-- **Claim 1(2) (Unconditional Table-2 Envelope)**:
For every `k : Fin 10`, if `∀ i, |ĝ({i})| ≤ (k + 1) / 20`, then
`W_1(g) < table2CapNum k / 200`. -/
theorem claim1_table2_envelope_uncond {N : ℕ} {g : (Fin N → Bool) → ℝ}
    (hB : YuQ9.Spec.IsBoolean g)
    (k : Fin 10) (hfc : ∀ i : Fin N, |QStab.fc g {i}| ≤ ((k.val + 1 : ℕ) : ℝ) / 20) :
    QStab.W1 g < (table2CapNum k : ℝ) / 200 :=
  claim1_table2_envelope peanoSteinKhintchine_proved hB k hfc

/-- **Claim 2 (Unconditional Strict Small-`ρ` Stability)**:
For every balanced monotone Boolean non-dictator `g` and `0 < ρ ≤ 3/20`,
`E[F_9(T_ρ g)] < F_9(ρ)` strictly. -/
theorem claim2_small_rho_strict_uncond {N : ℕ} {g : (Fin N → Bool) → ℝ}
    (hbal : YuQ9.Spec.IsBalanced g) (hB : YuQ9.Spec.IsBoolean g) (hmono : IsMonotone g)
    (hnd : ¬ YuQ9.Spec.IsDictator g)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ ≤ 3 / 20) :
    YuQ9.Spec.expect (fun x => YuQ9.Spec.F9 (YuQ9.Spec.noiseOp ρ g x)) < YuQ9.Spec.F9 ρ :=
  claim2_small_rho_strict peanoSteinKhintchine_proved hbal hB hmono hnd hρ0 hρ

/-- **Claim 2 (Unconditional Non-Strict Small-`ρ` Stability on `[0, 3/20]`)**. -/
theorem claim2_small_rho_uncond {N : ℕ} {g : (Fin N → Bool) → ℝ}
    (hbal : YuQ9.Spec.IsBalanced g) (hB : YuQ9.Spec.IsBoolean g) (hmono : IsMonotone g)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 3 / 20) :
    YuQ9.Spec.expect (fun x => YuQ9.Spec.F9 (YuQ9.Spec.noiseOp ρ g x)) ≤ YuQ9.Spec.F9 ρ :=
  claim2_small_rho peanoSteinKhintchine_proved hbal hB hmono hρ0 hρ

/-- **Claim 3 (Unconditional Strict Near-Dictator Stability)**:
For every balanced monotone Boolean non-dictator `g` with `¬ DistToDictatorsGe g (1/32)`
and every `3/20 ≤ ρ < 1`, `E[F_9(T_ρ g)] < F_9(ρ)` strictly. -/
theorem claim3_near_dictator_strict_uncond {N : ℕ} {g : (Fin N → Bool) → ℝ}
    (hbal : YuQ9.Spec.IsBalanced g) (hB : YuQ9.Spec.IsBoolean g) (hmono : IsMonotone g)
    (hnotdict : ¬ YuQ9.Spec.IsDictator g)
    (hnear : ¬ DistToDictatorsGe g (1 / 32))
    {ρ : ℝ} (hρ_lo : 3 / 20 ≤ ρ) (hρ_hi : ρ < 1) :
    YuQ9.Spec.expect (fun x => YuQ9.Spec.F9 (YuQ9.Spec.noiseOp ρ g x)) < YuQ9.Spec.F9 ρ :=
  claim3_near_dictator_of_not_distGe hbal hB hmono hnotdict hnear hρ_lo hρ_hi

/-- **Claim 3 (Unconditional Non-Strict Near-Dictator Stability on `[3/20, 1]`)**. -/
theorem claim3_near_dictator_uncond {N : ℕ} {g : (Fin N → Bool) → ℝ}
    (hbal : YuQ9.Spec.IsBalanced g) (hB : YuQ9.Spec.IsBoolean g) (hmono : IsMonotone g)
    (hnear : ¬ DistToDictatorsGe g (1 / 32))
    {ρ : ℝ} (hρ_lo : 3 / 20 ≤ ρ) (hρ_hi : ρ ≤ 1) :
    YuQ9.Spec.expect (fun x => YuQ9.Spec.F9 (YuQ9.Spec.noiseOp ρ g x)) ≤ YuQ9.Spec.F9 ρ :=
  claim3_near_dictator_of_not_distGe_Icc hbal hB hmono hnear hρ_lo hρ_hi

/-- **Claim 5b (Unconditional Strict High-`ρ` Tail Stability)**:
For every balanced monotone Boolean `g` with `DistToDictatorsGe g (1/32)`
and every `99/100 ≤ ρ < 1`, `E[F_9(T_ρ g)] < F_9(ρ)` strictly. -/
theorem claim5b_high_rho_tail_uncond {N : ℕ} {g : (Fin N → Bool) → ℝ}
    (hbal : YuQ9.Spec.IsBalanced g) (hB : YuQ9.Spec.IsBoolean g) (hmono : IsMonotone g)
    (hd : DistToDictatorsGe g (1 / 32))
    {ρ : ℝ} (hρ_lo : 99 / 100 ≤ ρ) (hρ_hi : ρ < 1) :
    YuQ9.Spec.expect (fun x => YuQ9.Spec.F9 (YuQ9.Spec.noiseOp ρ g x)) < YuQ9.Spec.F9 ρ :=
  claim5b_high_rho_tail peanoSteinKhintchine_proved hbal hB hmono hd hρ_lo hρ_hi

/-- **Claim 5b (Unconditional Closed High-`ρ` Tail Stability on `[99/100, 1]`)**. -/
theorem claim5b_high_rho_tail_Icc_uncond {N : ℕ} {g : (Fin N → Bool) → ℝ}
    (hbal : YuQ9.Spec.IsBalanced g) (hB : YuQ9.Spec.IsBoolean g) (hmono : IsMonotone g)
    (hd : DistToDictatorsGe g (1 / 32))
    {ρ : ℝ} (hρ_lo : 99 / 100 ≤ ρ) (hρ_hi : ρ ≤ 1) :
    YuQ9.Spec.expect (fun x => YuQ9.Spec.F9 (YuQ9.Spec.noiseOp ρ g x)) ≤ YuQ9.Spec.F9 ρ :=
  claim5b_high_rho_tail_Icc peanoSteinKhintchine_proved hbal hB hmono hd hρ_lo hρ_hi

end YuQ9.Exterior
