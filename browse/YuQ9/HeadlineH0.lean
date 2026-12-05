/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/
import YuQ9.Spec
import YuQ9.SpecSanity
import YuQ9.Bridge.Defs
import YuQ9.Reduction.Descartes
import YuQ9.Reduction.SortHull

/-!
# `YuQ9.HeadlineH0`: All Six Stage H0 Headline Theorems (Complete, Zero `sorry`)

Exports complete, unconditional, `sorry`-free proofs of all six Stage H0 headline `Prop` statements
in `YuQ9/Spec.lean`, across all dimensions `N ≥ 0`, all balanced bounded `f : {-1, 1}^N → [-1, 1]`,
and all correlations `ρ ∈ [-1, 1]`:

* **H0a (`yuBalancedCKBounded : YuBalancedCKBounded`):**
  Balanced Courtade–Kumar (`q = 1`): `h_2((1 + |ρ|)/2) ≤ E[h_2((1 + T_ρ f)/2)]`.
* **H0b (`yuBalancedCKBoundedEq : YuBalancedCKBoundedEq`):**
  For `0 < |ρ| < 1`, equality holds iff `f` is a signed dictator.
* **H0c (`yuQHalfToOneBounded : YuQHalfToOneBounded`):**
  For `1/2 ≤ q ≤ 1`, `S_q(|ρ|) ≤ E[S_q(T_ρ f)]`.
* **H0d (`yuQHalfToOneBoundedEq : YuQHalfToOneBoundedEq`):**
  For `1/2 ≤ q < 1` and `0 < |ρ| < 1`, equality holds iff `f` is a signed dictator.
* **H0e (`yuQOneToTwoBounded : YuQOneToTwoBounded`):**
  For `1 ≤ q ≤ 2`, `E[S_q(T_ρ f)] ≤ S_q(|ρ|)`.
* **H0f (`yuQOneToTwoBoundedEq : YuQOneToTwoBoundedEq`):**
  For `1 < q ≤ 2` and `0 < |ρ| < 1`, equality holds iff `f` is a signed dictator.

All six follow directly from the already-verified `q = 1/2` theorem (`YuHalf.Headline`), the
exponential Descartes rule of signs with multiplicities (`YuQ9.Reduction.Descartes`), and
convex-hull extremality (`YuQ9.Reduction.SortHull`).
-/

namespace YuQ9

open YuQ9.Spec
open YuQ9.SpecSanity
open YuQ9.Bridge
open YuQ9.Reduction.Descartes
open YuQ9.Reduction.SortHull

private theorem ck_both : YuBalancedCKBounded ∧ YuBalancedCKBoundedEq :=
  even_strictConcave_bounded_and_eq h2_half_neg strictConcaveOn_h2_half
    (fun _ _ _ hbal hB hnd hρ0 hρ1 => ck_strict_boolean hbal hB hnd hρ0 hρ1)

/-- **H0a (Balanced Courtade–Kumar, bounded):**
For every `N ≥ 0`, balanced bounded `f : {-1, 1}^N → [-1, 1]`, and `|ρ| ≤ 1`,
`h_2((1 + |ρ|)/2) ≤ E[h_2((1 + T_ρ f)/2)]`. -/
theorem yuBalancedCKBounded : YuBalancedCKBounded :=
  ck_both.1

/-- **H0b (Balanced Courtade–Kumar equality cases):**
For `0 < |ρ| < 1`, equality holds iff `f` is a signed dictator. -/
theorem yuBalancedCKBoundedEq : YuBalancedCKBoundedEq :=
  ck_both.2

/-- **H0c (`q ∈ [1/2, 1]` bounded inequality):**
For every `N ≥ 0`, balanced bounded `f`, `|ρ| ≤ 1`, and `1/2 ≤ q ≤ 1`,
`S_q(|ρ|) ≤ E[S_q(T_ρ f)]`. -/
theorem yuQHalfToOneBounded : YuQHalfToOneBounded := by
  intro N f ρ q hbal hbd hρ hqhalf hq1
  rcases eq_or_lt_of_le hq1 with rfl | hqlt
  · simp_rw [Sq_one_exp]
    rw [expect_const]
  · have h := even_strictConcave_bounded_and_eq (Sq_neg q) (strictConcaveOn_Sq (by linarith) hqlt)
      (fun _ _ _ hgb hgB hnd h0 h1 => delta_pos_Ico_half_one hgb hgB hnd h0 h1 hqhalf hqlt)
    exact h.1 N f ρ hbal hbd hρ

/-- **H0d (`q ∈ [1/2, 1)` bounded equality cases):**
For `1/2 ≤ q < 1` and `0 < |ρ| < 1`, equality holds iff `f` is a signed dictator. -/
theorem yuQHalfToOneBoundedEq : YuQHalfToOneBoundedEq := by
  intro N f ρ q hbal hbd hρ0 hρ1 hqhalf hqlt
  have h := even_strictConcave_bounded_and_eq (Sq_neg q) (strictConcaveOn_Sq (by linarith) hqlt)
    (fun _ _ _ hgb hgB hnd h0 h1 => delta_pos_Ico_half_one hgb hgB hnd h0 h1 hqhalf hqlt)
  exact h.2 N f ρ hbal hbd hρ0 hρ1

/-- **H0e (`q ∈ [1, 2]` bounded inequality):**
For every `N ≥ 0`, balanced bounded `f`, `|ρ| ≤ 1`, and `1 ≤ q ≤ 2`,
`E[S_q(T_ρ f)] ≤ S_q(|ρ|)`. -/
theorem yuQOneToTwoBounded : YuQOneToTwoBounded := by
  intro N f ρ q hbal hbd hρ hq1 hq2
  rcases eq_or_lt_of_le hq1 with rfl | hqgt
  · simp_rw [Sq_one_exp]
    rw [expect_const]
  · have h := even_strictConvex_bounded_and_eq (Sq_neg q) (strictConvexOn_Sq hqgt)
      (fun _ _ _ hgb hgB hnd h0 h1 => delta_neg_Ioc_one_two hgb hgB hnd h0 h1 hqgt hq2)
    exact h.1 N f ρ hbal hbd hρ

/-- **H0f (`q ∈ (1, 2]` bounded equality cases):**
For `1 < q ≤ 2` and `0 < |ρ| < 1`, equality holds iff `f` is a signed dictator. -/
theorem yuQOneToTwoBoundedEq : YuQOneToTwoBoundedEq := by
  intro N f ρ q hbal hbd hρ0 hρ1 hqgt hq2
  have h := even_strictConvex_bounded_and_eq (Sq_neg q) (strictConvexOn_Sq hqgt)
    (fun _ _ _ hgb hgB hnd h0 h1 => delta_neg_Ioc_one_two hgb hgB hnd h0 h1 hqgt hq2)
  exact h.2 N f ρ hbal hbd hρ0 hρ1

end YuQ9
