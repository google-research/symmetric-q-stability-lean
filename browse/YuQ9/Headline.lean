/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/
import YuQ9.Interior.AssemblyUncond
import YuQ9.Spec
import YuQ9.HeadlineH0
import YuQ9.Reduction.SortHull

/-!
# `YuQ9.Headline`: Complete Unconditional Proofs of All 13 Headline Theorems (`q ∈ [1/2, 9]`)

Exports complete, unconditional, `sorry`-free proofs of EVERY headline `Prop` statement in
`YuQ9/Spec.lean` across all finite dimensions `N ≥ 0`, all balanced Boolean and bounded functions
`f : {-1, 1}^N → [-1, 1]`, and all correlations `ρ ∈ [-1, 1]`:

* **Stage H0 (`YuQ9.HeadlineH0`, re-exported via import):**
  - `YuQ9.yuBalancedCKBounded : YuBalancedCKBounded`
  - `YuQ9.yuBalancedCKBoundedEq : YuBalancedCKBoundedEq`
  - `YuQ9.yuQHalfToOneBounded : YuQHalfToOneBounded`
  - `YuQ9.yuQHalfToOneBoundedEq : YuQHalfToOneBoundedEq`
  - `YuQ9.yuQOneToTwoBounded : YuQOneToTwoBounded`
  - `YuQ9.yuQOneToTwoBoundedEq : YuQOneToTwoBoundedEq`
* **Stage H1 (Endpoint `q = 9`):**
  - `YuQ9.yuQ9AtNineBoolean : YuQ9AtNineBoolean`
  - `YuQ9.yuQ9AtNineBounded : YuQ9AtNineBounded`
  - `YuQ9.yuQ9AtNineBoundedEq : YuQ9AtNineBoundedEq`
* **Stage H2 (Full Lei Yu Conjecture 1.4, `q ∈ [2, 9]` and `q ∈ [1, 9]`):**
  - `YuQ9.yuQ9Interval29Boolean : YuQ9Interval29Boolean`
  - `YuQ9.yuQ9Interval19Boolean : YuQ9Interval19Boolean`
  - `YuQ9.yuQ9Interval19Bounded : YuQ9Interval19Bounded`
  - `YuQ9.yuQ9Interval19BoundedEq : YuQ9Interval19BoundedEq`

ZERO `sorry`, ZERO `native_decide`, strictly `{propext, Classical.choice, Quot.sound}`.
-/

set_option autoImplicit false

namespace YuQ9

open YuQ9.Spec

private theorem stageH1H2_uncond :
    YuQ9AtNineBoolean ∧ YuQ9AtNineBounded ∧ YuQ9AtNineBoundedEq ∧
    YuQ9Interval29Boolean ∧ YuQ9Interval19Boolean ∧
    YuQ9Interval19Bounded ∧ YuQ9Interval19BoundedEq :=
  YuQ9.Reduction.SortHull.stageH1H2_of_monotoneQ9Strict YuQ9.Interior.monotoneQ9Strict_uncond

/-- **H1a (`q = 9` Boolean inequality):** For all `N ≥ 0`, balanced Boolean `f`, and `|ρ| ≤ 1`,
`E[F_9(T_ρ f)] ≤ F_9(|ρ|)`. -/
theorem yuQ9AtNineBoolean : YuQ9AtNineBoolean :=
  stageH1H2_uncond.1

/-- **H1b (`q = 9` bounded inequality):** For all `N ≥ 0`, balanced bounded `f`, and `|ρ| ≤ 1`,
`E[F_9(T_ρ f)] ≤ F_9(|ρ|)`. -/
theorem yuQ9AtNineBounded : YuQ9AtNineBounded :=
  stageH1H2_uncond.2.1

/-- **H1c (`q = 9` bounded equality cases):** For `0 < |ρ| < 1`, equality holds iff `f` is a
signed dictator. -/
theorem yuQ9AtNineBoundedEq : YuQ9AtNineBoundedEq :=
  stageH1H2_uncond.2.2.1

/-- **H2a (Theorem 1.1: `q ∈ [2, 9]`, Boolean):** `E[S_q(T_ρ f)] ≤ S_q(|ρ|)`. -/
theorem yuQ9Interval29Boolean : YuQ9Interval29Boolean :=
  stageH1H2_uncond.2.2.2.1

/-- **H2b (Corollary 1.2: `q ∈ [1, 9]`, Boolean):** `E[S_q(T_ρ f)] ≤ S_q(|ρ|)`. -/
theorem yuQ9Interval19Boolean : YuQ9Interval19Boolean :=
  stageH1H2_uncond.2.2.2.2.1

/-- **H2c (`q ∈ [1, 9]`, bounded lift):** `E[S_q(T_ρ f)] ≤ S_q(|ρ|)` for all balanced
`[-1, 1]`-valued `f`. -/
theorem yuQ9Interval19Bounded : YuQ9Interval19Bounded :=
  stageH1H2_uncond.2.2.2.2.2.1

/-- **H2d (`q ∈ (1, 9]` bounded equality cases):** For `1 < q ≤ 9` and `0 < |ρ| < 1`,
`E[S_q(T_ρ f)] = S_q(|ρ|) ↔ IsDictator f`. -/
theorem yuQ9Interval19BoundedEq : YuQ9Interval19BoundedEq :=
  stageH1H2_uncond.2.2.2.2.2.2

end YuQ9
