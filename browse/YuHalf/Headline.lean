/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/
import YuHalf.Spec
import YuHalf.Bridge.Endpoint
import YuHalf.Induction.Main

/-!
# `YuHalf.Headline`: All Nine Headline Theorems of `YuHalf.Spec`

Exports complete proofs (zero `sorry` in this file) of all nine headline `Prop` statements in
the frozen standalone specification `YuHalf/Spec.lean`:

* **Stage H0 (`|ρ| = 1`):** `yuHalfEndpointOne : YuHalfEndpointOne`
* **Stage H1 (`9/10 ≤ |ρ| ≤ 1` / `< 1`):**
  - `yuHalfHighRhoBoolean   : YuHalfHighRhoBoolean`
  - `yuHalfHighRhoBooleanEq : YuHalfHighRhoBooleanEq`
  - `yuHalfHighRhoBounded   : YuHalfHighRhoBounded`
  - `yuHalfHighRhoBoundedEq : YuHalfHighRhoBoundedEq`
* **Stage H2 (Full Unconditional Yu `q = 1/2` Conjecture across all `ρ ∈ [-1, 1]`):**
  - `yuHalfFullBoolean      : YuHalfFullBoolean`
  - `yuHalfFullBooleanEq    : YuHalfFullBooleanEq`
  - `yuHalfFullBounded      : YuHalfFullBounded`
  - `yuHalfFullBoundedEq    : YuHalfFullBoundedEq`
-/

namespace YuHalf

open YuHalf.Spec
open YuHalf.Bridge
open YuHalf.Induction

/-- **H0 (`|ρ| = 1` endpoint):** `0 ≤ deficit ρ f` and `deficit ρ f = 0 ↔ IsBoolean f` for balanced bounded `f`. -/
theorem yuHalfEndpointOne : YuHalfEndpointOne :=
  YuHalf.Bridge.yuHalfEndpointOne

/-- **H1a:** High-correlation (`9/10 ≤ |ρ| ≤ 1`) balanced Boolean inequality. -/
theorem yuHalfHighRhoBoolean : YuHalfHighRhoBoolean :=
  highRhoBoolean_of_pos highRho_boolean_pos

/-- **H1b:** High-correlation (`9/10 ≤ |ρ| < 1`) balanced Boolean dictator-only equality. -/
theorem yuHalfHighRhoBooleanEq : YuHalfHighRhoBooleanEq :=
  highRhoBooleanEq_of_pos highRho_boolean_pos

/-- **H1c:** High-correlation (`9/10 ≤ |ρ| ≤ 1`) balanced bounded inequality. -/
theorem yuHalfHighRhoBounded : YuHalfHighRhoBounded :=
  highRhoBounded_of_pos highRho_boolean_pos

/-- **H1d:** High-correlation (`9/10 ≤ |ρ| < 1`) balanced bounded dictator-only equality. -/
theorem yuHalfHighRhoBoundedEq : YuHalfHighRhoBoundedEq :=
  highRhoBoundedEq_of_pos highRho_boolean_pos

/-- **H2a:** Full unconditional Yu `q = 1/2` balanced Boolean inequality across all `ρ ∈ [-1, 1]`. -/
theorem yuHalfFullBoolean : YuHalfFullBoolean :=
  fullBoolean_of_pos highRho_boolean_pos

/-- **H2b:** Full unconditional Yu `q = 1/2` balanced Boolean equality cases across all `0 < |ρ| < 1`. -/
theorem yuHalfFullBooleanEq : YuHalfFullBooleanEq :=
  fullBooleanEq_of_pos highRho_boolean_pos

/-- **H2c:** Full unconditional Yu `q = 1/2` balanced bounded inequality across all `ρ ∈ [-1, 1]`. -/
theorem yuHalfFullBounded : YuHalfFullBounded :=
  fullBounded_of_pos highRho_boolean_pos

/-- **H2d:** Full unconditional Yu `q = 1/2` balanced bounded equality cases across all `0 < |ρ| < 1`. -/
theorem yuHalfFullBoundedEq : YuHalfFullBoundedEq :=
  fullBoundedEq_of_pos highRho_boolean_pos

end YuHalf
