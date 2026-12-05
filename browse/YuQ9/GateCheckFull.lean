/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/
import YuQ9.Headline
import YuQ9.Gate
import YuQ9.SpecSanity

/-!
# `YuQ9.GateCheckFull`: Full Elaborated Kernel-Cone Trust Gate (G1 — All 13 Headlines H0 + H1 + H2)

Runs the SHA256-allowlisted trust gate `YuQ9/Gate.lean` on:
* the full kernel dependency cones of ALL 13 unconditional headline theorems exported by
  `YuQ9/Headline.lean` (Stages H0, H1, and H2 across `q ∈ [1/2, 9]` and `ρ ∈ [-1, 1]`);
* every constant of every `YuQ9`, `YuHalf`, and `QStab` module in the entire import closure
  (`#yuq9_gate_modules YuQ9 YuHalf QStab`);
* cross-check of the gate's axiom traversal against `Lean.CollectAxioms` (`#yuq9_gate_crosscheck`),
  plus explicit `#print axioms` output for all 13 headline theorems.
-/

#yuq9_gate_check [
  YuQ9.yuBalancedCKBounded,
  YuQ9.yuBalancedCKBoundedEq,
  YuQ9.yuQHalfToOneBounded,
  YuQ9.yuQHalfToOneBoundedEq,
  YuQ9.yuQOneToTwoBounded,
  YuQ9.yuQOneToTwoBoundedEq,
  YuQ9.yuQ9AtNineBoolean,
  YuQ9.yuQ9AtNineBounded,
  YuQ9.yuQ9AtNineBoundedEq,
  YuQ9.yuQ9Interval29Boolean,
  YuQ9.yuQ9Interval19Boolean,
  YuQ9.yuQ9Interval19Bounded,
  YuQ9.yuQ9Interval19BoundedEq
]

#yuq9_gate_modules YuQ9 YuHalf QStab

#yuq9_gate_crosscheck [
  YuQ9.yuBalancedCKBounded,
  YuQ9.yuBalancedCKBoundedEq,
  YuQ9.yuQHalfToOneBounded,
  YuQ9.yuQHalfToOneBoundedEq,
  YuQ9.yuQOneToTwoBounded,
  YuQ9.yuQOneToTwoBoundedEq,
  YuQ9.yuQ9AtNineBoolean,
  YuQ9.yuQ9AtNineBounded,
  YuQ9.yuQ9AtNineBoundedEq,
  YuQ9.yuQ9Interval29Boolean,
  YuQ9.yuQ9Interval19Boolean,
  YuQ9.yuQ9Interval19Bounded,
  YuQ9.yuQ9Interval19BoundedEq
]

#print axioms YuQ9.yuBalancedCKBounded
#print axioms YuQ9.yuBalancedCKBoundedEq
#print axioms YuQ9.yuQHalfToOneBounded
#print axioms YuQ9.yuQHalfToOneBoundedEq
#print axioms YuQ9.yuQOneToTwoBounded
#print axioms YuQ9.yuQOneToTwoBoundedEq
#print axioms YuQ9.yuQ9AtNineBoolean
#print axioms YuQ9.yuQ9AtNineBounded
#print axioms YuQ9.yuQ9AtNineBoundedEq
#print axioms YuQ9.yuQ9Interval29Boolean
#print axioms YuQ9.yuQ9Interval19Boolean
#print axioms YuQ9.yuQ9Interval19Bounded
#print axioms YuQ9.yuQ9Interval19BoundedEq
