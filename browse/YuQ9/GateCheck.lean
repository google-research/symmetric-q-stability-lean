/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/
import YuQ9.Gate
import YuQ9.HeadlineH0
import YuQ9.SpecSanity

/-!
# `YuQ9.GateCheck`: Elaborated Kernel-Cone Trust Gate (G1, Part 2 — Stage H0)

Runs the SHA256-allowlisted trust gate `YuQ9/Gate.lean` (`scripts/gate.sh --elaborated`) on:
* the full kernel dependency cones of all six Stage H0 headline theorems exported by
  `YuQ9/HeadlineH0.lean` (`yuBalancedCKBounded`, `yuBalancedCKBoundedEq`,
  `yuQHalfToOneBounded`, `yuQHalfToOneBoundedEq`, `yuQOneToTwoBounded`, `yuQOneToTwoBoundedEq`)
  plus the Stage H1/H2 master reduction `stageH1H2_of_monotoneQ9Strict`;
* every constant of every `YuQ9`, `YuHalf`, and `QStab` module in this file's import closure
  (`#yuq9_gate_modules YuQ9 YuHalf QStab`);
* cross-check of the gate's axiom traversal against `Lean.CollectAxioms` (`#yuq9_gate_crosscheck`),
  plus explicit `#print axioms` output for all six Stage H0 headlines and the master reduction.
-/

#yuq9_gate_check [
  YuQ9.yuBalancedCKBounded,
  YuQ9.yuBalancedCKBoundedEq,
  YuQ9.yuQHalfToOneBounded,
  YuQ9.yuQHalfToOneBoundedEq,
  YuQ9.yuQOneToTwoBounded,
  YuQ9.yuQOneToTwoBoundedEq,
  YuQ9.Reduction.SortHull.stageH1H2_of_monotoneQ9Strict
]

#yuq9_gate_modules YuQ9 YuHalf QStab

#yuq9_gate_crosscheck [
  YuQ9.yuBalancedCKBounded,
  YuQ9.yuBalancedCKBoundedEq,
  YuQ9.yuQHalfToOneBounded,
  YuQ9.yuQHalfToOneBoundedEq,
  YuQ9.yuQOneToTwoBounded,
  YuQ9.yuQOneToTwoBoundedEq,
  YuQ9.Reduction.SortHull.stageH1H2_of_monotoneQ9Strict
]

#print axioms YuQ9.yuBalancedCKBounded
#print axioms YuQ9.yuBalancedCKBoundedEq
#print axioms YuQ9.yuQHalfToOneBounded
#print axioms YuQ9.yuQHalfToOneBoundedEq
#print axioms YuQ9.yuQOneToTwoBounded
#print axioms YuQ9.yuQOneToTwoBoundedEq
#print axioms YuQ9.Reduction.SortHull.stageH1H2_of_monotoneQ9Strict
