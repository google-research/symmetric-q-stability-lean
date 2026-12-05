/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/
import YuHalf.Gate
import YuHalf.Headline
import YuHalf.SpecSanity

/-!
# `YuHalf.GateCheck`: Elaborated Kernel-Cone Trust Gate (G1, Part 2)

Runs the SHA256-allowlisted trust gate `YuHalf/Gate.lean` (`scripts/gate.sh`) on:
* the full kernel dependency cones of all nine headline theorems exported by `YuHalf/Headline.lean`
  (`yuHalfEndpointOne`, `yuHalfHighRhoBoolean`, `yuHalfHighRhoBooleanEq`, `yuHalfHighRhoBounded`,
  `yuHalfHighRhoBoundedEq`, `yuHalfFullBoolean`, `yuHalfFullBooleanEq`, `yuHalfFullBounded`,
  `yuHalfFullBoundedEq`);
* every constant of every `YuHalf` and `QStab` module in this file's import closure
  (`#yuhalf_gate_modules YuHalf QStab`, including `YuHalf.Headline`, `YuHalf.SpecSanity`, all
  imported certificate shards, and all imported `QStab` Stage 1–2 modules);
* cross-check of the gate's axiom traversal against `Lean.CollectAxioms` (`#yuhalf_gate_crosscheck`),
  plus explicit `#print axioms` output for all nine headlines.

Any module outside this file's import closure is additionally scanned statically by
`scripts/scan_forbidden.py` and kernel-rechecked by `leanchecker`.
-/

#yuhalf_gate_check [
  YuHalf.yuHalfEndpointOne,
  YuHalf.yuHalfHighRhoBoolean,
  YuHalf.yuHalfHighRhoBooleanEq,
  YuHalf.yuHalfHighRhoBounded,
  YuHalf.yuHalfHighRhoBoundedEq,
  YuHalf.yuHalfFullBoolean,
  YuHalf.yuHalfFullBooleanEq,
  YuHalf.yuHalfFullBounded,
  YuHalf.yuHalfFullBoundedEq
]

#yuhalf_gate_modules YuHalf QStab

#yuhalf_gate_crosscheck [
  YuHalf.yuHalfEndpointOne,
  YuHalf.yuHalfHighRhoBoolean,
  YuHalf.yuHalfHighRhoBooleanEq,
  YuHalf.yuHalfHighRhoBounded,
  YuHalf.yuHalfHighRhoBoundedEq,
  YuHalf.yuHalfFullBoolean,
  YuHalf.yuHalfFullBooleanEq,
  YuHalf.yuHalfFullBounded,
  YuHalf.yuHalfFullBoundedEq
]

#print axioms YuHalf.yuHalfEndpointOne
#print axioms YuHalf.yuHalfHighRhoBoolean
#print axioms YuHalf.yuHalfHighRhoBooleanEq
#print axioms YuHalf.yuHalfHighRhoBounded
#print axioms YuHalf.yuHalfHighRhoBoundedEq
#print axioms YuHalf.yuHalfFullBoolean
#print axioms YuHalf.yuHalfFullBooleanEq
#print axioms YuHalf.yuHalfFullBounded
#print axioms YuHalf.yuHalfFullBoundedEq
