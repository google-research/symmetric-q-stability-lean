/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/
import YuQ9.Interior.Assembly
import YuQ9.HeadlineH0
import YuQ9.Reduction.SortHull
import YuQ9.Exterior.Uncond
import YuQ9.Spec
import YuQ9.SpecSanity
import YuQ9.Gate

/-!
# `YuQ9.GateCheckBackbone`: Full Unmodified G1 Gate on All Non-Middle-Slab Components & Master Reduction

Verifies via the SHA256-allowlisted trust gate `YuQ9/Gate.lean` (`#yuq9_gate_check`,
`#yuq9_gate_modules YuQ9 YuHalf QStab`, `#yuq9_gate_crosscheck`, and `#print axioms`):
* All `6` Stage H0 headline theorems (`YuQ9.HeadlineH0`: `q ∈ [1/2, 2]`),
* All `8` unconditional outer interior slabs (`Slab00`..`Slab02`, `Slab32`..`Slab36` in `YuQ9.Interior.Assembly`),
* The unconditional exterior proof (`YuQ9.Exterior.monotoneQ9Strict_of_interior_uncond`),
* The master Stage H1/H2 reduction (`YuQ9.Reduction.SortHull.stageH1H2_of_monotoneQ9Strict`), and
* The direct compositional proof `YuQ9.all13Headlines_of_remaining_slabs` deriving the conjunction of
  ALL `13` `YuQ9.Spec` headline theorems from the `29` middle-slab propositions `SlabStrict a_k b_k`
  (`k = 03..31`), each of which is discharged unconditionally by `YuQ9.Interior.slab{k}_strict_uncond`.
-/

set_option autoImplicit false

namespace YuQ9

open YuQ9.Spec YuQ9.Interior

/-- Direct compositional derivation of all `13` `YuQ9.Spec` headline theorems (`q ∈ [1/2, 9]`,
`ρ ∈ [-1, 1]`) from the `29` middle interior slab theorems `Slab03Uncond`..`Slab31Uncond`. -/
theorem all13Headlines_of_remaining_slabs
    (h03 : SlabStrict (2 / 5) (93 / 200))
    (h04 : SlabStrict (93 / 200) (99 / 200))
    (h05 : SlabStrict (99 / 200) (257 / 500))
    (h06 : SlabStrict (257 / 500) (53 / 100))
    (h07 : SlabStrict (53 / 100) (271 / 500))
    (h08 : SlabStrict (271 / 500) (137 / 250))
    (h09 : SlabStrict (137 / 250) (139 / 250))
    (h10 : SlabStrict (139 / 250) (141 / 250))
    (h11 : SlabStrict (141 / 250) (143 / 250))
    (h12 : SlabStrict (143 / 250) (29 / 50))
    (h13 : SlabStrict (29 / 50) (147 / 250))
    (h14 : SlabStrict (147 / 250) (149 / 250))
    (h15 : SlabStrict (149 / 250) (151 / 250))
    (h16 : SlabStrict (151 / 250) (153 / 250))
    (h17 : SlabStrict (153 / 250) (31 / 50))
    (h18 : SlabStrict (31 / 50) (629 / 1000))
    (h19 : SlabStrict (629 / 1000) (637 / 1000))
    (h20 : SlabStrict (637 / 1000) (129 / 200))
    (h21 : SlabStrict (129 / 200) (653 / 1000))
    (h22 : SlabStrict (653 / 1000) (661 / 1000))
    (h23 : SlabStrict (661 / 1000) (669 / 1000))
    (h24 : SlabStrict (669 / 1000) (169 / 250))
    (h25 : SlabStrict (169 / 250) (687 / 1000))
    (h26 : SlabStrict (687 / 1000) (349 / 500))
    (h27 : SlabStrict (349 / 500) (71 / 100))
    (h28 : SlabStrict (71 / 100) (723 / 1000))
    (h29 : SlabStrict (723 / 1000) (369 / 500))
    (h30 : SlabStrict (369 / 500) (189 / 250))
    (h31 : SlabStrict (189 / 250) (389 / 500)) :
    YuBalancedCKBounded ∧ YuBalancedCKBoundedEq ∧
    YuQHalfToOneBounded ∧ YuQHalfToOneBoundedEq ∧
    YuQOneToTwoBounded ∧ YuQOneToTwoBoundedEq ∧
    YuQ9AtNineBoolean ∧ YuQ9AtNineBounded ∧ YuQ9AtNineBoundedEq ∧
    YuQ9Interval29Boolean ∧ YuQ9Interval19Boolean ∧
    YuQ9Interval19Bounded ∧ YuQ9Interval19BoundedEq :=
  ⟨yuBalancedCKBounded, yuBalancedCKBoundedEq,
   yuQHalfToOneBounded, yuQHalfToOneBoundedEq,
   yuQOneToTwoBounded, yuQOneToTwoBoundedEq,
   YuQ9.Reduction.SortHull.stageH1H2_of_monotoneQ9Strict
     (monotoneQ9Strict_of_remaining_slabs
       h03 h04 h05 h06 h07 h08 h09 h10 h11 h12 h13 h14 h15 h16 h17
       h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31)⟩

end YuQ9

#yuq9_gate_check [
  YuQ9.yuBalancedCKBounded,
  YuQ9.yuBalancedCKBoundedEq,
  YuQ9.yuQHalfToOneBounded,
  YuQ9.yuQHalfToOneBoundedEq,
  YuQ9.yuQOneToTwoBounded,
  YuQ9.yuQOneToTwoBoundedEq,
  YuQ9.Interior.interiorBoxStrict_of_remaining_slabs,
  YuQ9.Interior.monotoneQ9Strict_of_remaining_slabs,
  YuQ9.Reduction.SortHull.stageH1H2_of_monotoneQ9Strict,
  YuQ9.all13Headlines_of_remaining_slabs
]

#yuq9_gate_modules YuQ9 YuHalf QStab

#yuq9_gate_crosscheck [
  YuQ9.yuBalancedCKBounded,
  YuQ9.yuBalancedCKBoundedEq,
  YuQ9.yuQHalfToOneBounded,
  YuQ9.yuQHalfToOneBoundedEq,
  YuQ9.yuQOneToTwoBounded,
  YuQ9.yuQOneToTwoBoundedEq,
  YuQ9.Interior.interiorBoxStrict_of_remaining_slabs,
  YuQ9.Interior.monotoneQ9Strict_of_remaining_slabs,
  YuQ9.Reduction.SortHull.stageH1H2_of_monotoneQ9Strict,
  YuQ9.all13Headlines_of_remaining_slabs
]

#print axioms YuQ9.yuBalancedCKBounded
#print axioms YuQ9.yuBalancedCKBoundedEq
#print axioms YuQ9.yuQHalfToOneBounded
#print axioms YuQ9.yuQHalfToOneBoundedEq
#print axioms YuQ9.yuQOneToTwoBounded
#print axioms YuQ9.yuQOneToTwoBoundedEq
#print axioms YuQ9.Interior.interiorBoxStrict_of_remaining_slabs
#print axioms YuQ9.Interior.monotoneQ9Strict_of_remaining_slabs
#print axioms YuQ9.Reduction.SortHull.stageH1H2_of_monotoneQ9Strict
#print axioms YuQ9.all13Headlines_of_remaining_slabs
