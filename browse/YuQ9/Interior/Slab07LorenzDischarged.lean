/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/
import YuQ9.Interior.Slab07Bridge
import YuQ9.Interior.Slab07StdLorenz

/-!
# `YuQ9.Interior.Slab07LorenzDischarged`: Full Interior `Slab07` (`ρ ∈ [53/100, 271/500]`) with 100% Lorenz Discharged

Composes:
- `YuQ9.Interior.Slab07Bridge.slab07_strict` (`3,756` leaves: `2,703` std across `226` `Poly3D` shards,
  `675` smooth across `338` `LowBeta` shards, `378` exclusions 100% discharged via `Slab07FourierExcl`),
- `YuQ9.Interior.Slab07StdLorenz.slab07_stdLorenz_of_twoPt` (`2,645` std Lorenz leaves, `0.0` slack),
- `YuQ9.Interior.Slab07EllLorenz.slab07_smoothLorenz_of_twoPt` (`675` smooth Lorenz leaves, `0.0` slack),

leaving ONLY `Slab07FourierCutHyp` (Track F1) and `EllAnchorTwoPtHyp .r0542` (Track F2).

ZERO `sorry`, ZERO `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

namespace YuQ9.Interior

open YuQ9.Interior.EllAnchor

/-- **Full Interior `Slab07` (`ρ ∈ [53/100, 271/500]`)**, parametric strictly on `Slab07FourierCutHyp`
and Track F2's single Stage-2 anchor `EllAnchorTwoPtHyp .r0542`. -/
theorem slab07_strict_of_twoPt
    (hFCut : Slab07FourierCutHyp)
    (hTP : EllAnchorTwoPtHyp .r0542) :
    SlabStrict (53 / 100) (271 / 500) :=
  slab07_strict hFCut
    (slab07_stdLorenz_of_twoPt hTP)
    (slab07_smoothLorenz_of_twoPt hTP)

end YuQ9.Interior
