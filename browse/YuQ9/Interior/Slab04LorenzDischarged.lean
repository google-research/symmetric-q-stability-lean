/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/
import YuQ9.Interior.Slab04Bridge
import YuQ9.Interior.Slab04StdLorenz

/-!
# `YuQ9.Interior.Slab04LorenzDischarged`: Full Interior `Slab04` (`ρ ∈ [93/200, 99/200]`) with 100% Lorenz Discharged

Composes:
- `YuQ9.Interior.Slab04Bridge.slab04_strict` (`4,338` leaves: `3,176` std across `1,458` `Poly3D` sub-shards,
  `570` smooth across `285` `LowBeta` shards, `592` exclusions 100% discharged via `Slab04FourierExcl`),
- `YuQ9.Interior.Slab04StdLorenz.slab04_stdLorenz_of_twoPt` (`2,990` std Lorenz leaves, `0.0` slack),
- `YuQ9.Interior.Slab04EllLorenz.slab04_smoothLorenz_of_twoPt` (`570` smooth Lorenz leaves, `0.0` slack),

leaving ONLY `Slab04FourierCutHyp` (Track F1) and `EllAnchorTwoPtHyp .r0495` (Track F2).

ZERO `sorry`, ZERO `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

namespace YuQ9.Interior

open YuQ9.Interior.EllAnchor

/-- **Full Interior `Slab04` (`ρ ∈ [93/200, 99/200]`)**, parametric strictly on `Slab04FourierCutHyp`
and Track F2's single Stage-2 anchor `EllAnchorTwoPtHyp .r0495`. -/
theorem slab04_strict_of_twoPt
    (hFCut : Slab04FourierCutHyp)
    (hTP : EllAnchorTwoPtHyp .r0495) :
    SlabStrict (93 / 200) (99 / 200) :=
  slab04_strict hFCut
    (slab04_stdLorenz_of_twoPt hTP)
    (slab04_smoothLorenz_of_twoPt hTP)

end YuQ9.Interior
