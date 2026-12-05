/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/
import YuQ9.Interior.Slab11Bridge
import YuQ9.Interior.Slab11StdLorenz

/-!
# `YuQ9.Interior.Slab11LorenzDischarged`: Full Interior `Slab11` (`ρ ∈ [141 / 250, 143 / 250]`) with 100% Lorenz Discharged

Composes `Slab11Bridge.slab11_strict`, `Slab11StdLorenz.slab11_stdLorenz_of_twoPt`, and
`Slab11EllLorenz.slab11_smoothLorenz_of_twoPt`, leaving ONLY `Slab11FourierCutHyp` and
Track F2's Stage-2 anchor(s) `.r0572`.

ZERO `sorry`, ZERO `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

namespace YuQ9.Interior

open YuQ9.Interior.EllAnchor

/-- **Full Interior `Slab11` (`ρ ∈ [141 / 250, 143 / 250]`)**, parametric strictly on `Slab11FourierCutHyp`
and Track F2's Stage-2 anchor(s). -/
theorem slab11_strict_of_twoPt
    (hFCut : Slab11FourierCutHyp)
    (hTP_r0572 : EllAnchorTwoPtHyp .r0572) :
    SlabStrict (141 / 250) (143 / 250) :=
  slab11_strict hFCut
    (slab11_stdLorenz_of_twoPt hTP_r0572)
    (slab11_smoothLorenz_of_twoPt hTP_r0572)

end YuQ9.Interior
