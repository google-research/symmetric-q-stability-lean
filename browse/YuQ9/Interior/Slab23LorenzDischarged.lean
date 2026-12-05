/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/
import YuQ9.Interior.Slab23Bridge
import YuQ9.Interior.Slab23StdLorenz

/-!
# `YuQ9.Interior.Slab23LorenzDischarged`: Full Interior `Slab23` (`ρ ∈ [661 / 1000, 669 / 1000]`) with 100% Lorenz Discharged

Composes `Slab23Bridge.slab23_strict`, `Slab23StdLorenz.slab23_stdLorenz_of_twoPt`, and
`Slab23EllLorenz.slab23_smoothLorenz_of_twoPt`, leaving ONLY `Slab23FourierCutHyp` and
Track F2's Stage-2 anchor(s) `.r06650`, `.r0669`.

ZERO `sorry`, ZERO `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

namespace YuQ9.Interior

open YuQ9.Interior.EllAnchor

/-- **Full Interior `Slab23` (`ρ ∈ [661 / 1000, 669 / 1000]`)**, parametric strictly on `Slab23FourierCutHyp`
and Track F2's Stage-2 anchor(s). -/
theorem slab23_strict_of_twoPt
    (hFCut : Slab23FourierCutHyp)
    (hTP_r06650 : EllAnchorTwoPtHyp .r06650)
    (hTP_r0669 : EllAnchorTwoPtHyp .r0669) :
    SlabStrict (661 / 1000) (669 / 1000) :=
  slab23_strict hFCut
    (slab23_stdLorenz_of_twoPt hTP_r06650 hTP_r0669)
    (slab23_smoothLorenz_of_twoPt hTP_r06650 hTP_r0669)

end YuQ9.Interior
