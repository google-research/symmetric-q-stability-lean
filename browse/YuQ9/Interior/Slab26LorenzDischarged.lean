/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/
import YuQ9.Interior.Slab26Bridge
import YuQ9.Interior.Slab26StdLorenz

/-!
# `YuQ9.Interior.Slab26LorenzDischarged`: Full Interior `Slab26` (`ρ ∈ [687 / 1000, 349 / 500]`) with 100% Lorenz Discharged

Composes `Slab26Bridge.slab26_strict`, `Slab26StdLorenz.slab26_stdLorenz_of_twoPt`, and
`Slab26EllLorenz.slab26_smoothLorenz_of_twoPt`, leaving ONLY `Slab26FourierCutHyp` and
Track F2's Stage-2 anchor(s) `.r06925`, `.r0698`.

ZERO `sorry`, ZERO `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

namespace YuQ9.Interior

open YuQ9.Interior.EllAnchor

/-- **Full Interior `Slab26` (`ρ ∈ [687 / 1000, 349 / 500]`)**, parametric strictly on `Slab26FourierCutHyp`
and Track F2's Stage-2 anchor(s). -/
theorem slab26_strict_of_twoPt
    (hFCut : Slab26FourierCutHyp)
    (hTP_r06925 : EllAnchorTwoPtHyp .r06925)
    (hTP_r0698 : EllAnchorTwoPtHyp .r0698) :
    SlabStrict (687 / 1000) (349 / 500) :=
  slab26_strict hFCut
    (slab26_stdLorenz_of_twoPt hTP_r06925 hTP_r0698)
    (slab26_smoothLorenz_of_twoPt hTP_r06925 hTP_r0698)

end YuQ9.Interior
