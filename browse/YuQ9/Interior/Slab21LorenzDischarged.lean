/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/
import YuQ9.Interior.Slab21Bridge
import YuQ9.Interior.Slab21StdLorenz

/-!
# `YuQ9.Interior.Slab21LorenzDischarged`: Full Interior `Slab21` (`ρ ∈ [129 / 200, 653 / 1000]`) with 100% Lorenz Discharged

Composes `Slab21Bridge.slab21_strict`, `Slab21StdLorenz.slab21_stdLorenz_of_twoPt`, and
`Slab21EllLorenz.slab21_smoothLorenz_of_twoPt`, leaving ONLY `Slab21FourierCutHyp` and
Track F2's Stage-2 anchor(s) `.r06490`, `.r0653`.

ZERO `sorry`, ZERO `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

namespace YuQ9.Interior

open YuQ9.Interior.EllAnchor

/-- **Full Interior `Slab21` (`ρ ∈ [129 / 200, 653 / 1000]`)**, parametric strictly on `Slab21FourierCutHyp`
and Track F2's Stage-2 anchor(s). -/
theorem slab21_strict_of_twoPt
    (hFCut : Slab21FourierCutHyp)
    (hTP_r06490 : EllAnchorTwoPtHyp .r06490)
    (hTP_r0653 : EllAnchorTwoPtHyp .r0653) :
    SlabStrict (129 / 200) (653 / 1000) :=
  slab21_strict hFCut
    (slab21_stdLorenz_of_twoPt hTP_r06490 hTP_r0653)
    (slab21_smoothLorenz_of_twoPt hTP_r06490 hTP_r0653)

end YuQ9.Interior
