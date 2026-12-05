/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/
import YuQ9.Interior.Slab16Bridge
import YuQ9.Interior.Slab16StdLorenz

/-!
# `YuQ9.Interior.Slab16LorenzDischarged`: Full Interior `Slab16` (`ρ ∈ [151 / 250, 153 / 250]`) with 100% Lorenz Discharged

Composes `Slab16Bridge.slab16_strict`, `Slab16StdLorenz.slab16_stdLorenz_of_twoPt`, and
`Slab16EllLorenz.slab16_smoothLorenz_of_twoPt`, leaving ONLY `Slab16FourierCutHyp` and
Track F2's Stage-2 anchors `.r06080`, `.r0612`.

ZERO `sorry`, ZERO `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

namespace YuQ9.Interior

open YuQ9.Interior.EllAnchor

/-- **Full Interior `Slab16` (`ρ ∈ [151 / 250, 153 / 250]`)**, parametric strictly on `Slab16FourierCutHyp`
and Track F2's Stage-2 anchors. -/
theorem slab16_strict_of_twoPt
    (hFCut : Slab16FourierCutHyp)
    (hTP_r06080 : EllAnchorTwoPtHyp .r06080)
    (hTP_r0612 : EllAnchorTwoPtHyp .r0612) :
    SlabStrict (151 / 250) (153 / 250) :=
  slab16_strict hFCut
    (slab16_stdLorenz_of_twoPt hTP_r06080 hTP_r0612)
    (slab16_smoothLorenz_of_twoPt hTP_r06080 hTP_r0612)

end YuQ9.Interior
