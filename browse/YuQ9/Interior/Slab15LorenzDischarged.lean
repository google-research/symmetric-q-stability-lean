/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/
import YuQ9.Interior.Slab15Bridge
import YuQ9.Interior.Slab15StdLorenz

/-!
# `YuQ9.Interior.Slab15LorenzDischarged`: Full Interior `Slab15` (`ρ ∈ [149 / 250, 151 / 250]`) with 100% Lorenz Discharged

Composes `Slab15Bridge.slab15_strict`, `Slab15StdLorenz.slab15_stdLorenz_of_twoPt`, and
`Slab15EllLorenz.slab15_smoothLorenz_of_twoPt`, leaving ONLY `Slab15FourierCutHyp` and
Track F2's Stage-2 anchors `.r06000`, `.r0604`.

ZERO `sorry`, ZERO `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

namespace YuQ9.Interior

open YuQ9.Interior.EllAnchor

/-- **Full Interior `Slab15` (`ρ ∈ [149 / 250, 151 / 250]`)**, parametric strictly on `Slab15FourierCutHyp`
and Track F2's Stage-2 anchors. -/
theorem slab15_strict_of_twoPt
    (hFCut : Slab15FourierCutHyp)
    (hTP_r06000 : EllAnchorTwoPtHyp .r06000)
    (hTP_r0604 : EllAnchorTwoPtHyp .r0604) :
    SlabStrict (149 / 250) (151 / 250) :=
  slab15_strict hFCut
    (slab15_stdLorenz_of_twoPt hTP_r06000 hTP_r0604)
    (slab15_smoothLorenz_of_twoPt hTP_r06000 hTP_r0604)

end YuQ9.Interior
