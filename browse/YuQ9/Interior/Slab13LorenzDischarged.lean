/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/
import YuQ9.Interior.Slab13Bridge
import YuQ9.Interior.Slab13StdLorenz

/-!
# `YuQ9.Interior.Slab13LorenzDischarged`: Full Interior `Slab13` (`ρ ∈ [29 / 50, 147 / 250]`) with 100% Lorenz Discharged

Composes `Slab13Bridge.slab13_strict`, `Slab13StdLorenz.slab13_stdLorenz_of_twoPt`, and
`Slab13EllLorenz.slab13_smoothLorenz_of_twoPt`, leaving ONLY `Slab13FourierCutHyp` and
Track F2's Stage-2 anchor(s) `.r05840`, `.r0588`.

ZERO `sorry`, ZERO `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

namespace YuQ9.Interior

open YuQ9.Interior.EllAnchor

/-- **Full Interior `Slab13` (`ρ ∈ [29 / 50, 147 / 250]`)**, parametric strictly on `Slab13FourierCutHyp`
and Track F2's Stage-2 anchor(s). -/
theorem slab13_strict_of_twoPt
    (hFCut : Slab13FourierCutHyp)
    (hTP_r05840 : EllAnchorTwoPtHyp .r05840)
    (hTP_r0588 : EllAnchorTwoPtHyp .r0588) :
    SlabStrict (29 / 50) (147 / 250) :=
  slab13_strict hFCut
    (slab13_stdLorenz_of_twoPt hTP_r05840 hTP_r0588)
    (slab13_smoothLorenz_of_twoPt hTP_r05840 hTP_r0588)

end YuQ9.Interior
