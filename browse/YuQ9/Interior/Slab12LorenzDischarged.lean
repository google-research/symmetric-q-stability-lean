/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/
import YuQ9.Interior.Slab12Bridge
import YuQ9.Interior.Slab12StdLorenz

/-!
# `YuQ9.Interior.Slab12LorenzDischarged`: Full Interior `Slab12` (`ρ ∈ [143 / 250, 29 / 50]`) with 100% Lorenz Discharged

Composes `Slab12Bridge.slab12_strict`, `Slab12StdLorenz.slab12_stdLorenz_of_twoPt`, and
`Slab12EllLorenz.slab12_smoothLorenz_of_twoPt`, leaving ONLY `Slab12FourierCutHyp` and
Track F2's Stage-2 anchor(s) `.r05760`, `.r0580`.

ZERO `sorry`, ZERO `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

namespace YuQ9.Interior

open YuQ9.Interior.EllAnchor

/-- **Full Interior `Slab12` (`ρ ∈ [143 / 250, 29 / 50]`)**, parametric strictly on `Slab12FourierCutHyp`
and Track F2's Stage-2 anchor(s). -/
theorem slab12_strict_of_twoPt
    (hFCut : Slab12FourierCutHyp)
    (hTP_r05760 : EllAnchorTwoPtHyp .r05760)
    (hTP_r0580 : EllAnchorTwoPtHyp .r0580) :
    SlabStrict (143 / 250) (29 / 50) :=
  slab12_strict hFCut
    (slab12_stdLorenz_of_twoPt hTP_r05760 hTP_r0580)
    (slab12_smoothLorenz_of_twoPt hTP_r05760 hTP_r0580)

end YuQ9.Interior
