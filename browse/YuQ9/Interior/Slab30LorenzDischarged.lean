/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/
import YuQ9.Interior.Slab30Bridge
import YuQ9.Interior.Slab30StdLorenz

/-!
# `YuQ9.Interior.Slab30LorenzDischarged`: Full Interior `Slab30` (`ρ ∈ [369 / 500, 189 / 250]`) with 100% Lorenz Discharged

Composes `Slab30Bridge.slab30_strict`, `Slab30StdLorenz.slab30_stdLorenz_of_twoPt`, and
`Slab30EllLorenz.slab30_smoothLorenz_of_twoPt`, leaving ONLY `Slab30FourierCutHyp` and
Track F2's Stage-2 anchor(s) `.r07470`, `.r0756`.

ZERO `sorry`, ZERO `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

namespace YuQ9.Interior

open YuQ9.Interior.EllAnchor

/-- **Full Interior `Slab30` (`ρ ∈ [369 / 500, 189 / 250]`)**, parametric strictly on `Slab30FourierCutHyp`
and Track F2's Stage-2 anchor(s). -/
theorem slab30_strict_of_twoPt
    (hFCut : Slab30FourierCutHyp)
    (hTP_r07470 : EllAnchorTwoPtHyp .r07470)
    (hTP_r0756 : EllAnchorTwoPtHyp .r0756) :
    SlabStrict (369 / 500) (189 / 250) :=
  slab30_strict hFCut
    (slab30_stdLorenz_of_twoPt hTP_r07470 hTP_r0756)
    (slab30_smoothLorenz_of_twoPt hTP_r07470 hTP_r0756)

end YuQ9.Interior
