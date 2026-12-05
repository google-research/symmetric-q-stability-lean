/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/
import YuQ9.Interior.Slab29Bridge
import YuQ9.Interior.Slab29StdLorenz

/-!
# `YuQ9.Interior.Slab29LorenzDischarged`: Full Interior `Slab29` (`ρ ∈ [723 / 1000, 369 / 500]`) with 100% Lorenz Discharged

Composes `Slab29Bridge.slab29_strict`, `Slab29StdLorenz.slab29_stdLorenz_of_twoPt`, and
`Slab29EllLorenz.slab29_smoothLorenz_of_twoPt`, leaving ONLY `Slab29FourierCutHyp` and
Track F2's Stage-2 anchor(s) `.r07305`, `.r0738`.

ZERO `sorry`, ZERO `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

namespace YuQ9.Interior

open YuQ9.Interior.EllAnchor

/-- **Full Interior `Slab29` (`ρ ∈ [723 / 1000, 369 / 500]`)**, parametric strictly on `Slab29FourierCutHyp`
and Track F2's Stage-2 anchor(s). -/
theorem slab29_strict_of_twoPt
    (hFCut : Slab29FourierCutHyp)
    (hTP_r07305 : EllAnchorTwoPtHyp .r07305)
    (hTP_r0738 : EllAnchorTwoPtHyp .r0738) :
    SlabStrict (723 / 1000) (369 / 500) :=
  slab29_strict hFCut
    (slab29_stdLorenz_of_twoPt hTP_r07305 hTP_r0738)
    (slab29_smoothLorenz_of_twoPt hTP_r07305 hTP_r0738)

end YuQ9.Interior
