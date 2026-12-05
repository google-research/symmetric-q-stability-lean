/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/
import YuQ9.Interior.Slab27Bridge
import YuQ9.Interior.Slab27StdLorenz

/-!
# `YuQ9.Interior.Slab27LorenzDischarged`: Full Interior `Slab27` (`ρ ∈ [349 / 500, 71 / 100]`) with 100% Lorenz Discharged

Composes `Slab27Bridge.slab27_strict`, `Slab27StdLorenz.slab27_stdLorenz_of_twoPt`, and
`Slab27EllLorenz.slab27_smoothLorenz_of_twoPt`, leaving ONLY `Slab27FourierCutHyp` and
Track F2's Stage-2 anchor(s) `.r07040`, `.r0710`.

ZERO `sorry`, ZERO `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

namespace YuQ9.Interior

open YuQ9.Interior.EllAnchor

/-- **Full Interior `Slab27` (`ρ ∈ [349 / 500, 71 / 100]`)**, parametric strictly on `Slab27FourierCutHyp`
and Track F2's Stage-2 anchor(s). -/
theorem slab27_strict_of_twoPt
    (hFCut : Slab27FourierCutHyp)
    (hTP_r07040 : EllAnchorTwoPtHyp .r07040)
    (hTP_r0710 : EllAnchorTwoPtHyp .r0710) :
    SlabStrict (349 / 500) (71 / 100) :=
  slab27_strict hFCut
    (slab27_stdLorenz_of_twoPt hTP_r07040 hTP_r0710)
    (slab27_smoothLorenz_of_twoPt hTP_r07040 hTP_r0710)

end YuQ9.Interior
