/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/
import YuQ9.Interior.Slab18Bridge
import YuQ9.Interior.Slab18StdLorenz

/-!
# `YuQ9.Interior.Slab18LorenzDischarged`: Full Interior `Slab18` (`ρ ∈ [31/50, 629/1000]`) with 100% Lorenz Discharged

Composes `Slab18Bridge.slab18_strict`, `Slab18StdLorenz.slab18_stdLorenz_of_twoPt`, and
`Slab18EllLorenz.slab18_smoothLorenz_of_twoPt`, leaving ONLY `Slab18FourierCutHyp` and
Track F2's Stage-2 anchors `.r06245`, `.r0629`.

ZERO `sorry`, ZERO `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

namespace YuQ9.Interior

open YuQ9.Interior.EllAnchor

/-- **Full Interior `Slab18` (`ρ ∈ [31/50, 629/1000]`)**, parametric strictly on `Slab18FourierCutHyp`
and Track F2's Stage-2 anchors `.r06245`, `.r0629`. -/
theorem slab18_strict_of_twoPt
    (hFCut : Slab18FourierCutHyp)
    (hTP_r06245 : EllAnchorTwoPtHyp .r06245)
    (hTP_r0629 : EllAnchorTwoPtHyp .r0629) :
    SlabStrict (31 / 50) (629 / 1000) :=
  slab18_strict hFCut
    (slab18_stdLorenz_of_twoPt hTP_r06245 hTP_r0629)
    (slab18_smoothLorenz_of_twoPt hTP_r06245 hTP_r0629)

end YuQ9.Interior
