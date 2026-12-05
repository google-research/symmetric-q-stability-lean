/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/
import YuQ9.Interior.Slab25Bridge
import YuQ9.Interior.Slab25StdLorenz

/-!
# `YuQ9.Interior.Slab25LorenzDischarged`: Full Interior `Slab25` (`ρ ∈ [169 / 250, 687 / 1000]`) with 100% Lorenz Discharged

Composes `Slab25Bridge.slab25_strict`, `Slab25StdLorenz.slab25_stdLorenz_of_twoPt`, and
`Slab25EllLorenz.slab25_smoothLorenz_of_twoPt`, leaving ONLY `Slab25FourierCutHyp` and
Track F2's Stage-2 anchor(s) `.r06815`, `.r0687`.

ZERO `sorry`, ZERO `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

namespace YuQ9.Interior

open YuQ9.Interior.EllAnchor

/-- **Full Interior `Slab25` (`ρ ∈ [169 / 250, 687 / 1000]`)**, parametric strictly on `Slab25FourierCutHyp`
and Track F2's Stage-2 anchor(s). -/
theorem slab25_strict_of_twoPt
    (hFCut : Slab25FourierCutHyp)
    (hTP_r06815 : EllAnchorTwoPtHyp .r06815)
    (hTP_r0687 : EllAnchorTwoPtHyp .r0687) :
    SlabStrict (169 / 250) (687 / 1000) :=
  slab25_strict hFCut
    (slab25_stdLorenz_of_twoPt hTP_r06815 hTP_r0687)
    (slab25_smoothLorenz_of_twoPt hTP_r06815 hTP_r0687)

end YuQ9.Interior
