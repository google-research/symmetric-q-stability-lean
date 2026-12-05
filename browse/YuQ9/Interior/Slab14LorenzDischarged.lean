/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/
import YuQ9.Interior.Slab14Bridge
import YuQ9.Interior.Slab14StdLorenz

/-!
# `YuQ9.Interior.Slab14LorenzDischarged`: Full Interior `Slab14` (`ρ ∈ [147 / 250, 149 / 250]`) with 100% Lorenz Discharged

Composes `Slab14Bridge.slab14_strict`, `Slab14StdLorenz.slab14_stdLorenz_of_twoPt`, and
`Slab14EllLorenz.slab14_smoothLorenz_of_twoPt`, leaving ONLY `Slab14FourierCutHyp` and
Track F2's Stage-2 anchor(s) `.r05920`, `.r0596`.

ZERO `sorry`, ZERO `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

namespace YuQ9.Interior

open YuQ9.Interior.EllAnchor

/-- **Full Interior `Slab14` (`ρ ∈ [147 / 250, 149 / 250]`)**, parametric strictly on `Slab14FourierCutHyp`
and Track F2's Stage-2 anchor(s). -/
theorem slab14_strict_of_twoPt
    (hFCut : Slab14FourierCutHyp)
    (hTP_r05920 : EllAnchorTwoPtHyp .r05920)
    (hTP_r0596 : EllAnchorTwoPtHyp .r0596) :
    SlabStrict (147 / 250) (149 / 250) :=
  slab14_strict hFCut
    (slab14_stdLorenz_of_twoPt hTP_r05920 hTP_r0596)
    (slab14_smoothLorenz_of_twoPt hTP_r05920 hTP_r0596)

end YuQ9.Interior
