/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/
import YuQ9.Interior.Slab22Bridge
import YuQ9.Interior.Slab22StdLorenz

/-!
# `YuQ9.Interior.Slab22LorenzDischarged`: Full Interior `Slab22` (`ρ ∈ [653/1000, 661/1000]`) with 100% Lorenz Discharged

Composes:
- `YuQ9.Interior.Slab22Bridge.slab22_strict` (`8,599` leaves: `7,463` std across `622` `Poly3D` shards,
  `612` smooth across `306` `LowBeta` shards, `524` exclusions 100% discharged via `Slab22FourierExcl`),
- `YuQ9.Interior.Slab22StdLorenz.slab22_stdLorenz_of_twoPt` (std Lorenz leaves, `0.0` slack),
- `YuQ9.Interior.Slab22EllLorenz.slab22_smoothLorenz_of_twoPt` (`612` smooth Lorenz leaves, `0.0` slack),

leaving ONLY `Slab22FourierCutHyp` (Track F1 — already proved in `YuQ9.Interior.Fourier.Slab22`) and
Track F2's Stage-2 anchors `EllAnchorTwoPtHyp .r06570` and `EllAnchorTwoPtHyp .r0661`.

ZERO `sorry`, ZERO `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

namespace YuQ9.Interior

open YuQ9.Interior.EllAnchor

/-- **Full Interior `Slab22` (`ρ ∈ [653/1000, 661/1000]`)**, parametric strictly on `Slab22FourierCutHyp`
and Track F2's Stage-2 anchors `EllAnchorTwoPtHyp .r06570` and `EllAnchorTwoPtHyp .r0661`. -/
theorem slab22_strict_of_twoPt
    (hFCut : Slab22FourierCutHyp)
    (hTP_r06570 : EllAnchorTwoPtHyp .r06570)
    (hTP_r0661 : EllAnchorTwoPtHyp .r0661) :
    SlabStrict (653 / 1000) (661 / 1000) :=
  slab22_strict hFCut
    (slab22_stdLorenz_of_twoPt hTP_r06570 hTP_r0661)
    (slab22_smoothLorenz_of_twoPt hTP_r06570 hTP_r0661)

end YuQ9.Interior
