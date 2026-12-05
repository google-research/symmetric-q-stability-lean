/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/
import YuQ9.Interior.Slab03Bridge
import YuQ9.Interior.Slab03StdLorenz

/-!
# `YuQ9.Interior.Slab03LorenzDischarged`: Full Interior `Slab03` (`ρ ∈ [2/5, 93/200]`) with 100% Lorenz Discharged

Composes:
- `YuQ9.Interior.Slab03Bridge.slab03_strict` (`15,710` leaves: `14,804` std across `6,080` `Poly3D` sub-shards,
  `358` smooth across `179` `LowBeta` shards, `548` exclusions 100% discharged via `Slab03FourierExcl`),
- `YuQ9.Interior.Slab03StdLorenz.slab03_stdLorenz_of_twoPt` (`12,843` std Lorenz leaves, `0.0` slack),
- `YuQ9.Interior.Slab03EllLorenz.slab03_smoothLorenz_of_twoPt` (`358` smooth Lorenz leaves, `0.0` slack),

leaving ONLY `Slab03FourierCutHyp` (Track F1) and `EllAnchorTwoPtHyp .r0465` (Track F2, already unconditionally
proved by `YuQ9.Ell.EllR0465_twoPointValid`).

ZERO `sorry`, ZERO `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

namespace YuQ9.Interior

open YuQ9.Interior.EllAnchor

/-- **Full Interior `Slab03` (`ρ ∈ [2/5, 93/200]`)**, parametric strictly on `Slab03FourierCutHyp`
and Track F2's single Stage-2 anchor `EllAnchorTwoPtHyp .r0465`. -/
theorem slab03_strict_of_twoPt
    (hFCut : Slab03FourierCutHyp)
    (hTP : EllAnchorTwoPtHyp .r0465) :
    SlabStrict (2 / 5) (93 / 200) :=
  slab03_strict hFCut
    (slab03_stdLorenz_of_twoPt hTP)
    (slab03_smoothLorenz_of_twoPt hTP)

end YuQ9.Interior
