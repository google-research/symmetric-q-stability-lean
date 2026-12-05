/-
Copyright 2026 Google LLC
SPDX-License-Identifier: Apache-2.0
-/
import YuQ9.Interior.Slab05Bridge
import YuQ9.Interior.Slab05StdLorenz

/-!
# `YuQ9.Interior.Slab05LorenzDischarged`: Full Interior `Slab05` (`ρ ∈ [99/200, 257/500]`) with 100% Lorenz Discharged

Composes:
- `YuQ9.Interior.Slab05Bridge.slab05_strict` (`4,007` leaves: `2,887` std across `1,451` `Poly3D` sub-shards,
  `548` smooth across `274` `LowBeta` shards, `572` exclusions 100% discharged via `Slab05FourierExcl`),
- `YuQ9.Interior.Slab05StdLorenz.slab05_stdLorenz_of_twoPt` (`2,786` std Lorenz leaves, `0.0` slack),
- `YuQ9.Interior.Slab05EllLorenz.slab05_smoothLorenz_of_twoPt` (`548` smooth Lorenz leaves, `0.0` slack),

leaving ONLY `Slab05FourierCutHyp` (Track F1) and `EllAnchorTwoPtHyp .r0514` (Track F2).

ZERO `sorry`, ZERO `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

namespace YuQ9.Interior

open YuQ9.Interior.EllAnchor

/-- **Full Interior `Slab05` (`ρ ∈ [99/200, 257/500]`)**, parametric strictly on `Slab05FourierCutHyp`
and Track F2's single Stage-2 anchor `EllAnchorTwoPtHyp .r0514`. -/
theorem slab05_strict_of_twoPt
    (hFCut : Slab05FourierCutHyp)
    (hTP : EllAnchorTwoPtHyp .r0514) :
    SlabStrict (99 / 200) (257 / 500) :=
  slab05_strict hFCut
    (slab05_stdLorenz_of_twoPt hTP)
    (slab05_smoothLorenz_of_twoPt hTP)

end YuQ9.Interior
