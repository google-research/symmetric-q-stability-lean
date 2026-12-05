/-
Copyright 2026 Google LLC
SPDX-License-Identifier: Apache-2.0
-/
import YuQ9.Interior.Slab10Bridge
import YuQ9.Interior.Slab10StdLorenz

/-!
# `YuQ9.Interior.Slab10LorenzDischarged`: Full Interior `Slab10` (`ρ ∈ [139/250, 141/250]`) with 100% Lorenz Discharged

Composes:
- `YuQ9.Interior.Slab10Bridge.slab10_strict` (`5,119` leaves: `3,731` std across `2,074` `Poly3D` sub-shards,
  `918` smooth across `459` `LowBeta` shards, `470` exclusions 100% discharged via `Slab10FourierExcl`),
- `YuQ9.Interior.Slab10StdLorenz.slab10_stdLorenz_of_twoPt` (`3,698` std Lorenz leaves, `0.0` slack),
- `YuQ9.Interior.Slab10EllLorenz.slab10_smoothLorenz_of_twoPt` (`918` smooth Lorenz leaves, `0.0` slack),

leaving ONLY `Slab10FourierCutHyp` (Track F1) and `EllAnchorTwoPtHyp .r0564` (Track F2).

ZERO `sorry`, ZERO `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

namespace YuQ9.Interior

open YuQ9.Interior.EllAnchor

/-- **Full Interior `Slab10` (`ρ ∈ [139/250, 141/250]`)**, parametric strictly on `Slab10FourierCutHyp`
and Track F2's single Stage-2 anchor `EllAnchorTwoPtHyp .r0564`. -/
theorem slab10_strict_of_twoPt
    (hFCut : Slab10FourierCutHyp)
    (hTP : EllAnchorTwoPtHyp .r0564) :
    SlabStrict (139 / 250) (141 / 250) :=
  slab10_strict hFCut
    (slab10_stdLorenz_of_twoPt hTP)
    (slab10_smoothLorenz_of_twoPt hTP)

end YuQ9.Interior
