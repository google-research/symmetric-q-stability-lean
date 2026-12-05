/-
Copyright 2026 Google LLC
SPDX-License-Identifier: Apache-2.0
-/
import YuQ9.Interior.Slab09Bridge
import YuQ9.Interior.Slab09StdLorenz

/-!
# `YuQ9.Interior.Slab09LorenzDischarged`: Full Interior `Slab09` (`ρ ∈ [137/250, 139/250]`) with 100% Lorenz Discharged

Composes:
- `YuQ9.Interior.Slab09Bridge.slab09_strict` (`4,298` leaves: `3,142` std across `1,612` `Poly3D` sub-shards,
  `717` smooth across `359` `LowBeta` shards, `439` exclusions 100% discharged via `Slab09FourierExcl`),
- `YuQ9.Interior.Slab09StdLorenz.slab09_stdLorenz_of_twoPt` (`3,105` std Lorenz leaves, `0.0` slack),
- `YuQ9.Interior.Slab09EllLorenz.slab09_smoothLorenz_of_twoPt` (`717` smooth Lorenz leaves, `0.0` slack),

leaving ONLY `Slab09FourierCutHyp` (Track F1) and `EllAnchorTwoPtHyp .r0556` (Track F2).

ZERO `sorry`, ZERO `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

namespace YuQ9.Interior

open YuQ9.Interior.EllAnchor

/-- **Full Interior `Slab09` (`ρ ∈ [137/250, 139/250]`)**, parametric strictly on `Slab09FourierCutHyp`
and Track F2's single Stage-2 anchor `EllAnchorTwoPtHyp .r0556`. -/
theorem slab09_strict_of_twoPt
    (hFCut : Slab09FourierCutHyp)
    (hTP : EllAnchorTwoPtHyp .r0556) :
    SlabStrict (137 / 250) (139 / 250) :=
  slab09_strict hFCut
    (slab09_stdLorenz_of_twoPt hTP)
    (slab09_smoothLorenz_of_twoPt hTP)

end YuQ9.Interior
