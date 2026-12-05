/-
Copyright 2026 Google LLC
SPDX-License-Identifier: Apache-2.0
-/
import YuQ9.Interior.Slab06Bridge
import YuQ9.Interior.Slab06StdLorenz

/-!
# `YuQ9.Interior.Slab06LorenzDischarged`: Full Interior `Slab06` (`ρ ∈ [257/500, 53/100]`) with 100% Lorenz Discharged

Composes:
- `YuQ9.Interior.Slab06Bridge.slab06_strict` (`4,736` leaves: `3,402` std across `284` `Poly3D` shards,
  `732` smooth across `366` `LowBeta` shards, `602` exclusions 100% discharged via `Slab06FourierExcl`),
- `YuQ9.Interior.Slab06StdLorenz.slab06_stdLorenz_of_twoPt` (`3,310` std Lorenz leaves, `0.0` slack),
- `YuQ9.Interior.Slab06EllLorenz.slab06_smoothLorenz_of_twoPt` (`732` smooth Lorenz leaves, `0.0` slack),

leaving ONLY `Slab06FourierCutHyp` (Track F1) and `EllAnchorTwoPtHyp .r0530` (Track F2).

ZERO `sorry`, ZERO `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

namespace YuQ9.Interior

open YuQ9.Interior.EllAnchor

/-- **Full Interior `Slab06` (`ρ ∈ [257/500, 53/100]`)**, parametric strictly on `Slab06FourierCutHyp`
and Track F2's single Stage-2 anchor `EllAnchorTwoPtHyp .r0530`. -/
theorem slab06_strict_of_twoPt
    (hFCut : Slab06FourierCutHyp)
    (hTP : EllAnchorTwoPtHyp .r0530) :
    SlabStrict (257 / 500) (53 / 100) :=
  slab06_strict hFCut
    (slab06_stdLorenz_of_twoPt hTP)
    (slab06_smoothLorenz_of_twoPt hTP)

end YuQ9.Interior
