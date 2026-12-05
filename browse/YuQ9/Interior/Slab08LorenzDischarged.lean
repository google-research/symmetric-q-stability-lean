/-
Copyright 2026 Google LLC
SPDX-License-Identifier: Apache-2.0
-/
import YuQ9.Interior.Slab08Bridge
import YuQ9.Interior.Slab08StdLorenz

/-!
# `YuQ9.Interior.Slab08LorenzDischarged`: Full Interior `Slab08` (`ρ ∈ [271/500, 137/250]`) with 100% Lorenz Discharged

Composes:
- `YuQ9.Interior.Slab08Bridge.slab08_strict` (`10,678` leaves: `10,016` std across `835` `Poly3D` shards,
  `363` smooth across `182` `LowBeta` shards, `299` exclusions 100% discharged via `Slab08FourierExcl`),
- `YuQ9.Interior.Slab08StdLorenz.slab08_stdLorenz_of_twoPt` (`9,981` std Lorenz leaves, `0.0` slack),
- `YuQ9.Interior.Slab08EllLorenz.slab08_smoothLorenz_of_twoPt` (`363` smooth Lorenz leaves, `0.0` slack),

leaving ONLY `Slab08FourierCutHyp` (Track F1) and `EllAnchorTwoPtHyp .r0548` (Track F2).

ZERO `sorry`, ZERO `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

namespace YuQ9.Interior

open YuQ9.Interior.EllAnchor

/-- **Full Interior `Slab08` (`ρ ∈ [271/500, 137/250]`)**, parametric strictly on `Slab08FourierCutHyp`
and Track F2's single Stage-2 anchor `EllAnchorTwoPtHyp .r0548`. -/
theorem slab08_strict_of_twoPt
    (hFCut : Slab08FourierCutHyp)
    (hTP : EllAnchorTwoPtHyp .r0548) :
    SlabStrict (271 / 500) (137 / 250) :=
  slab08_strict hFCut
    (slab08_stdLorenz_of_twoPt hTP)
    (slab08_smoothLorenz_of_twoPt hTP)

end YuQ9.Interior
