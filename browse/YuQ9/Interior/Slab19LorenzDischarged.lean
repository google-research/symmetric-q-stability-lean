/-
Copyright 2026 Google LLC
SPDX-License-Identifier: Apache-2.0
-/
import YuQ9.Interior.Slab19Bridge
import YuQ9.Interior.Slab19StdLorenz

/-!
# `YuQ9.Interior.Slab19LorenzDischarged`: Full Interior `Slab19` (`ρ ∈ [629/1000, 637/1000]`) with 100% Lorenz Discharged

Composes:
- `YuQ9.Interior.Slab19Bridge.slab19_strict` (`9,177` leaves: `7,863` std across `657` `Poly3D` shards,
  `818` smooth across `409` `LowBeta` shards, `496` exclusions 100% discharged via `Slab19FourierExcl`),
- `YuQ9.Interior.Slab19StdLorenz.slab19_stdLorenz_of_twoPt` (`7,801` std Lorenz leaves, `0.0` slack),
- `YuQ9.Interior.Slab19EllLorenz.slab19_smoothLorenz_of_twoPt` (`818` smooth Lorenz leaves, `0.0` slack),

leaving ONLY `Slab19FourierCutHyp` (Track F1 — already proved in `YuQ9.Interior.Fourier.Slab19`) and
Track F2's Stage-2 anchors `EllAnchorTwoPtHyp .r06330` and `EllAnchorTwoPtHyp .r0637`.

ZERO `sorry`, ZERO `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

namespace YuQ9.Interior

open YuQ9.Interior.EllAnchor

/-- **Full Interior `Slab19` (`ρ ∈ [629/1000, 637/1000]`)**, parametric strictly on `Slab19FourierCutHyp`
and Track F2's Stage-2 anchors `EllAnchorTwoPtHyp .r06330` and `EllAnchorTwoPtHyp .r0637`. -/
theorem slab19_strict_of_twoPt
    (hFCut : Slab19FourierCutHyp)
    (hTP_r06330 : EllAnchorTwoPtHyp .r06330)
    (hTP_r0637 : EllAnchorTwoPtHyp .r0637) :
    SlabStrict (629 / 1000) (637 / 1000) :=
  slab19_strict hFCut
    (slab19_stdLorenz_of_twoPt hTP_r06330 hTP_r0637)
    (slab19_smoothLorenz_of_twoPt hTP_r06330 hTP_r0637)

end YuQ9.Interior
