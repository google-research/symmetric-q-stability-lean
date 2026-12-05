/-
Copyright 2026 Google LLC
SPDX-License-Identifier: Apache-2.0
-/
import YuQ9.Interior.Slab20Bridge
import YuQ9.Interior.Slab20StdLorenz

/-!
# `YuQ9.Interior.Slab20LorenzDischarged`: Full Interior `Slab20` (`ρ ∈ [637/1000, 129/200]`) with 100% Lorenz Discharged

Composes:
- `YuQ9.Interior.Slab20Bridge.slab20_strict` (`18,202` leaves: `16,574` std across `1,383` `Poly3D` shards,
  `1,060` smooth across `530` `LowBeta` shards, `568` exclusions 100% discharged via `Slab20FourierExcl`),
- `YuQ9.Interior.Slab20StdLorenz.slab20_stdLorenz_of_twoPt` (`16,510` std Lorenz leaves, `0.0` slack),
- `YuQ9.Interior.Slab20EllLorenz.slab20_smoothLorenz_of_twoPt` (`1,060` smooth Lorenz leaves, `0.0` slack),

leaving ONLY `Slab20FourierCutHyp` (Track F1 — already proved in `YuQ9.Interior.Fourier.Slab20`) and
Track F2's Stage-2 anchors `EllAnchorTwoPtHyp .r06410` and `EllAnchorTwoPtHyp .r0645`.

ZERO `sorry`, ZERO `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

namespace YuQ9.Interior

open YuQ9.Interior.EllAnchor

/-- **Full Interior `Slab20` (`ρ ∈ [637/1000, 129/200]`)**, parametric strictly on `Slab20FourierCutHyp`
and Track F2's Stage-2 anchors `EllAnchorTwoPtHyp .r06410` and `EllAnchorTwoPtHyp .r0645`. -/
theorem slab20_strict_of_twoPt
    (hFCut : Slab20FourierCutHyp)
    (hTP_r06410 : EllAnchorTwoPtHyp .r06410)
    (hTP_r0645 : EllAnchorTwoPtHyp .r0645) :
    SlabStrict (637 / 1000) (129 / 200) :=
  slab20_strict hFCut
    (slab20_stdLorenz_of_twoPt hTP_r06410 hTP_r0645)
    (slab20_smoothLorenz_of_twoPt hTP_r06410 hTP_r0645)

end YuQ9.Interior
