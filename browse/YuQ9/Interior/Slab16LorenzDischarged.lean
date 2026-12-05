/-
Copyright 2026 Google LLC
SPDX-License-Identifier: Apache-2.0
-/
import YuQ9.Interior.Slab16Bridge
import YuQ9.Interior.Slab16StdLorenz

/-!
# `YuQ9.Interior.Slab16LorenzDischarged`: Full Interior `Slab16` (`ρ ∈ [151 / 250, 153 / 250]`) with 100% Lorenz Discharged

Composes `Slab16Bridge.slab16_strict`, `Slab16StdLorenz.slab16_stdLorenz_of_twoPt`, and
`Slab16EllLorenz.slab16_smoothLorenz_of_twoPt`, leaving ONLY `Slab16FourierCutHyp` and
Track F2's Stage-2 anchors `.r06080`, `.r0612`.

ZERO `sorry`, ZERO `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

namespace YuQ9.Interior

open YuQ9.Interior.EllAnchor

/-- **Full Interior `Slab16` (`ρ ∈ [151 / 250, 153 / 250]`)**, parametric strictly on `Slab16FourierCutHyp`
and Track F2's Stage-2 anchors. -/
theorem slab16_strict_of_twoPt
    (hFCut : Slab16FourierCutHyp)
    (hTP_r06080 : EllAnchorTwoPtHyp .r06080)
    (hTP_r0612 : EllAnchorTwoPtHyp .r0612) :
    SlabStrict (151 / 250) (153 / 250) :=
  slab16_strict hFCut
    (slab16_stdLorenz_of_twoPt hTP_r06080 hTP_r0612)
    (slab16_smoothLorenz_of_twoPt hTP_r06080 hTP_r0612)

end YuQ9.Interior
