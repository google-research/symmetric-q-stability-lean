/-
Copyright 2026 Google LLC
SPDX-License-Identifier: Apache-2.0
-/
import YuQ9.Interior.Slab24Bridge
import YuQ9.Interior.Slab24StdLorenz

/-!
# `YuQ9.Interior.Slab24LorenzDischarged`: Full Interior `Slab24` (`ρ ∈ [669 / 1000, 169 / 250]`) with 100% Lorenz Discharged

Composes `Slab24Bridge.slab24_strict`, `Slab24StdLorenz.slab24_stdLorenz_of_twoPt`, and
`Slab24EllLorenz.slab24_smoothLorenz_of_twoPt`, leaving ONLY `Slab24FourierCutHyp` and
Track F2's Stage-2 anchor(s) `.r06725`, `.r0676`.

ZERO `sorry`, ZERO `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

namespace YuQ9.Interior

open YuQ9.Interior.EllAnchor

/-- **Full Interior `Slab24` (`ρ ∈ [669 / 1000, 169 / 250]`)**, parametric strictly on `Slab24FourierCutHyp`
and Track F2's Stage-2 anchor(s). -/
theorem slab24_strict_of_twoPt
    (hFCut : Slab24FourierCutHyp)
    (hTP_r06725 : EllAnchorTwoPtHyp .r06725)
    (hTP_r0676 : EllAnchorTwoPtHyp .r0676) :
    SlabStrict (669 / 1000) (169 / 250) :=
  slab24_strict hFCut
    (slab24_stdLorenz_of_twoPt hTP_r06725 hTP_r0676)
    (slab24_smoothLorenz_of_twoPt hTP_r06725 hTP_r0676)

end YuQ9.Interior
