/-
Copyright 2026 Google LLC
SPDX-License-Identifier: Apache-2.0
-/
import YuQ9.Interior.Slab31Bridge
import YuQ9.Interior.Slab31StdLorenz

/-!
# `YuQ9.Interior.Slab31LorenzDischarged`: Full Interior `Slab31` (`ρ ∈ [189 / 250, 389 / 500]`) with 100% Lorenz Discharged

Composes `Slab31Bridge.slab31_strict`, `Slab31StdLorenz.slab31_stdLorenz_of_twoPt`, and
`Slab31EllLorenz.slab31_smoothLorenz_of_twoPt`, leaving ONLY `Slab31FourierCutHyp` and
Track F2's Stage-2 anchor(s) `.r0778`.

ZERO `sorry`, ZERO `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

namespace YuQ9.Interior

open YuQ9.Interior.EllAnchor

/-- **Full Interior `Slab31` (`ρ ∈ [189 / 250, 389 / 500]`)**, parametric strictly on `Slab31FourierCutHyp`
and Track F2's Stage-2 anchor(s). -/
theorem slab31_strict_of_twoPt
    (hFCut : Slab31FourierCutHyp)
    (hTP_r0778 : EllAnchorTwoPtHyp .r0778) :
    SlabStrict (189 / 250) (389 / 500) :=
  slab31_strict hFCut
    (slab31_stdLorenz_of_twoPt hTP_r0778)
    (slab31_smoothLorenz_of_twoPt hTP_r0778)

end YuQ9.Interior
