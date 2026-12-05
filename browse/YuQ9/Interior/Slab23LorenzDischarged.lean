/-
Copyright 2026 Google LLC
SPDX-License-Identifier: Apache-2.0
-/
import YuQ9.Interior.Slab23Bridge
import YuQ9.Interior.Slab23StdLorenz

/-!
# `YuQ9.Interior.Slab23LorenzDischarged`: Full Interior `Slab23` (`ρ ∈ [661 / 1000, 669 / 1000]`) with 100% Lorenz Discharged

Composes `Slab23Bridge.slab23_strict`, `Slab23StdLorenz.slab23_stdLorenz_of_twoPt`, and
`Slab23EllLorenz.slab23_smoothLorenz_of_twoPt`, leaving ONLY `Slab23FourierCutHyp` and
Track F2's Stage-2 anchor(s) `.r06650`, `.r0669`.

ZERO `sorry`, ZERO `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

namespace YuQ9.Interior

open YuQ9.Interior.EllAnchor

/-- **Full Interior `Slab23` (`ρ ∈ [661 / 1000, 669 / 1000]`)**, parametric strictly on `Slab23FourierCutHyp`
and Track F2's Stage-2 anchor(s). -/
theorem slab23_strict_of_twoPt
    (hFCut : Slab23FourierCutHyp)
    (hTP_r06650 : EllAnchorTwoPtHyp .r06650)
    (hTP_r0669 : EllAnchorTwoPtHyp .r0669) :
    SlabStrict (661 / 1000) (669 / 1000) :=
  slab23_strict hFCut
    (slab23_stdLorenz_of_twoPt hTP_r06650 hTP_r0669)
    (slab23_smoothLorenz_of_twoPt hTP_r06650 hTP_r0669)

end YuQ9.Interior
