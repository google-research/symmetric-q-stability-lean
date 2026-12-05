/-
Copyright 2026 Google LLC
SPDX-License-Identifier: Apache-2.0
-/
import YuQ9.Interior.Slab26Bridge
import YuQ9.Interior.Slab26StdLorenz

/-!
# `YuQ9.Interior.Slab26LorenzDischarged`: Full Interior `Slab26` (`ρ ∈ [687 / 1000, 349 / 500]`) with 100% Lorenz Discharged

Composes `Slab26Bridge.slab26_strict`, `Slab26StdLorenz.slab26_stdLorenz_of_twoPt`, and
`Slab26EllLorenz.slab26_smoothLorenz_of_twoPt`, leaving ONLY `Slab26FourierCutHyp` and
Track F2's Stage-2 anchor(s) `.r06925`, `.r0698`.

ZERO `sorry`, ZERO `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

namespace YuQ9.Interior

open YuQ9.Interior.EllAnchor

/-- **Full Interior `Slab26` (`ρ ∈ [687 / 1000, 349 / 500]`)**, parametric strictly on `Slab26FourierCutHyp`
and Track F2's Stage-2 anchor(s). -/
theorem slab26_strict_of_twoPt
    (hFCut : Slab26FourierCutHyp)
    (hTP_r06925 : EllAnchorTwoPtHyp .r06925)
    (hTP_r0698 : EllAnchorTwoPtHyp .r0698) :
    SlabStrict (687 / 1000) (349 / 500) :=
  slab26_strict hFCut
    (slab26_stdLorenz_of_twoPt hTP_r06925 hTP_r0698)
    (slab26_smoothLorenz_of_twoPt hTP_r06925 hTP_r0698)

end YuQ9.Interior
