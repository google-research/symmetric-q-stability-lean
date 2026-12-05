/-
Copyright 2026 Google LLC
SPDX-License-Identifier: Apache-2.0
-/
import YuQ9.Interior.Slab28Bridge
import YuQ9.Interior.Slab28StdLorenz

/-!
# `YuQ9.Interior.Slab28LorenzDischarged`: Full Interior `Slab28` (`ρ ∈ [71 / 100, 723 / 1000]`) with 100% Lorenz Discharged

Composes `Slab28Bridge.slab28_strict`, `Slab28StdLorenz.slab28_stdLorenz_of_twoPt`, and
`Slab28EllLorenz.slab28_smoothLorenz_of_twoPt`, leaving ONLY `Slab28FourierCutHyp` and
Track F2's Stage-2 anchor(s) `.r07165`, `.r0723`.

ZERO `sorry`, ZERO `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

namespace YuQ9.Interior

open YuQ9.Interior.EllAnchor

/-- **Full Interior `Slab28` (`ρ ∈ [71 / 100, 723 / 1000]`)**, parametric strictly on `Slab28FourierCutHyp`
and Track F2's Stage-2 anchor(s). -/
theorem slab28_strict_of_twoPt
    (hFCut : Slab28FourierCutHyp)
    (hTP_r07165 : EllAnchorTwoPtHyp .r07165)
    (hTP_r0723 : EllAnchorTwoPtHyp .r0723) :
    SlabStrict (71 / 100) (723 / 1000) :=
  slab28_strict hFCut
    (slab28_stdLorenz_of_twoPt hTP_r07165 hTP_r0723)
    (slab28_smoothLorenz_of_twoPt hTP_r07165 hTP_r0723)

end YuQ9.Interior
