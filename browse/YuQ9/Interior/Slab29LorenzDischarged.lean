/-
Copyright 2026 Google LLC
SPDX-License-Identifier: Apache-2.0
-/
import YuQ9.Interior.Slab29Bridge
import YuQ9.Interior.Slab29StdLorenz

/-!
# `YuQ9.Interior.Slab29LorenzDischarged`: Full Interior `Slab29` (`ρ ∈ [723 / 1000, 369 / 500]`) with 100% Lorenz Discharged

Composes `Slab29Bridge.slab29_strict`, `Slab29StdLorenz.slab29_stdLorenz_of_twoPt`, and
`Slab29EllLorenz.slab29_smoothLorenz_of_twoPt`, leaving ONLY `Slab29FourierCutHyp` and
Track F2's Stage-2 anchor(s) `.r07305`, `.r0738`.

ZERO `sorry`, ZERO `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

namespace YuQ9.Interior

open YuQ9.Interior.EllAnchor

/-- **Full Interior `Slab29` (`ρ ∈ [723 / 1000, 369 / 500]`)**, parametric strictly on `Slab29FourierCutHyp`
and Track F2's Stage-2 anchor(s). -/
theorem slab29_strict_of_twoPt
    (hFCut : Slab29FourierCutHyp)
    (hTP_r07305 : EllAnchorTwoPtHyp .r07305)
    (hTP_r0738 : EllAnchorTwoPtHyp .r0738) :
    SlabStrict (723 / 1000) (369 / 500) :=
  slab29_strict hFCut
    (slab29_stdLorenz_of_twoPt hTP_r07305 hTP_r0738)
    (slab29_smoothLorenz_of_twoPt hTP_r07305 hTP_r0738)

end YuQ9.Interior
