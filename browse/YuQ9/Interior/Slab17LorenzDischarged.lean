/-
Copyright 2026 Google LLC
SPDX-License-Identifier: Apache-2.0
-/
import YuQ9.Interior.Slab17Bridge
import YuQ9.Interior.Slab17StdLorenz

/-!
# `YuQ9.Interior.Slab17LorenzDischarged`: Full Interior `Slab17` (`ρ ∈ [153 / 250, 31 / 50]`) with 100% Lorenz Discharged

Composes `Slab17Bridge.slab17_strict`, `Slab17StdLorenz.slab17_stdLorenz_of_twoPt`, and
`Slab17EllLorenz.slab17_smoothLorenz_of_twoPt`, leaving ONLY `Slab17FourierCutHyp` and
Track F2's Stage-2 anchor(s) `.r06160`, `.r0620`.

ZERO `sorry`, ZERO `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

namespace YuQ9.Interior

open YuQ9.Interior.EllAnchor

/-- **Full Interior `Slab17` (`ρ ∈ [153 / 250, 31 / 50]`)**, parametric strictly on `Slab17FourierCutHyp`
and Track F2's Stage-2 anchor(s). -/
theorem slab17_strict_of_twoPt
    (hFCut : Slab17FourierCutHyp)
    (hTP_r06160 : EllAnchorTwoPtHyp .r06160)
    (hTP_r0620 : EllAnchorTwoPtHyp .r0620) :
    SlabStrict (153 / 250) (31 / 50) :=
  slab17_strict hFCut
    (slab17_stdLorenz_of_twoPt hTP_r06160 hTP_r0620)
    (slab17_smoothLorenz_of_twoPt hTP_r06160 hTP_r0620)

end YuQ9.Interior
