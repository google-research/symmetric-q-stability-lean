/-
Copyright 2026 Google LLC
SPDX-License-Identifier: Apache-2.0
-/
import YuQ9.Interior.Slab11Bridge
import YuQ9.Interior.Slab11StdLorenz

/-!
# `YuQ9.Interior.Slab11LorenzDischarged`: Full Interior `Slab11` (`ρ ∈ [141 / 250, 143 / 250]`) with 100% Lorenz Discharged

Composes `Slab11Bridge.slab11_strict`, `Slab11StdLorenz.slab11_stdLorenz_of_twoPt`, and
`Slab11EllLorenz.slab11_smoothLorenz_of_twoPt`, leaving ONLY `Slab11FourierCutHyp` and
Track F2's Stage-2 anchor(s) `.r0572`.

ZERO `sorry`, ZERO `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

namespace YuQ9.Interior

open YuQ9.Interior.EllAnchor

/-- **Full Interior `Slab11` (`ρ ∈ [141 / 250, 143 / 250]`)**, parametric strictly on `Slab11FourierCutHyp`
and Track F2's Stage-2 anchor(s). -/
theorem slab11_strict_of_twoPt
    (hFCut : Slab11FourierCutHyp)
    (hTP_r0572 : EllAnchorTwoPtHyp .r0572) :
    SlabStrict (141 / 250) (143 / 250) :=
  slab11_strict hFCut
    (slab11_stdLorenz_of_twoPt hTP_r0572)
    (slab11_smoothLorenz_of_twoPt hTP_r0572)

end YuQ9.Interior
