/-
Copyright 2026 Google LLC
SPDX-License-Identifier: Apache-2.0
-/
import YuQ9.Interior.Slab14LorenzDischarged
import YuQ9.Interior.Fourier.Slab14
import YuQ9.Ell.TwoPtFast.R05920.EllR05920TwoPt
import YuQ9.Ell.TwoPtFast.R0596.EllR0596TwoPt

/-!
# `YuQ9.Interior.Slab14Uncond`: 100% Unconditional End-to-End Interior `Slab14` (`ρ ∈ [147 / 250, 149 / 250]`)

Zero-hypothesis end-to-end proof of `SlabStrict (147 / 250) (149 / 250)` combining:
- `YuQ9.Interior.Slab14LorenzDischarged.slab14_strict_of_twoPt`,
- `YuQ9.Interior.Fourier.slab14FourierCutHyp_uncond`,
- `YuQ9.Ell.EllR05920_twoPointValid`, `YuQ9.Ell.EllR0596_twoPointValid`.

ZERO hypotheses, ZERO `sorry`, ZERO `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

namespace YuQ9.Interior

/-- **100% Unconditional Interior `Slab14` (`ρ ∈ [147 / 250, 149 / 250]`)**:
strict `< F₉(ρ)` on `InInteriorD` with ZERO remaining hypotheses. -/
theorem slab14_strict_uncond : SlabStrict (147 / 250) (149 / 250) :=
  slab14_strict_of_twoPt
    YuQ9.Interior.Fourier.slab14FourierCutHyp_uncond
    YuQ9.Ell.EllR05920_twoPointValid
    YuQ9.Ell.EllR0596_twoPointValid

end YuQ9.Interior
