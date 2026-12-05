/-
Copyright 2026 Google LLC
SPDX-License-Identifier: Apache-2.0
-/
import YuQ9.Interior.Slab26LorenzDischarged
import YuQ9.Interior.Fourier.Slab26
import YuQ9.Ell.TwoPtFast.R06925.EllR06925TwoPt
import YuQ9.Ell.TwoPtFast.R0698.EllR0698TwoPt

/-!
# `YuQ9.Interior.Slab26Uncond`: 100% Unconditional End-to-End Interior `Slab26` (`ρ ∈ [687 / 1000, 349 / 500]`)

Zero-hypothesis end-to-end proof of `SlabStrict (687 / 1000) (349 / 500)` combining:
- `YuQ9.Interior.Slab26LorenzDischarged.slab26_strict_of_twoPt`,
- `YuQ9.Interior.Fourier.slab26FourierCutHyp_uncond`,
- `YuQ9.Ell.EllR06925_twoPointValid`, `YuQ9.Ell.EllR0698_twoPointValid`.

ZERO hypotheses, ZERO `sorry`, ZERO `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

namespace YuQ9.Interior

/-- **100% Unconditional Interior `Slab26` (`ρ ∈ [687 / 1000, 349 / 500]`)**:
strict `< F₉(ρ)` on `InInteriorD` with ZERO remaining hypotheses. -/
theorem slab26_strict_uncond : SlabStrict (687 / 1000) (349 / 500) :=
  slab26_strict_of_twoPt
    YuQ9.Interior.Fourier.slab26FourierCutHyp_uncond
    YuQ9.Ell.EllR06925_twoPointValid
    YuQ9.Ell.EllR0698_twoPointValid

end YuQ9.Interior
