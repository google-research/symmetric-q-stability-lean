/-
Copyright 2026 Google LLC
SPDX-License-Identifier: Apache-2.0
-/
import YuQ9.Interior.Slab24LorenzDischarged
import YuQ9.Interior.Fourier.Slab24
import YuQ9.Ell.TwoPtFast.R06725.EllR06725TwoPt
import YuQ9.Ell.TwoPtFast.R0676.EllR0676TwoPt

/-!
# `YuQ9.Interior.Slab24Uncond`: 100% Unconditional End-to-End Interior `Slab24` (`ρ ∈ [669 / 1000, 169 / 250]`)

Zero-hypothesis end-to-end proof of `SlabStrict (669 / 1000) (169 / 250)` combining:
- `YuQ9.Interior.Slab24LorenzDischarged.slab24_strict_of_twoPt`,
- `YuQ9.Interior.Fourier.slab24FourierCutHyp_uncond`,
- `YuQ9.Ell.EllR06725_twoPointValid`, `YuQ9.Ell.EllR0676_twoPointValid`.

ZERO hypotheses, ZERO `sorry`, ZERO `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

namespace YuQ9.Interior

/-- **100% Unconditional Interior `Slab24` (`ρ ∈ [669 / 1000, 169 / 250]`)**:
strict `< F₉(ρ)` on `InInteriorD` with ZERO remaining hypotheses. -/
theorem slab24_strict_uncond : SlabStrict (669 / 1000) (169 / 250) :=
  slab24_strict_of_twoPt
    YuQ9.Interior.Fourier.slab24FourierCutHyp_uncond
    YuQ9.Ell.EllR06725_twoPointValid
    YuQ9.Ell.EllR0676_twoPointValid

end YuQ9.Interior
