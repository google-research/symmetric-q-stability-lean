/-
Copyright 2026 Google LLC
SPDX-License-Identifier: Apache-2.0
-/
import YuQ9.Interior.Slab16LorenzDischarged
import YuQ9.Interior.Fourier.Slab16
import YuQ9.Ell.TwoPtFast.R06080.EllR06080TwoPt
import YuQ9.Ell.TwoPtFast.R0612.EllR0612TwoPt

/-!
# `YuQ9.Interior.Slab16Uncond`: 100% Unconditional End-to-End Interior `Slab16` (`ρ ∈ [151 / 250, 153 / 250]`)

Zero-hypothesis end-to-end proof of `SlabStrict (151 / 250) (153 / 250)` combining:
- `YuQ9.Interior.Slab16LorenzDischarged.slab16_strict_of_twoPt`,
- `YuQ9.Interior.Fourier.slab16FourierCutHyp_uncond`,
- `YuQ9.Ell.EllR06080_twoPointValid`, `YuQ9.Ell.EllR0612_twoPointValid`.

ZERO hypotheses, ZERO `sorry`, ZERO `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

namespace YuQ9.Interior

/-- **100% Unconditional Interior `Slab16` (`ρ ∈ [151 / 250, 153 / 250]`)**:
strict `< F₉(ρ)` on `InInteriorD` with ZERO remaining hypotheses. -/
theorem slab16_strict_uncond : SlabStrict (151 / 250) (153 / 250) :=
  slab16_strict_of_twoPt
    YuQ9.Interior.Fourier.slab16FourierCutHyp_uncond
    YuQ9.Ell.EllR06080_twoPointValid
    YuQ9.Ell.EllR0612_twoPointValid

end YuQ9.Interior
