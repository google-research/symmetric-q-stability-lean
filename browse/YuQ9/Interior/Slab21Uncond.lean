/-
Copyright 2026 Google LLC
SPDX-License-Identifier: Apache-2.0
-/
import YuQ9.Interior.Slab21LorenzDischarged
import YuQ9.Interior.Fourier.Slab21
import YuQ9.Ell.TwoPtFast.R06490.EllR06490TwoPt
import YuQ9.Ell.TwoPtFast.R0653.EllR0653TwoPt

/-!
# `YuQ9.Interior.Slab21Uncond`: 100% Unconditional End-to-End Interior `Slab21` (`ρ ∈ [129 / 200, 653 / 1000]`)

Zero-hypothesis end-to-end proof of `SlabStrict (129 / 200) (653 / 1000)` combining:
- `YuQ9.Interior.Slab21LorenzDischarged.slab21_strict_of_twoPt`,
- `YuQ9.Interior.Fourier.slab21FourierCutHyp_uncond`,
- `YuQ9.Ell.EllR06490_twoPointValid`, `YuQ9.Ell.EllR0653_twoPointValid`.

ZERO hypotheses, ZERO `sorry`, ZERO `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

namespace YuQ9.Interior

/-- **100% Unconditional Interior `Slab21` (`ρ ∈ [129 / 200, 653 / 1000]`)**:
strict `< F₉(ρ)` on `InInteriorD` with ZERO remaining hypotheses. -/
theorem slab21_strict_uncond : SlabStrict (129 / 200) (653 / 1000) :=
  slab21_strict_of_twoPt
    YuQ9.Interior.Fourier.slab21FourierCutHyp_uncond
    YuQ9.Ell.EllR06490_twoPointValid
    YuQ9.Ell.EllR0653_twoPointValid

end YuQ9.Interior
