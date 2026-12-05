/-
Copyright 2026 Google LLC
SPDX-License-Identifier: Apache-2.0
-/
import YuQ9.Interior.Slab12LorenzDischarged
import YuQ9.Interior.Fourier.Slab12
import YuQ9.Ell.TwoPtFast.R05760.EllR05760TwoPt
import YuQ9.Ell.TwoPtFast.R0580.EllR0580TwoPt

/-!
# `YuQ9.Interior.Slab12Uncond`: 100% Unconditional End-to-End Interior `Slab12` (`ρ ∈ [143 / 250, 29 / 50]`)

Zero-hypothesis end-to-end proof of `SlabStrict (143 / 250) (29 / 50)` combining:
- `YuQ9.Interior.Slab12LorenzDischarged.slab12_strict_of_twoPt`,
- `YuQ9.Interior.Fourier.slab12FourierCutHyp_uncond`,
- `YuQ9.Ell.EllR05760_twoPointValid`, `YuQ9.Ell.EllR0580_twoPointValid`.

ZERO hypotheses, ZERO `sorry`, ZERO `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

namespace YuQ9.Interior

/-- **100% Unconditional Interior `Slab12` (`ρ ∈ [143 / 250, 29 / 50]`)**:
strict `< F₉(ρ)` on `InInteriorD` with ZERO remaining hypotheses. -/
theorem slab12_strict_uncond : SlabStrict (143 / 250) (29 / 50) :=
  slab12_strict_of_twoPt
    YuQ9.Interior.Fourier.slab12FourierCutHyp_uncond
    YuQ9.Ell.EllR05760_twoPointValid
    YuQ9.Ell.EllR0580_twoPointValid

end YuQ9.Interior
