/-
Copyright 2026 Google LLC
SPDX-License-Identifier: Apache-2.0
-/
import YuQ9.Interior.Slab13LorenzDischarged
import YuQ9.Interior.Fourier.Slab13
import YuQ9.Ell.TwoPtFast.R05840.EllR05840TwoPt
import YuQ9.Ell.TwoPtFast.R0588.EllR0588TwoPt

/-!
# `YuQ9.Interior.Slab13Uncond`: 100% Unconditional End-to-End Interior `Slab13` (`ρ ∈ [29 / 50, 147 / 250]`)

Zero-hypothesis end-to-end proof of `SlabStrict (29 / 50) (147 / 250)` combining:
- `YuQ9.Interior.Slab13LorenzDischarged.slab13_strict_of_twoPt`,
- `YuQ9.Interior.Fourier.slab13FourierCutHyp_uncond`,
- `YuQ9.Ell.EllR05840_twoPointValid`, `YuQ9.Ell.EllR0588_twoPointValid`.

ZERO hypotheses, ZERO `sorry`, ZERO `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

namespace YuQ9.Interior

/-- **100% Unconditional Interior `Slab13` (`ρ ∈ [29 / 50, 147 / 250]`)**:
strict `< F₉(ρ)` on `InInteriorD` with ZERO remaining hypotheses. -/
theorem slab13_strict_uncond : SlabStrict (29 / 50) (147 / 250) :=
  slab13_strict_of_twoPt
    YuQ9.Interior.Fourier.slab13FourierCutHyp_uncond
    YuQ9.Ell.EllR05840_twoPointValid
    YuQ9.Ell.EllR0588_twoPointValid

end YuQ9.Interior
