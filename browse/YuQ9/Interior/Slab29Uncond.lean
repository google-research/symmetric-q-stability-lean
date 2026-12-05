/-
Copyright 2026 Google LLC
SPDX-License-Identifier: Apache-2.0
-/
import YuQ9.Interior.Slab29LorenzDischarged
import YuQ9.Interior.Fourier.Slab29
import YuQ9.Ell.TwoPtFast.R07305.EllR07305TwoPt
import YuQ9.Ell.TwoPtFast.R0738.EllR0738TwoPt

/-!
# `YuQ9.Interior.Slab29Uncond`: 100% Unconditional End-to-End Interior `Slab29` (`ρ ∈ [723 / 1000, 369 / 500]`)

Zero-hypothesis end-to-end proof of `SlabStrict (723 / 1000) (369 / 500)` combining:
- `YuQ9.Interior.Slab29LorenzDischarged.slab29_strict_of_twoPt`,
- `YuQ9.Interior.Fourier.slab29FourierCutHyp_uncond`,
- `YuQ9.Ell.EllR07305_twoPointValid`, `YuQ9.Ell.EllR0738_twoPointValid`.

ZERO hypotheses, ZERO `sorry`, ZERO `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

namespace YuQ9.Interior

/-- **100% Unconditional Interior `Slab29` (`ρ ∈ [723 / 1000, 369 / 500]`)**:
strict `< F₉(ρ)` on `InInteriorD` with ZERO remaining hypotheses. -/
theorem slab29_strict_uncond : SlabStrict (723 / 1000) (369 / 500) :=
  slab29_strict_of_twoPt
    YuQ9.Interior.Fourier.slab29FourierCutHyp_uncond
    YuQ9.Ell.EllR07305_twoPointValid
    YuQ9.Ell.EllR0738_twoPointValid

end YuQ9.Interior
