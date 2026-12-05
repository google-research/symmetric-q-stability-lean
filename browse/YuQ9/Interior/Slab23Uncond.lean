/-
Copyright 2026 Google LLC
SPDX-License-Identifier: Apache-2.0
-/
import YuQ9.Interior.Slab23LorenzDischarged
import YuQ9.Interior.Fourier.Slab23
import YuQ9.Ell.TwoPtFast.R06650.EllR06650TwoPt
import YuQ9.Ell.TwoPtFast.R0669.EllR0669TwoPt

/-!
# `YuQ9.Interior.Slab23Uncond`: 100% Unconditional End-to-End Interior `Slab23` (`ρ ∈ [661 / 1000, 669 / 1000]`)

Zero-hypothesis end-to-end proof of `SlabStrict (661 / 1000) (669 / 1000)` combining:
- `YuQ9.Interior.Slab23LorenzDischarged.slab23_strict_of_twoPt`,
- `YuQ9.Interior.Fourier.slab23FourierCutHyp_uncond`,
- `YuQ9.Ell.EllR06650_twoPointValid`, `YuQ9.Ell.EllR0669_twoPointValid`.

ZERO hypotheses, ZERO `sorry`, ZERO `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

namespace YuQ9.Interior

/-- **100% Unconditional Interior `Slab23` (`ρ ∈ [661 / 1000, 669 / 1000]`)**:
strict `< F₉(ρ)` on `InInteriorD` with ZERO remaining hypotheses. -/
theorem slab23_strict_uncond : SlabStrict (661 / 1000) (669 / 1000) :=
  slab23_strict_of_twoPt
    YuQ9.Interior.Fourier.slab23FourierCutHyp_uncond
    YuQ9.Ell.EllR06650_twoPointValid
    YuQ9.Ell.EllR0669_twoPointValid

end YuQ9.Interior
