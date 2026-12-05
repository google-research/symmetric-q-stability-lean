/-
Copyright 2026 Google LLC
SPDX-License-Identifier: Apache-2.0
-/
import YuQ9.Interior.Slab18LorenzDischarged
import YuQ9.Interior.Fourier.Slab18
import YuQ9.Ell.TwoPtFast.R06245.EllR06245TwoPt
import YuQ9.Ell.TwoPtFast.R0629.EllR0629TwoPt

/-!
# `YuQ9.Interior.Slab18Uncond`: 100% Unconditional End-to-End Interior `Slab18` (`ρ ∈ [31/50, 629/1000]`)

Zero-hypothesis end-to-end proof of `SlabStrict (31 / 50) (629 / 1000)` combining:
- `YuQ9.Interior.Slab18LorenzDischarged.slab18_strict_of_twoPt`,
- `YuQ9.Interior.Fourier.slab18FourierCutHyp_uncond`,
- `YuQ9.Ell.EllR06245_twoPointValid`, `YuQ9.Ell.EllR0629_twoPointValid`.

ZERO hypotheses, ZERO `sorry`, ZERO `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

namespace YuQ9.Interior

/-- **100% Unconditional Interior `Slab18` (`ρ ∈ [31/50, 629/1000]`)**:
strict `< F₉(ρ)` on `InInteriorD` with ZERO remaining hypotheses. -/
theorem slab18_strict_uncond : SlabStrict (31 / 50) (629 / 1000) :=
  slab18_strict_of_twoPt
    YuQ9.Interior.Fourier.slab18FourierCutHyp_uncond
    YuQ9.Ell.EllR06245_twoPointValid
    YuQ9.Ell.EllR0629_twoPointValid

end YuQ9.Interior
