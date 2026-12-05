/-
Copyright 2026 Google LLC
SPDX-License-Identifier: Apache-2.0
-/
import YuQ9.Interior.Slab28LorenzDischarged
import YuQ9.Interior.Fourier.Slab28
import YuQ9.Ell.TwoPtFast.R07165.EllR07165TwoPt
import YuQ9.Ell.TwoPtFast.R0723.EllR0723TwoPt

/-!
# `YuQ9.Interior.Slab28Uncond`: 100% Unconditional End-to-End Interior `Slab28` (`ρ ∈ [71 / 100, 723 / 1000]`)

Zero-hypothesis end-to-end proof of `SlabStrict (71 / 100) (723 / 1000)` combining:
- `YuQ9.Interior.Slab28LorenzDischarged.slab28_strict_of_twoPt`,
- `YuQ9.Interior.Fourier.slab28FourierCutHyp_uncond`,
- `YuQ9.Ell.EllR07165_twoPointValid`, `YuQ9.Ell.EllR0723_twoPointValid`.

ZERO hypotheses, ZERO `sorry`, ZERO `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

namespace YuQ9.Interior

/-- **100% Unconditional Interior `Slab28` (`ρ ∈ [71 / 100, 723 / 1000]`)**:
strict `< F₉(ρ)` on `InInteriorD` with ZERO remaining hypotheses. -/
theorem slab28_strict_uncond : SlabStrict (71 / 100) (723 / 1000) :=
  slab28_strict_of_twoPt
    YuQ9.Interior.Fourier.slab28FourierCutHyp_uncond
    YuQ9.Ell.EllR07165_twoPointValid
    YuQ9.Ell.EllR0723_twoPointValid

end YuQ9.Interior
