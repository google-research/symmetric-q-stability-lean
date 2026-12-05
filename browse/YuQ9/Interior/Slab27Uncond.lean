/-
Copyright 2026 Google LLC
SPDX-License-Identifier: Apache-2.0
-/
import YuQ9.Interior.Slab27LorenzDischarged
import YuQ9.Interior.Fourier.Slab27
import YuQ9.Ell.TwoPtFast.R07040.EllR07040TwoPt
import YuQ9.Ell.TwoPtFast.R0710.EllR0710TwoPt

/-!
# `YuQ9.Interior.Slab27Uncond`: 100% Unconditional End-to-End Interior `Slab27` (`ρ ∈ [349 / 500, 71 / 100]`)

Zero-hypothesis end-to-end proof of `SlabStrict (349 / 500) (71 / 100)` combining:
- `YuQ9.Interior.Slab27LorenzDischarged.slab27_strict_of_twoPt`,
- `YuQ9.Interior.Fourier.slab27FourierCutHyp_uncond`,
- `YuQ9.Ell.EllR07040_twoPointValid`, `YuQ9.Ell.EllR0710_twoPointValid`.

ZERO hypotheses, ZERO `sorry`, ZERO `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

namespace YuQ9.Interior

/-- **100% Unconditional Interior `Slab27` (`ρ ∈ [349 / 500, 71 / 100]`)**:
strict `< F₉(ρ)` on `InInteriorD` with ZERO remaining hypotheses. -/
theorem slab27_strict_uncond : SlabStrict (349 / 500) (71 / 100) :=
  slab27_strict_of_twoPt
    YuQ9.Interior.Fourier.slab27FourierCutHyp_uncond
    YuQ9.Ell.EllR07040_twoPointValid
    YuQ9.Ell.EllR0710_twoPointValid

end YuQ9.Interior
