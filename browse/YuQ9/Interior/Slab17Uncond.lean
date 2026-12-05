/-
Copyright 2026 Google LLC
SPDX-License-Identifier: Apache-2.0
-/
import YuQ9.Interior.Slab17LorenzDischarged
import YuQ9.Interior.Fourier.Slab17
import YuQ9.Ell.TwoPtFast.R06160.EllR06160TwoPt
import YuQ9.Ell.TwoPtFast.R0620.EllR0620TwoPt

/-!
# `YuQ9.Interior.Slab17Uncond`: 100% Unconditional End-to-End Interior `Slab17` (`ρ ∈ [153 / 250, 31 / 50]`)

Zero-hypothesis end-to-end proof of `SlabStrict (153 / 250) (31 / 50)` combining:
- `YuQ9.Interior.Slab17LorenzDischarged.slab17_strict_of_twoPt`,
- `YuQ9.Interior.Fourier.slab17FourierCutHyp_uncond`,
- `YuQ9.Ell.EllR06160_twoPointValid`, `YuQ9.Ell.EllR0620_twoPointValid`.

ZERO hypotheses, ZERO `sorry`, ZERO `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

namespace YuQ9.Interior

/-- **100% Unconditional Interior `Slab17` (`ρ ∈ [153 / 250, 31 / 50]`)**:
strict `< F₉(ρ)` on `InInteriorD` with ZERO remaining hypotheses. -/
theorem slab17_strict_uncond : SlabStrict (153 / 250) (31 / 50) :=
  slab17_strict_of_twoPt
    YuQ9.Interior.Fourier.slab17FourierCutHyp_uncond
    YuQ9.Ell.EllR06160_twoPointValid
    YuQ9.Ell.EllR0620_twoPointValid

end YuQ9.Interior
