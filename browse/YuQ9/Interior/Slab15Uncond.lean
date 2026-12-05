/-
Copyright 2026 Google LLC
SPDX-License-Identifier: Apache-2.0
-/
import YuQ9.Interior.Slab15LorenzDischarged
import YuQ9.Interior.Fourier.Slab15
import YuQ9.Ell.TwoPtFast.R06000.EllR06000TwoPt
import YuQ9.Ell.TwoPtFast.R0604.EllR0604TwoPt

/-!
# `YuQ9.Interior.Slab15Uncond`: 100% Unconditional End-to-End Interior `Slab15` (`ρ ∈ [149 / 250, 151 / 250]`)

Zero-hypothesis end-to-end proof of `SlabStrict (149 / 250) (151 / 250)` combining:
- `YuQ9.Interior.Slab15LorenzDischarged.slab15_strict_of_twoPt`,
- `YuQ9.Interior.Fourier.slab15FourierCutHyp_uncond`,
- `YuQ9.Ell.EllR06000_twoPointValid`, `YuQ9.Ell.EllR0604_twoPointValid`.

ZERO hypotheses, ZERO `sorry`, ZERO `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

namespace YuQ9.Interior

/-- **100% Unconditional Interior `Slab15` (`ρ ∈ [149 / 250, 151 / 250]`)**:
strict `< F₉(ρ)` on `InInteriorD` with ZERO remaining hypotheses. -/
theorem slab15_strict_uncond : SlabStrict (149 / 250) (151 / 250) :=
  slab15_strict_of_twoPt
    YuQ9.Interior.Fourier.slab15FourierCutHyp_uncond
    YuQ9.Ell.EllR06000_twoPointValid
    YuQ9.Ell.EllR0604_twoPointValid

end YuQ9.Interior
