/-
Copyright 2026 Google LLC
SPDX-License-Identifier: Apache-2.0
-/
import YuQ9.Interior.Slab31LorenzDischarged
import YuQ9.Interior.Fourier.Slab31
import YuQ9.Ell.TwoPtFast.R0778.EllR0778TwoPt

/-!
# `YuQ9.Interior.Slab31Uncond`: 100% Unconditional End-to-End Interior `Slab31` (`ρ ∈ [189 / 250, 389 / 500]`)

Zero-hypothesis end-to-end proof of `SlabStrict (189 / 250) (389 / 500)` combining:
- `YuQ9.Interior.Slab31LorenzDischarged.slab31_strict_of_twoPt`,
- `YuQ9.Interior.Fourier.slab31FourierCutHyp_uncond`,
- `YuQ9.Ell.EllR0778_twoPointValid`.

ZERO hypotheses, ZERO `sorry`, ZERO `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

namespace YuQ9.Interior

/-- **100% Unconditional Interior `Slab31` (`ρ ∈ [189 / 250, 389 / 500]`)**:
strict `< F₉(ρ)` on `InInteriorD` with ZERO remaining hypotheses. -/
theorem slab31_strict_uncond : SlabStrict (189 / 250) (389 / 500) :=
  slab31_strict_of_twoPt
    YuQ9.Interior.Fourier.slab31FourierCutHyp_uncond
    YuQ9.Ell.EllR0778_twoPointValid

end YuQ9.Interior
