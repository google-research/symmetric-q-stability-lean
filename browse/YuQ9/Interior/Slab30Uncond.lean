/-
Copyright 2026 Google LLC
SPDX-License-Identifier: Apache-2.0
-/
import YuQ9.Interior.Slab30LorenzDischarged
import YuQ9.Interior.Fourier.Slab30
import YuQ9.Ell.TwoPtFast.R07470.EllR07470TwoPt
import YuQ9.Ell.TwoPtFast.R0756.EllR0756TwoPt

/-!
# `YuQ9.Interior.Slab30Uncond`: 100% Unconditional End-to-End Interior `Slab30` (`ρ ∈ [369 / 500, 189 / 250]`)

Zero-hypothesis end-to-end proof of `SlabStrict (369 / 500) (189 / 250)` combining:
- `YuQ9.Interior.Slab30LorenzDischarged.slab30_strict_of_twoPt`,
- `YuQ9.Interior.Fourier.slab30FourierCutHyp_uncond`,
- `YuQ9.Ell.EllR07470_twoPointValid`, `YuQ9.Ell.EllR0756_twoPointValid`.

ZERO hypotheses, ZERO `sorry`, ZERO `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

namespace YuQ9.Interior

/-- **100% Unconditional Interior `Slab30` (`ρ ∈ [369 / 500, 189 / 250]`)**:
strict `< F₉(ρ)` on `InInteriorD` with ZERO remaining hypotheses. -/
theorem slab30_strict_uncond : SlabStrict (369 / 500) (189 / 250) :=
  slab30_strict_of_twoPt
    YuQ9.Interior.Fourier.slab30FourierCutHyp_uncond
    YuQ9.Ell.EllR07470_twoPointValid
    YuQ9.Ell.EllR0756_twoPointValid

end YuQ9.Interior
