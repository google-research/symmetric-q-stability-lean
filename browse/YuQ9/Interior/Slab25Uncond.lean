/-
Copyright 2026 Google LLC
SPDX-License-Identifier: Apache-2.0
-/
import YuQ9.Interior.Slab25LorenzDischarged
import YuQ9.Interior.Fourier.Slab25
import YuQ9.Ell.TwoPtFast.R06815.EllR06815TwoPt
import YuQ9.Ell.TwoPtFast.R0687.EllR0687TwoPt

/-!
# `YuQ9.Interior.Slab25Uncond`: 100% Unconditional End-to-End Interior `Slab25` (`ρ ∈ [169 / 250, 687 / 1000]`)

Zero-hypothesis end-to-end proof of `SlabStrict (169 / 250) (687 / 1000)` combining:
- `YuQ9.Interior.Slab25LorenzDischarged.slab25_strict_of_twoPt`,
- `YuQ9.Interior.Fourier.slab25FourierCutHyp_uncond`,
- `YuQ9.Ell.EllR06815_twoPointValid`, `YuQ9.Ell.EllR0687_twoPointValid`.

ZERO hypotheses, ZERO `sorry`, ZERO `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

namespace YuQ9.Interior

/-- **100% Unconditional Interior `Slab25` (`ρ ∈ [169 / 250, 687 / 1000]`)**:
strict `< F₉(ρ)` on `InInteriorD` with ZERO remaining hypotheses. -/
theorem slab25_strict_uncond : SlabStrict (169 / 250) (687 / 1000) :=
  slab25_strict_of_twoPt
    YuQ9.Interior.Fourier.slab25FourierCutHyp_uncond
    YuQ9.Ell.EllR06815_twoPointValid
    YuQ9.Ell.EllR0687_twoPointValid

end YuQ9.Interior
