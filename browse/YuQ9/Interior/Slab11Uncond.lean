/-
Copyright 2026 Google LLC
SPDX-License-Identifier: Apache-2.0
-/
import YuQ9.Interior.Slab11LorenzDischarged
import YuQ9.Interior.Fourier.Slab11
import YuQ9.Ell.TwoPtFast.R0572.EllR0572TwoPt

/-!
# `YuQ9.Interior.Slab11Uncond`: 100% Unconditional End-to-End Interior `Slab11` (`ρ ∈ [141 / 250, 143 / 250]`)

Zero-hypothesis end-to-end proof of `SlabStrict (141 / 250) (143 / 250)` combining:
- `YuQ9.Interior.Slab11LorenzDischarged.slab11_strict_of_twoPt`,
- `YuQ9.Interior.Fourier.slab11FourierCutHyp_uncond`,
- `YuQ9.Ell.EllR0572_twoPointValid`.

ZERO hypotheses, ZERO `sorry`, ZERO `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

namespace YuQ9.Interior

/-- **100% Unconditional Interior `Slab11` (`ρ ∈ [141 / 250, 143 / 250]`)**:
strict `< F₉(ρ)` on `InInteriorD` with ZERO remaining hypotheses. -/
theorem slab11_strict_uncond : SlabStrict (141 / 250) (143 / 250) :=
  slab11_strict_of_twoPt
    YuQ9.Interior.Fourier.slab11FourierCutHyp_uncond
    YuQ9.Ell.EllR0572_twoPointValid

end YuQ9.Interior
