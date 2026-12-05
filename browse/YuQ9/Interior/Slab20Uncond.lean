/-
Copyright 2026 Google LLC
SPDX-License-Identifier: Apache-2.0
-/
import YuQ9.Interior.Slab20LorenzDischarged
import YuQ9.Interior.Fourier.Slab20
import YuQ9.Ell.TwoPtFast.R06410.EllR06410TwoPt
import YuQ9.Ell.TwoPtFast.R0645.EllR0645TwoPt

/-!
# `YuQ9.Interior.Slab20Uncond`: 100% Unconditional End-to-End Interior `Slab20` (`ρ ∈ [637/1000, 129/200]`)

Zero-hypothesis end-to-end proof of `SlabStrict (637 / 1000) (129 / 200)` combining:
- `YuQ9.Interior.Slab20LorenzDischarged.slab20_strict_of_twoPt` (`18,202` leaves, `17,570` Lorenz cuts),
- `YuQ9.Interior.Fourier.slab20FourierCutHyp_uncond` (`3,084` unique Fourier cuts unconditionally discharged),
- `YuQ9.Ell.EllR06410_twoPointValid` and `YuQ9.Ell.EllR0645_twoPointValid` (full 4D `Ball48` Stage-2 anchors unconditionally discharged).

ZERO hypotheses, ZERO `sorry`, ZERO `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

namespace YuQ9.Interior

/-- **100% Unconditional Interior `Slab20` (`ρ ∈ [637/1000, 129/200]`)**:
strict `< F₉(ρ)` on `InInteriorD` with ZERO remaining hypotheses. -/
theorem slab20_strict_uncond : SlabStrict (637 / 1000) (129 / 200) :=
  slab20_strict_of_twoPt
    YuQ9.Interior.Fourier.slab20FourierCutHyp_uncond
    YuQ9.Ell.EllR06410_twoPointValid
    YuQ9.Ell.EllR0645_twoPointValid

end YuQ9.Interior
