/-
Copyright 2026 Google LLC
SPDX-License-Identifier: Apache-2.0
-/
import YuQ9.Interior.Slab19LorenzDischarged
import YuQ9.Interior.Fourier.Slab19
import YuQ9.Ell.TwoPtFast.R06330.EllR06330TwoPt
import YuQ9.Ell.TwoPtFast.R0637.EllR0637TwoPt

/-!
# `YuQ9.Interior.Slab19Uncond`: 100% Unconditional End-to-End Interior `Slab19` (`ρ ∈ [629/1000, 637/1000]`)

Zero-hypothesis end-to-end proof of `SlabStrict (629 / 1000) (637 / 1000)` combining:
- `YuQ9.Interior.Slab19LorenzDischarged.slab19_strict_of_twoPt` (`9,177` leaves, `8,619` Lorenz cuts),
- `YuQ9.Interior.Fourier.slab19FourierCutHyp_uncond` (`1,507` unique Fourier cuts unconditionally discharged),
- `YuQ9.Ell.EllR06330_twoPointValid` and `YuQ9.Ell.EllR0637_twoPointValid` (full 4D `Ball48` Stage-2 anchors unconditionally discharged).

ZERO hypotheses, ZERO `sorry`, ZERO `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

namespace YuQ9.Interior

/-- **100% Unconditional Interior `Slab19` (`ρ ∈ [629/1000, 637/1000]`)**:
strict `< F₉(ρ)` on `InInteriorD` with ZERO remaining hypotheses. -/
theorem slab19_strict_uncond : SlabStrict (629 / 1000) (637 / 1000) :=
  slab19_strict_of_twoPt
    YuQ9.Interior.Fourier.slab19FourierCutHyp_uncond
    YuQ9.Ell.EllR06330_twoPointValid
    YuQ9.Ell.EllR0637_twoPointValid

end YuQ9.Interior
