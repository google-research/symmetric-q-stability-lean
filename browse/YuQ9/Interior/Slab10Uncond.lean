/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/
import YuQ9.Interior.Slab10LorenzDischarged
import YuQ9.Interior.Fourier.Slab10
import YuQ9.Ell.TwoPtFast.R0564.EllR0564TwoPt

/-!
# `YuQ9.Interior.Slab10Uncond`: 100% Unconditional End-to-End Interior `Slab10` (`ρ ∈ [139/250, 141/250]`)

Zero-hypothesis end-to-end proof of `SlabStrict (139 / 250) (141 / 250)` combining:
- `YuQ9.Interior.Slab10LorenzDischarged.slab10_strict_of_twoPt` (`5,119` leaves, `4,616` Lorenz cuts),
- `YuQ9.Interior.Fourier.slab10FourierCutHyp_uncond` (`1,510` unique Fourier cuts unconditionally discharged),
- `YuQ9.Ell.EllR0564_twoPointValid` (full 4D `Ball48` Stage-2 anchor unconditionally discharged).

ZERO hypotheses, ZERO `sorry`, ZERO `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

namespace YuQ9.Interior

/-- **100% Unconditional Interior `Slab10` (`ρ ∈ [139/250, 141/250]`)**:
strict `< F₉(ρ)` on `InInteriorD` with ZERO remaining hypotheses. -/
theorem slab10_strict_uncond : SlabStrict (139 / 250) (141 / 250) :=
  slab10_strict_of_twoPt
    YuQ9.Interior.Fourier.slab10FourierCutHyp_uncond
    YuQ9.Ell.EllR0564_twoPointValid

end YuQ9.Interior
