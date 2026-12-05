/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/
import YuQ9.Interior.Slab06LorenzDischarged
import YuQ9.Interior.Fourier.Slab06
import YuQ9.Ell.TwoPtFast.R0530.EllR0530TwoPt

/-!
# `YuQ9.Interior.Slab06Uncond`: 100% Unconditional End-to-End Interior `Slab06` (`ρ ∈ [257/500, 53/100]`)

Zero-hypothesis end-to-end proof of `SlabStrict (257 / 500) (53 / 100)` combining:
- `YuQ9.Interior.Slab06LorenzDischarged.slab06_strict_of_twoPt` (`4,736` leaves, `4,042` Lorenz cuts),
- `YuQ9.Interior.Fourier.slab06FourierCutHyp_uncond` (all unique Fourier cuts unconditionally discharged),
- `YuQ9.Ell.EllR0530_twoPointValid` (full 4D `Ball48` Stage-2 anchor unconditionally discharged).

ZERO hypotheses, ZERO `sorry`, ZERO `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

namespace YuQ9.Interior

/-- **100% Unconditional Interior `Slab06` (`ρ ∈ [257/500, 53/100]`)**:
strict `< F₉(ρ)` on `InInteriorD` with ZERO remaining hypotheses. -/
theorem slab06_strict_uncond : SlabStrict (257 / 500) (53 / 100) :=
  slab06_strict_of_twoPt
    YuQ9.Interior.Fourier.slab06FourierCutHyp_uncond
    YuQ9.Ell.EllR0530_twoPointValid

end YuQ9.Interior
