/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/
import YuQ9.Interior.Slab03LorenzDischarged
import YuQ9.Interior.Fourier.Slab03
import YuQ9.Ell.TwoPtFast.R0465.EllR0465TwoPt

/-!
# `YuQ9.Interior.Slab03Uncond`: 100% Unconditional End-to-End Interior `Slab03` (`ρ ∈ [2/5, 93/200]`)

Zero-hypothesis end-to-end proof of `SlabStrict (2 / 5) (93 / 200)` combining:
- `YuQ9.Interior.Slab03LorenzDischarged.slab03_strict_of_twoPt`
  (`15,710` leaves: `14,804` std across `6,080` `Poly3D` sub-shards / `44,412` states,
   `358` smooth across `179` `LowBeta` shards, `548` exclusions via `Slab03FourierExcl`,
   and all `13,201` Lorenz cuts via `Slab03StdLorenz` + `Slab03EllLorenz`),
- `YuQ9.Interior.Fourier.slab03FourierCutHyp_uncond`
  (`2,026 / 2,026` unique Fourier cuts unconditionally discharged),
- `YuQ9.Ell.EllR0465_twoPointValid`
  (`2,804 / 2,804` full 4D `Ball48` Stage-2 leaves unconditionally discharged).

ZERO hypotheses, ZERO `sorry`, ZERO `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

namespace YuQ9.Interior

/-- **100% Unconditional Interior `Slab03` (`ρ ∈ [2/5, 93/200]`)**:
strict `< F₉(ρ)` on `InInteriorD` with ZERO remaining hypotheses. -/
theorem slab03_strict_uncond : SlabStrict (2 / 5) (93 / 200) :=
  slab03_strict_of_twoPt
    YuQ9.Interior.Fourier.slab03FourierCutHyp_uncond
    YuQ9.Ell.EllR0465_twoPointValid

end YuQ9.Interior
