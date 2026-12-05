/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/
import YuQ9.Interior.Slab02Bridge
import YuQ9.Interior.Slab32Bridge
import YuQ9.Interior.Slab33Bridge
import YuQ9.Interior.Slab34Bridge
import YuQ9.Interior.Fourier.Slab01
import YuQ9.Interior.Fourier.Slab35
import YuQ9.Interior.Fourier.Slab02Excl
import YuQ9.Interior.Fourier.Slab32Excl
import YuQ9.Interior.Fourier.Slab33Excl
import YuQ9.Interior.Fourier.Slab34Excl
import YuQ9.Interior.Fourier.Slab34

/-!
# `YuQ9.Interior.DischargeFourier`: Verified Fourier Exclusions & Unconditional Slabs `01`, `34`, `35`

Bridges Track D3/D4's already-compiled `YuQ9.Interior.Fourier.*` modules cleanly into
`YuQ9.Interior`:
- **Slab 01 (`ρ ∈ [1/4, 17/50]`)**: **100% UNCONDITIONAL** (`slab01_strict_uncond`, discharging
  both unique Fourier cuts).
- **Slab 34 (`ρ ∈ [41/50, 17/20]`)**: **100% UNCONDITIONAL** (`slab34_strict_uncond`, discharging
  all `129/129` unique Fourier cuts + `96/96` Fourier exclusions via `YuQ9.Interior.Fourier.Slab34`).
- **Slab 35 (`ρ ∈ [17/20, 9/10]`)**: **100% UNCONDITIONAL** (`slab35_strict_uncond`, discharging
  the unique Fourier cut).
- **Fourier Exclusion Discharges (`100%` of `fourier_w1d` boxes on Slabs `02, 32, 33, 34`)**:
  - `slab02FourierExclHyp_proved : Slab02FourierExclHyp` (`8/8` boxes, `43/43` leaves)
  - `slab32FourierExclHyp_proved : Slab32FourierExclHyp` (`9/9` boxes, `33/33` leaves)
  - `slab33FourierExclHyp_proved : Slab33FourierExclHyp` (`5/5` boxes, `48/48` leaves)
  - `slab34FourierExclHyp_proved : Slab34FourierExclHyp` (`9/9` boxes, `96/96` leaves)

ZERO `sorry`, ZERO `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

namespace YuQ9.Interior

/-- **100% Unconditional Interior Slab 01 (`ρ ∈ [1/4, 17/50]`)**: zero Fourier or Lorenz hypotheses! -/
theorem slab01_strict_uncond : SlabStrict (1 / 4) (17 / 50) :=
  YuQ9.Interior.Fourier.slab01_strict_uncond

/-- **100% Unconditional Interior Slab 35 (`ρ ∈ [17/20, 9/10]`)**: zero Fourier or Lorenz hypotheses! -/
theorem slab35_strict_uncond : SlabStrict (17 / 20) (9 / 10) :=
  YuQ9.Interior.Fourier.slab35_strict_uncond

/-- **Unconditional `Slab02FourierExclHyp` (`8/8` unique boxes = `43/43` excluded leaves).** -/
theorem slab02FourierExclHyp_proved : Slab02FourierExclHyp :=
  YuQ9.Interior.Fourier.slab02FourierExclHyp_uncond

/-- **Unconditional `Slab32FourierExclHyp` (`9/9` unique boxes = `33/33` excluded leaves).** -/
theorem slab32FourierExclHyp_proved : Slab32FourierExclHyp :=
  YuQ9.Interior.Fourier.slab32FourierExclHyp_uncond

/-- **Unconditional `Slab33FourierExclHyp` (`5/5` unique boxes = `48/48` excluded leaves).** -/
theorem slab33FourierExclHyp_proved : Slab33FourierExclHyp :=
  YuQ9.Interior.Fourier.slab33FourierExclHyp_uncond

/-- **Unconditional `Slab34FourierExclHyp` (`9/9` unique boxes = `96/96` excluded leaves).** -/
theorem slab34FourierExclHyp_proved : Slab34FourierExclHyp :=
  YuQ9.Interior.Fourier.slab34FourierExclHyp_uncond

/-- **100% Unconditional Interior Slab 34 (`ρ ∈ [41/50, 17/20]`)**: all `129/129` Fourier cuts + `96/96` exclusions discharged (`0` Lorenz)! -/
theorem slab34_strict_uncond : SlabStrict (41 / 50) (17 / 20) :=
  YuQ9.Interior.Fourier.slab34_strict_uncond

/-- Slab 34 (`ρ ∈ [41/50, 17/20]`) with all `fourier_w1d` exclusions discharged (`0` Lorenz!). -/
theorem slab34_strict_noExcl (hFCut : Slab34FourierCutHyp) : SlabStrict (41 / 50) (17 / 20) :=
  slab34_strict hFCut slab34FourierExclHyp_proved

end YuQ9.Interior
