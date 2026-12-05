/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/
-- Import order: largest-file `.olean` tiers first (SmoothBridge / LowBeta -> Bridge / Poly3D ->
-- Uncond / Fourier + Ball48) to minimize Lean 4 compact-region virtual-address collisions across
-- the ~580k transitive `.olean` modules (~3.9 TiB).
import YuQ9.Interior.Slab12SmoothBridge
import YuQ9.Interior.Slab15SmoothBridge
import YuQ9.Interior.Slab16SmoothBridge
import YuQ9.Interior.Slab13SmoothBridge
import YuQ9.Interior.Slab11SmoothBridge
import YuQ9.Interior.Slab18SmoothBridge
import YuQ9.Interior.Slab14SmoothBridge
import YuQ9.Interior.Slab10SmoothBridge
import YuQ9.Interior.Slab09SmoothBridge
import YuQ9.Interior.Slab07SmoothBridge
import YuQ9.Interior.Slab20SmoothBridge
import YuQ9.Interior.Slab19SmoothBridge
import YuQ9.Interior.Slab17SmoothBridge
import YuQ9.Interior.Slab08SmoothBridge
import YuQ9.Interior.Slab06SmoothBridge
import YuQ9.Interior.Slab22SmoothBridge
import YuQ9.Interior.Slab21SmoothBridge
import YuQ9.Interior.Slab25SmoothBridge
import YuQ9.Interior.Slab24SmoothBridge
import YuQ9.Interior.Slab05SmoothBridge
import YuQ9.Interior.Slab04SmoothBridge
import YuQ9.Interior.Slab23SmoothBridge
import YuQ9.Interior.Slab26SmoothBridge
import YuQ9.Interior.Slab27SmoothBridge
import YuQ9.Interior.Slab28SmoothBridge
import YuQ9.Interior.Slab29SmoothBridge
import YuQ9.Interior.Slab31SmoothBridge
import YuQ9.Interior.Slab30SmoothBridge
import YuQ9.Interior.Slab03SmoothBridge
import YuQ9.Interior.Slab15Bridge
import YuQ9.Interior.Slab16Bridge
import YuQ9.Interior.Slab12Bridge
import YuQ9.Interior.Slab14Bridge
import YuQ9.Interior.Slab13Bridge
import YuQ9.Interior.Slab18Bridge
import YuQ9.Interior.Slab17Bridge
import YuQ9.Interior.Slab11Bridge
import YuQ9.Interior.Slab10Bridge
import YuQ9.Interior.Slab09Bridge
import YuQ9.Interior.Slab08Bridge
import YuQ9.Interior.Slab07Bridge
import YuQ9.Interior.Slab06Bridge
import YuQ9.Interior.Slab05Bridge
import YuQ9.Interior.Slab04Bridge
import YuQ9.Interior.Slab03Bridge
import YuQ9.Interior.Slab19Bridge
import YuQ9.Interior.Slab20Bridge
import YuQ9.Interior.Slab21Bridge
import YuQ9.Interior.Slab22Bridge
import YuQ9.Interior.Slab23Bridge
import YuQ9.Interior.Slab24Bridge
import YuQ9.Interior.Slab25Bridge
import YuQ9.Interior.Slab26Bridge
import YuQ9.Interior.Slab27Bridge
import YuQ9.Interior.Slab28Bridge
import YuQ9.Interior.Slab29Bridge
import YuQ9.Interior.Slab30Bridge
import YuQ9.Interior.Slab31Bridge
import YuQ9.Interior.Assembly
import YuQ9.Interior.Slab03Uncond
import YuQ9.Interior.Slab04Uncond
import YuQ9.Interior.Slab05Uncond
import YuQ9.Interior.Slab06Uncond
import YuQ9.Interior.Slab07Uncond
import YuQ9.Interior.Slab08Uncond
import YuQ9.Interior.Slab09Uncond
import YuQ9.Interior.Slab10Uncond
import YuQ9.Interior.Slab11Uncond
import YuQ9.Interior.Slab12Uncond
import YuQ9.Interior.Slab13Uncond
import YuQ9.Interior.Slab14Uncond
import YuQ9.Interior.Slab15Uncond
import YuQ9.Interior.Slab16Uncond
import YuQ9.Interior.Slab17Uncond
import YuQ9.Interior.Slab18Uncond
import YuQ9.Interior.Slab19Uncond
import YuQ9.Interior.Slab20Uncond
import YuQ9.Interior.Slab21Uncond
import YuQ9.Interior.Slab22Uncond
import YuQ9.Interior.Slab23Uncond
import YuQ9.Interior.Slab24Uncond
import YuQ9.Interior.Slab25Uncond
import YuQ9.Interior.Slab26Uncond
import YuQ9.Interior.Slab27Uncond
import YuQ9.Interior.Slab28Uncond
import YuQ9.Interior.Slab29Uncond
import YuQ9.Interior.Slab30Uncond
import YuQ9.Interior.Slab31Uncond

/-!
# `YuQ9.Interior.AssemblyUncond`: Complete 37-Slab Unconditional Interior & Master `MonotoneQ9Strict`

Plugs all `29` kernel-verified unconditional middle interior slabs (`Slab03Uncond` through
`Slab31Uncond`) into `YuQ9.Interior.Assembly`'s `8` unconditional outer slabs (`Slab00`..`Slab02`,
`Slab32`..`Slab36`), closing the entire interior domain `ρ ∈ [3/20, 15/16]` (`37 / 37` slabs)
and composing with `YuQ9.Exterior.monotoneQ9Strict_of_interior_uncond` to obtain a complete,
zero-hypothesis proof of `YuQ9.Reduction.SortHull.MonotoneQ9Strict`.

ZERO `sorry`, ZERO `native_decide`, strictly `{propext, Classical.choice, Quot.sound}`.
-/

set_option autoImplicit false

namespace YuQ9.Interior

/-- **Complete Unconditional 37-Slab Interior Theorem (`ρ ∈ [3/20, 15/16]`):**
Zero remaining slab hypotheses; every standard leaf, smooth leaf, Fourier cut, Fourier exclusion,
and 4D elliptic-cone Lorenz leaf across all `37` slabs is kernel-verified. -/
theorem interiorBoxStrict_uncond : YuQ9.Exterior.InteriorBoxStrict :=
  interiorBoxStrict_of_remaining_slabs
    slab03_strict_uncond slab04_strict_uncond slab05_strict_uncond slab06_strict_uncond
    slab07_strict_uncond slab08_strict_uncond slab09_strict_uncond slab10_strict_uncond
    slab11_strict_uncond slab12_strict_uncond slab13_strict_uncond slab14_strict_uncond
    slab15_strict_uncond slab16_strict_uncond slab17_strict_uncond slab18_strict_uncond
    slab19_strict_uncond slab20_strict_uncond slab21_strict_uncond slab22_strict_uncond
    slab23_strict_uncond slab24_strict_uncond slab25_strict_uncond slab26_strict_uncond
    slab27_strict_uncond slab28_strict_uncond slab29_strict_uncond slab30_strict_uncond
    slab31_strict_uncond

/-- **Complete Unconditional `MonotoneQ9Strict` Theorem (All `ρ ∈ (0, 1)`, All `N ≥ 0`):**
Composes the `37/37` unconditional interior theorem with the unconditional exterior theorem
`YuQ9.Exterior.monotoneQ9Strict_of_interior_uncond`. -/
theorem monotoneQ9Strict_uncond : YuQ9.Reduction.SortHull.MonotoneQ9Strict :=
  monotoneQ9Strict_of_remaining_slabs
    slab03_strict_uncond slab04_strict_uncond slab05_strict_uncond slab06_strict_uncond
    slab07_strict_uncond slab08_strict_uncond slab09_strict_uncond slab10_strict_uncond
    slab11_strict_uncond slab12_strict_uncond slab13_strict_uncond slab14_strict_uncond
    slab15_strict_uncond slab16_strict_uncond slab17_strict_uncond slab18_strict_uncond
    slab19_strict_uncond slab20_strict_uncond slab21_strict_uncond slab22_strict_uncond
    slab23_strict_uncond slab24_strict_uncond slab25_strict_uncond slab26_strict_uncond
    slab27_strict_uncond slab28_strict_uncond slab29_strict_uncond slab30_strict_uncond
    slab31_strict_uncond

end YuQ9.Interior
