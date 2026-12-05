/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/
/-
Copyright (c) 2026 YuQ9 Formalization. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Master Soundness & Downstream Adapter Module for the Pure-`Init` Fourier Engine Checker
(`YuQ9.Cert.FourierEval`).

Exports:
- `toFourierSection` : lifts any `YuQ9.Base97.SectionLaw ι` satisfying fiber monotonicity
  `∀ i, |fc S.d {i}| ≤ fc S.c {i}` to a `YuQ9.Fourier.FourierSection ι`.
- `checkFourierCut_sound` : top-level soundness on `SectionLaw ι` for any `FourierCutCert`
  (pure `W₁(d)` rows `98, 115, 116` and coupled `m · W₁(d) - 2 S₄(c)` rows `117, 118..132`,
  covering ALL tilt modes `w1d_tilt ∈ {0, 1, 2, 3, 4}`).
- `checkFourierExcl_sound` : top-level soundness on `SectionLaw ι` for any `FourierExclCert`
  (`fourier_w1d` box exclusion).
- `checkFourierCut_sound_cube` / `checkFourierExcl_sound_cube` : direct cube-level wrappers
  for balanced monotone Boolean functions `g : (Option ι → Bool) → ℝ`.
- Reflection-invariant `auxCut` row adapters (`row98AuxCut`, `row115AuxCut`, `row116AuxCut`,
  `row117AuxCut`, `coupled115AuxCut`, `coupled98AuxCut`, `coupled116AuxCut`) directly
  compatible with `YuQ9.Cert.Base97Sound.sectionLeafDual_strict_neg`.
-/
import YuQ9.Cert.FourierSoundGrid
import YuQ9.Base97.Equalities

set_option autoImplicit false

namespace YuQ9.Cert.FourierSound

open scoped BigOperators
open YuHalf.Cert YuQ9.Cert.FourierEval YuQ9.Fourier YuQ9.Base97 QStab

/-! ## 1. `SectionLaw` ↔ `FourierSection` Bridge -/

/-- Lift a `YuQ9.Base97.SectionLaw ι` with fiber monotonicity `∀ i, |d̂({i})| ≤ ĉ({i})`
to a `YuQ9.Fourier.FourierSection ι` (with definitional equality on `c, d, β, v, Y, S4c`). -/
noncomputable def toFourierSection {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : SectionLaw ι) (hmono : ∀ i : ι, |fc S.d {i}| ≤ fc S.c {i}) :
    FourierSection ι where
  c := S.c
  d := S.d
  hc_vals := S.hc_vals
  hd_vals := S.hd_vals
  hcd := S.hcd
  hc_bal := S.hc_bal
  hfib_mono := hmono
  hmax_coord := fun i => (le_abs_self _).trans (S.hc_fc_le i)

lemma toFourierSection_β {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : SectionLaw ι) (hmono : ∀ i : ι, |fc S.d {i}| ≤ fc S.c {i}) :
    (toFourierSection S hmono).β = S.β := rfl

lemma toFourierSection_v {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : SectionLaw ι) (hmono : ∀ i : ι, |fc S.d {i}| ≤ fc S.c {i}) :
    (toFourierSection S hmono).v = S.v := rfl

lemma toFourierSection_S4c {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : SectionLaw ι) (hmono : ∀ i : ι, |fc S.d {i}| ≤ fc S.c {i}) :
    (toFourierSection S hmono).S4c = S.s2 := rfl

lemma toFourierSection_Y {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : SectionLaw ι) (hmono : ∀ i : ι, |fc S.d {i}| ≤ fc S.c {i}) :
    (toFourierSection S hmono).Y = S.Y := rfl

/-! ## 2. Headline Soundness Theorems (`SectionLaw` & Balanced Monotone Cube) -/

/-- **Headline `FourierCutCert` Soundness on `SectionLaw ι`!**
If the pure-`Init` checker `checkFourierCut cert = true`, then for EVERY `SectionLaw ι`
with `∀ i, |fc S.d {i}| ≤ fc S.c {i}` inside `[cert.bLo, cert.bHi] × [cert.vLo, cert.vHi]`:
- If `cert.obj = .w1d`:
  `W₁(d) + gB * (S.β - bLo) + gV * (S.v - vLo) ≤ uGlob`.
- If `cert.obj = .coupled mQ`:
  `mQ * W₁(d) - 2 * S.s2 + gB * (S.β - bLo) + gV * (S.v - vLo) ≤ uGlob`. -/
theorem checkFourierCut_sound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : SectionLaw ι) (hmono : ∀ i : ι, |fc S.d {i}| ≤ fc S.c {i})
    {cert : FourierCutCert}
    (hBlo : ratReal cert.bLo ≤ S.β) (hBhi : S.β ≤ ratReal cert.bHi)
    (hVlo : ratReal cert.vLo ≤ S.v) (hVhi : S.v ≤ ratReal cert.vHi)
    (hchk : checkFourierCut cert = true) :
    match cert.obj with
    | .w1d => (∑ i : ι, fc S.d {i} ^ 2) +
        ratReal cert.gB * (S.β - ratReal cert.bLo) +
        ratReal cert.gV * (S.v - ratReal cert.vLo) ≤ ratReal cert.uGlob
    | .coupled mQ => ratReal mQ * (∑ i : ι, fc S.d {i} ^ 2) - 2 * S.s2 +
        ratReal cert.gB * (S.β - ratReal cert.bLo) +
        ratReal cert.gV * (S.v - ratReal cert.vLo) ≤ ratReal cert.uGlob :=
  checkFourierCut_sound_section (toFourierSection S hmono) hBlo hBhi hVlo hVhi hchk

/-- **Headline `FourierExclCert` Soundness on `SectionLaw ι` (`fourier_w1d` box exclusion)!**
If the pure-`Init` checker `checkFourierExcl cert = true`, NO `SectionLaw ι` with
`∀ i, |fc S.d {i}| ≤ fc S.c {i}` exists inside `[cert.bLo, cert.bHi] × [cert.vLo, cert.vHi]`. -/
theorem checkFourierExcl_sound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : SectionLaw ι) (hmono : ∀ i : ι, |fc S.d {i}| ≤ fc S.c {i})
    {cert : FourierExclCert}
    (hBlo : ratReal cert.bLo ≤ S.β) (hBhi : S.β ≤ ratReal cert.bHi)
    (hVlo : ratReal cert.vLo ≤ S.v) (hVhi : S.v ≤ ratReal cert.vHi)
    (hchk : checkFourierExcl cert = true) : False :=
  checkFourierExcl_sound_section (toFourierSection S hmono) hBlo hBhi hVlo hVhi hchk

/-- Cube-level wrapper for `checkFourierCut` on any balanced monotone Boolean function
`g : (Option ι → Bool) → ℝ` with maximal level-1 coordinate at `none`. -/
theorem checkFourierCut_sound_cube {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : (Option ι → Bool) → ℝ)
    (hbal : E g = 0) (hbool : IsBoolean g) (hmono : Monotone g)
    (hmax : ∀ i : ι, fc g {some i} ≤ fc g {none})
    {cert : FourierCutCert}
    (S := FourierSection.ofBalancedMonotone g hbal hbool hmono hmax)
    (hBlo : ratReal cert.bLo ≤ S.β) (hBhi : S.β ≤ ratReal cert.bHi)
    (hVlo : ratReal cert.vLo ≤ S.v) (hVhi : S.v ≤ ratReal cert.vHi)
    (hchk : checkFourierCut cert = true) :
    match cert.obj with
    | .w1d => S.W1d + ratReal cert.gB * (S.β - ratReal cert.bLo) +
        ratReal cert.gV * (S.v - ratReal cert.vLo) ≤ ratReal cert.uGlob
    | .coupled mQ => ratReal mQ * S.W1d - 2 * S.S4c +
        ratReal cert.gB * (S.β - ratReal cert.bLo) +
        ratReal cert.gV * (S.v - ratReal cert.vLo) ≤ ratReal cert.uGlob :=
  checkFourierCut_sound_section S hBlo hBhi hVlo hVhi hchk

/-- Cube-level wrapper for `checkFourierExcl` on any balanced monotone Boolean function
`g : (Option ι → Bool) → ℝ` with maximal level-1 coordinate at `none`. -/
theorem checkFourierExcl_sound_cube {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : (Option ι → Bool) → ℝ)
    (hbal : E g = 0) (hbool : IsBoolean g) (hmono : Monotone g)
    (hmax : ∀ i : ι, fc g {some i} ≤ fc g {none})
    {cert : FourierExclCert}
    (S := FourierSection.ofBalancedMonotone g hbal hbool hmono hmax)
    (hBlo : ratReal cert.bLo ≤ S.β) (hBhi : S.β ≤ ratReal cert.bHi)
    (hVlo : ratReal cert.vLo ≤ S.v) (hVhi : S.v ≤ ratReal cert.vHi)
    (hchk : checkFourierExcl cert = true) : False :=
  checkFourierExcl_sound_section S hBlo hBhi hVlo hVhi hchk

/-! ## 3. Reflection-Invariant `auxCut` Row Adapters (`98, 115, 116, 117, 118..132`)

Directly compatible with `Base97Sound.sectionLeafDual_strict_neg`'s `auxCuts` parameter:
every row is a pair `(fn, rhs) : (ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) × ℝ` evaluated at
`(c, d, a, b, y) = (S.c z, S.d z, S.a r z, S.b r z, S.Y z)`, satisfying
`fn (-c) d (-a) b (-y) = fn c d a b y` and `E[fn ...] ≤ rhs`. -/

/-- Row 98 tilted `b²` auxiliary cut (`cert.obj = .w1d`). -/
noncomputable def row98AuxCut (r₀ : ℝ) (cert : FourierCutCert) :
    (ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) × ℝ :=
  let bLo := ratReal cert.bLo; let bHi := ratReal cert.bHi; let vLo := ratReal cert.vLo
  let gB := ratReal cert.gB; let gV := ratReal cert.gV; let u := ratReal cert.uGlob
  (fun _ d _ b y =>
      b ^ 2 - ((1 - r₀ ^ 4) * (bLo + bHi) + r₀ ^ 4) * d +
        (r₀ ^ 2 - r₀ ^ 4) * (gB * d + gV * y ^ 2),
    -(1 - r₀ ^ 4) * (bLo * bHi) + (r₀ ^ 2 - r₀ ^ 4) * (u + gB * bLo + gV * vLo))

theorem row98AuxCut_refl (r₀ : ℝ) (cert : FourierCutCert) (c d a b y : ℝ) :
    (row98AuxCut r₀ cert).1 (-c) d (-a) b (-y) = (row98AuxCut r₀ cert).1 c d a b y := by
  dsimp only [row98AuxCut]; ring

theorem row98AuxCut_sound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : SectionLaw ι) (hmono : ∀ i : ι, |fc S.d {i}| ≤ fc S.c {i})
    {r r₀ : ℝ} (hr0 : 0 ≤ r) (hrr0 : r ≤ r₀) (hr01 : r₀ ≤ 1)
    {cert : FourierCutCert} (hobj : cert.obj = .w1d)
    (hBlo : ratReal cert.bLo ≤ S.β) (hBhi : S.β ≤ ratReal cert.bHi)
    (hVlo : ratReal cert.vLo ≤ S.v) (hVhi : S.v ≤ ratReal cert.vHi)
    (hchk : checkFourierCut cert = true) :
    E (fun z => (row98AuxCut r₀ cert).1 (S.c z) (S.d z) (S.a r z) (S.b r z) (S.Y z)) ≤
      (row98AuxCut r₀ cert).2 := by
  have hw := checkFourierCut_sound_section (toFourierSection S hmono) hBlo hBhi hVlo hVhi hchk
  rw [hobj] at hw
  exact (toFourierSection S hmono).row98_tilted hr0 hrr0 hr01 hBlo hBhi hw

/-- Row 115 tilted `b² - r₀² d b` auxiliary cut (`cert.obj = .w1d`). -/
noncomputable def row115AuxCut (r₀ : ℝ) (cert : FourierCutCert) :
    (ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) × ℝ :=
  let bLo := ratReal cert.bLo; let bHi := ratReal cert.bHi; let vLo := ratReal cert.vLo
  let gB := ratReal cert.gB; let gV := ratReal cert.gV; let u := ratReal cert.uGlob
  (fun _ d _ b y =>
      (b ^ 2 - r₀ ^ 2 * (d * b)) - (1 - r₀ ^ 2) * (bLo + bHi) * d +
        r₀ ^ 2 * (1 - r₀) * (gB * d + gV * y ^ 2),
    -(1 - r₀ ^ 2) * (bLo * bHi) + r₀ ^ 2 * (1 - r₀) * (u + gB * bLo + gV * vLo))

theorem row115AuxCut_refl (r₀ : ℝ) (cert : FourierCutCert) (c d a b y : ℝ) :
    (row115AuxCut r₀ cert).1 (-c) d (-a) b (-y) = (row115AuxCut r₀ cert).1 c d a b y := by
  dsimp only [row115AuxCut]; ring

theorem row115AuxCut_sound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : SectionLaw ι) (hmono : ∀ i : ι, |fc S.d {i}| ≤ fc S.c {i})
    {r r₀ : ℝ} (hr0 : 0 ≤ r) (hrr0 : r ≤ r₀) (hr01 : r₀ ≤ 1)
    {cert : FourierCutCert} (hobj : cert.obj = .w1d)
    (hBlo : ratReal cert.bLo ≤ S.β) (hBhi : S.β ≤ ratReal cert.bHi)
    (hVlo : ratReal cert.vLo ≤ S.v) (hVhi : S.v ≤ ratReal cert.vHi)
    (hchk : checkFourierCut cert = true) :
    E (fun z => (row115AuxCut r₀ cert).1 (S.c z) (S.d z) (S.a r z) (S.b r z) (S.Y z)) ≤
      (row115AuxCut r₀ cert).2 := by
  let FS := toFourierSection S hmono
  have hw := checkFourierCut_sound_section FS hBlo hBhi hVlo hVhi hchk
  rw [hobj] at hw
  have h115 := FS.row115_b_sq_sub_r02_db hr0 hrr0 hr01
  have hr0_nn : 0 ≤ r₀ := hr0.trans hrr0
  have h1r2 : 0 ≤ 1 - r₀ ^ 2 := by nlinarith
  have hcoef_nn : 0 ≤ r₀ ^ 2 * (1 - r₀) := mul_nonneg (sq_nonneg r₀) (by linarith)
  have hβ2 : FS.β ^ 2 ≤ (ratReal cert.bLo + ratReal cert.bHi) * FS.β -
      ratReal cert.bLo * ratReal cert.bHi := by
    have : FS.β = S.β := rfl
    nlinarith [mul_nonneg (sub_nonneg.mpr hBlo) (sub_nonneg.mpr hBhi)]
  have hY2 : E (fun z => FS.Y z ^ 2) = FS.v := E_radSum_pow_two FS.a
  have hrew : (fun z => (row115AuxCut r₀ cert).1 (S.c z) (S.d z) (S.a r z) (S.b r z) (S.Y z)) =
      fun z => (T r FS.d z ^ 2 - r₀ ^ 2 * (FS.d z * T r FS.d z)) +
        (-(1 - r₀ ^ 2) * (ratReal cert.bLo + ratReal cert.bHi) +
          r₀ ^ 2 * (1 - r₀) * ratReal cert.gB) * FS.d z +
        (r₀ ^ 2 * (1 - r₀) * ratReal cert.gV) * FS.Y z ^ 2 := funext fun z => by
    have hb_eq : S.b r z = T r FS.d z := rfl
    have hd_eq : S.d z = FS.d z := rfl
    have hy_eq : S.Y z = FS.Y z := rfl
    dsimp only [row115AuxCut]; rw [hb_eq, hd_eq, hy_eq]; ring
  rw [hrew, E_add, E_add, E_smul, E_smul, hY2]
  change E (fun z => T r FS.d z ^ 2 - r₀ ^ 2 * (FS.d z * T r FS.d z)) +
      (-(1 - r₀ ^ 2) * (ratReal cert.bLo + ratReal cert.bHi) +
        r₀ ^ 2 * (1 - r₀) * ratReal cert.gB) * FS.β +
      (r₀ ^ 2 * (1 - r₀) * ratReal cert.gV) * FS.v ≤ _
  dsimp only [row115AuxCut]
  nlinarith

/-- Row 116 tilted `d b` auxiliary cut (`cert.obj = .w1d`). -/
noncomputable def row116AuxCut (r₀ : ℝ) (cert : FourierCutCert) :
    (ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) × ℝ :=
  let bLo := ratReal cert.bLo; let bHi := ratReal cert.bHi; let vLo := ratReal cert.vLo
  let gB := ratReal cert.gB; let gV := ratReal cert.gV; let u := ratReal cert.uGlob
  (fun _ d _ b y =>
      d * b - ((1 - r₀ ^ 2) * (bLo + bHi) + r₀ ^ 2) * d +
        (r₀ - r₀ ^ 2) * (gB * d + gV * y ^ 2),
    -(1 - r₀ ^ 2) * (bLo * bHi) + (r₀ - r₀ ^ 2) * (u + gB * bLo + gV * vLo))

theorem row116AuxCut_refl (r₀ : ℝ) (cert : FourierCutCert) (c d a b y : ℝ) :
    (row116AuxCut r₀ cert).1 (-c) d (-a) b (-y) = (row116AuxCut r₀ cert).1 c d a b y := by
  dsimp only [row116AuxCut]; ring

theorem row116AuxCut_sound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : SectionLaw ι) (hmono : ∀ i : ι, |fc S.d {i}| ≤ fc S.c {i})
    {r r₀ : ℝ} (hr0 : 0 ≤ r) (hrr0 : r ≤ r₀) (hr01 : r₀ ≤ 1)
    {cert : FourierCutCert} (hobj : cert.obj = .w1d)
    (hBlo : ratReal cert.bLo ≤ S.β) (hBhi : S.β ≤ ratReal cert.bHi)
    (hVlo : ratReal cert.vLo ≤ S.v) (hVhi : S.v ≤ ratReal cert.vHi)
    (hchk : checkFourierCut cert = true) :
    E (fun z => (row116AuxCut r₀ cert).1 (S.c z) (S.d z) (S.a r z) (S.b r z) (S.Y z)) ≤
      (row116AuxCut r₀ cert).2 := by
  let FS := toFourierSection S hmono
  have hw := checkFourierCut_sound_section FS hBlo hBhi hVlo hVhi hchk
  rw [hobj] at hw
  have h116 := FS.row116_db hr0 hrr0 hr01
  have hr0_nn : 0 ≤ r₀ := hr0.trans hrr0
  have h1r2 : 0 ≤ 1 - r₀ ^ 2 := by nlinarith
  have hcoef_nn : 0 ≤ r₀ - r₀ ^ 2 := by nlinarith
  have hβ2 : FS.β ^ 2 ≤ (ratReal cert.bLo + ratReal cert.bHi) * FS.β -
      ratReal cert.bLo * ratReal cert.bHi := by
    have : FS.β = S.β := rfl
    nlinarith [mul_nonneg (sub_nonneg.mpr hBlo) (sub_nonneg.mpr hBhi)]
  have hY2 : E (fun z => FS.Y z ^ 2) = FS.v := E_radSum_pow_two FS.a
  have hrew : (fun z => (row116AuxCut r₀ cert).1 (S.c z) (S.d z) (S.a r z) (S.b r z) (S.Y z)) =
      fun z => FS.d z * T r FS.d z +
        (-((1 - r₀ ^ 2) * (ratReal cert.bLo + ratReal cert.bHi) + r₀ ^ 2) +
          (r₀ - r₀ ^ 2) * ratReal cert.gB) * FS.d z +
        ((r₀ - r₀ ^ 2) * ratReal cert.gV) * FS.Y z ^ 2 := funext fun z => by
    have hb_eq : S.b r z = T r FS.d z := rfl
    have hd_eq : S.d z = FS.d z := rfl
    have hy_eq : S.Y z = FS.Y z := rfl
    dsimp only [row116AuxCut]; rw [hb_eq, hd_eq, hy_eq]; ring
  rw [hrew, E_add, E_add, E_smul, E_smul, hY2]
  change E (fun z => FS.d z * T r FS.d z) +
      (-((1 - r₀ ^ 2) * (ratReal cert.bLo + ratReal cert.bHi) + r₀ ^ 2) +
        (r₀ - r₀ ^ 2) * ratReal cert.gB) * FS.β +
      ((r₀ - r₀ ^ 2) * ratReal cert.gV) * FS.v ≤ _
  dsimp only [row116AuxCut]
  nlinarith

/-- Row 117 tilted `E[Y⁴]` auxiliary cut (`cert.obj = .coupled mQ` with `ratReal mQ = 0`). -/
noncomputable def row117AuxCut (cert : FourierCutCert) :
    (ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) × ℝ :=
  let bLo := ratReal cert.bLo; let vLo := ratReal cert.vLo; let vHi := ratReal cert.vHi
  let gB := ratReal cert.gB; let gV := ratReal cert.gV; let u := ratReal cert.uGlob
  (fun _ d _ _ y => y ^ 4 - 3 * (vLo + vHi) * y ^ 2 + gB * d + gV * y ^ 2,
    -3 * vLo * vHi + u + gB * bLo + gV * vLo)

theorem row117AuxCut_refl (cert : FourierCutCert) (c d a b y : ℝ) :
    (row117AuxCut cert).1 (-c) d (-a) b (-y) = (row117AuxCut cert).1 c d a b y := by
  dsimp only [row117AuxCut]; ring

theorem row117AuxCut_sound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : SectionLaw ι) (hmono : ∀ i : ι, |fc S.d {i}| ≤ fc S.c {i})
    {cert : FourierCutCert} {mQ : QPair} (hobj : cert.obj = .coupled mQ) (hm0 : ratReal mQ = 0)
    (hBlo : ratReal cert.bLo ≤ S.β) (hBhi : S.β ≤ ratReal cert.bHi)
    (hVlo : ratReal cert.vLo ≤ S.v) (hVhi : S.v ≤ ratReal cert.vHi)
    (hchk : checkFourierCut cert = true) :
    E (fun z => (row117AuxCut cert).1 (S.c z) (S.d z) (S.a 0 z) (S.b 0 z) (S.Y z)) ≤
      (row117AuxCut cert).2 := by
  let FS := toFourierSection S hmono
  have hc := checkFourierCut_sound_section FS hBlo hBhi hVlo hVhi hchk
  rw [hobj] at hc
  dsimp only at hc
  rw [hm0, zero_mul, zero_sub] at hc
  have hd0 : -ratReal cert.uGlob + ratReal cert.gB * (FS.β - ratReal cert.bLo) +
      ratReal cert.gV * (FS.v - ratReal cert.vLo) ≤ 2 * FS.S4c := by linarith
  have h117 := FS.row117_EY4 hVlo hVhi hd0
  have hfn : (fun z => (row117AuxCut cert).1 (S.c z) (S.d z) (S.a 0 z) (S.b 0 z) (S.Y z)) =
      fun z => FS.Y z ^ 4 - 3 * (ratReal cert.vLo + ratReal cert.vHi) * FS.Y z ^ 2 +
        ratReal cert.gB * FS.d z + ratReal cert.gV * FS.Y z ^ 2 := rfl
  rw [hfn]; dsimp only [row117AuxCut]
  simpa [sub_neg_eq_add] using h117

/-- Rows 118–132 coupled substitution into Row 115 (`cert.obj = .coupled mQ`, `ratReal mQ > 0`). -/
noncomputable def coupled115AuxCut (r₀ : ℝ) (mQ : QPair) (cert : FourierCutCert) :
    (ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) × ℝ :=
  let bLo := ratReal cert.bLo; let bHi := ratReal cert.bHi
  let vLo := ratReal cert.vLo; let vHi := ratReal cert.vHi
  let gB := ratReal cert.gB; let gV := ratReal cert.gV; let u := ratReal cert.uGlob
  let α := r₀ ^ 2 * (1 - r₀) / ratReal mQ
  (fun _ d _ b y =>
      (b ^ 2 - r₀ ^ 2 * (d * b)) - (1 - r₀ ^ 2) * (bLo + bHi) * d +
        α * (y ^ 4 - 3 * (vLo + vHi) * y ^ 2 + gB * d + gV * y ^ 2),
    -(1 - r₀ ^ 2) * (bLo * bHi) + α * (u - 3 * vLo * vHi + gB * bLo + gV * vLo))

theorem coupled115AuxCut_refl (r₀ : ℝ) (mQ : QPair) (cert : FourierCutCert) (c d a b y : ℝ) :
    (coupled115AuxCut r₀ mQ cert).1 (-c) d (-a) b (-y) =
      (coupled115AuxCut r₀ mQ cert).1 c d a b y := by
  dsimp only [coupled115AuxCut]; ring

theorem coupled115AuxCut_sound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : SectionLaw ι) (hmono : ∀ i : ι, |fc S.d {i}| ≤ fc S.c {i})
    {r r₀ : ℝ} (hr0 : 0 ≤ r) (hrr0 : r ≤ r₀) (hr01 : r₀ ≤ 1)
    {mQ : QPair} (hm_pos : 0 < ratReal mQ)
    {cert : FourierCutCert} (hobj : cert.obj = .coupled mQ)
    (hBlo : ratReal cert.bLo ≤ S.β) (hBhi : S.β ≤ ratReal cert.bHi)
    (hVlo : ratReal cert.vLo ≤ S.v) (hVhi : S.v ≤ ratReal cert.vHi)
    (hchk : checkFourierCut cert = true) :
    E (fun z => (coupled115AuxCut r₀ mQ cert).1 (S.c z) (S.d z) (S.a r z) (S.b r z) (S.Y z)) ≤
      (coupled115AuxCut r₀ mQ cert).2 := by
  let FS := toFourierSection S hmono
  have hc := checkFourierCut_sound_section FS hBlo hBhi hVlo hVhi hchk
  rw [hobj] at hc
  exact FS.rows118_132_coupled_115 hr0 hrr0 hr01 hm_pos hBlo hBhi hVlo hVhi hc

/-- Rows 118–132 coupled substitution into Row 98 (`cert.obj = .coupled mQ`, `ratReal mQ > 0`). -/
noncomputable def coupled98AuxCut (r₀ : ℝ) (mQ : QPair) (cert : FourierCutCert) :
    (ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) × ℝ :=
  let bLo := ratReal cert.bLo; let bHi := ratReal cert.bHi
  let vLo := ratReal cert.vLo; let vHi := ratReal cert.vHi
  let gB := ratReal cert.gB; let gV := ratReal cert.gV; let u := ratReal cert.uGlob
  let α := (r₀ ^ 2 - r₀ ^ 4) / ratReal mQ
  (fun _ d _ b y =>
      b ^ 2 - ((1 - r₀ ^ 4) * (bLo + bHi) + r₀ ^ 4) * d +
        α * (y ^ 4 - 3 * (vLo + vHi) * y ^ 2 + gB * d + gV * y ^ 2),
    -(1 - r₀ ^ 4) * (bLo * bHi) + α * (u - 3 * vLo * vHi + gB * bLo + gV * vLo))

theorem coupled98AuxCut_refl (r₀ : ℝ) (mQ : QPair) (cert : FourierCutCert) (c d a b y : ℝ) :
    (coupled98AuxCut r₀ mQ cert).1 (-c) d (-a) b (-y) =
      (coupled98AuxCut r₀ mQ cert).1 c d a b y := by
  dsimp only [coupled98AuxCut]; ring

theorem coupled98AuxCut_sound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : SectionLaw ι) (hmono : ∀ i : ι, |fc S.d {i}| ≤ fc S.c {i})
    {r r₀ : ℝ} (hr0 : 0 ≤ r) (hrr0 : r ≤ r₀) (hr01 : r₀ ≤ 1)
    {mQ : QPair} (hm_pos : 0 < ratReal mQ)
    {cert : FourierCutCert} (hobj : cert.obj = .coupled mQ)
    (hBlo : ratReal cert.bLo ≤ S.β) (hBhi : S.β ≤ ratReal cert.bHi)
    (hVlo : ratReal cert.vLo ≤ S.v) (hVhi : S.v ≤ ratReal cert.vHi)
    (hchk : checkFourierCut cert = true) :
    E (fun z => (coupled98AuxCut r₀ mQ cert).1 (S.c z) (S.d z) (S.a r z) (S.b r z) (S.Y z)) ≤
      (coupled98AuxCut r₀ mQ cert).2 := by
  let FS := toFourierSection S hmono
  have hc := checkFourierCut_sound_section FS hBlo hBhi hVlo hVhi hchk
  rw [hobj] at hc
  exact FS.rows118_132_coupled_98 hr0 hrr0 hr01 hm_pos hBlo hBhi hVlo hVhi hc

/-- Rows 118–132 coupled substitution into Row 116 (`cert.obj = .coupled mQ`, `ratReal mQ > 0`). -/
noncomputable def coupled116AuxCut (r₀ : ℝ) (mQ : QPair) (cert : FourierCutCert) :
    (ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) × ℝ :=
  let bLo := ratReal cert.bLo; let bHi := ratReal cert.bHi
  let vLo := ratReal cert.vLo; let vHi := ratReal cert.vHi
  let gB := ratReal cert.gB; let gV := ratReal cert.gV; let u := ratReal cert.uGlob
  let α := (r₀ - r₀ ^ 2) / ratReal mQ
  (fun _ d _ b y =>
      d * b - ((1 - r₀ ^ 2) * (bLo + bHi) + r₀ ^ 2) * d +
        α * (y ^ 4 - 3 * (vLo + vHi) * y ^ 2 + gB * d + gV * y ^ 2),
    -(1 - r₀ ^ 2) * (bLo * bHi) + α * (u - 3 * vLo * vHi + gB * bLo + gV * vLo))

theorem coupled116AuxCut_refl (r₀ : ℝ) (mQ : QPair) (cert : FourierCutCert) (c d a b y : ℝ) :
    (coupled116AuxCut r₀ mQ cert).1 (-c) d (-a) b (-y) =
      (coupled116AuxCut r₀ mQ cert).1 c d a b y := by
  dsimp only [coupled116AuxCut]; ring

theorem coupled116AuxCut_sound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : SectionLaw ι) (hmono : ∀ i : ι, |fc S.d {i}| ≤ fc S.c {i})
    {r r₀ : ℝ} (hr0 : 0 ≤ r) (hrr0 : r ≤ r₀) (hr01 : r₀ ≤ 1)
    {mQ : QPair} (hm_pos : 0 < ratReal mQ)
    {cert : FourierCutCert} (hobj : cert.obj = .coupled mQ)
    (hBlo : ratReal cert.bLo ≤ S.β) (hBhi : S.β ≤ ratReal cert.bHi)
    (hVlo : ratReal cert.vLo ≤ S.v) (hVhi : S.v ≤ ratReal cert.vHi)
    (hchk : checkFourierCut cert = true) :
    E (fun z => (coupled116AuxCut r₀ mQ cert).1 (S.c z) (S.d z) (S.a r z) (S.b r z) (S.Y z)) ≤
      (coupled116AuxCut r₀ mQ cert).2 := by
  let FS := toFourierSection S hmono
  have hc := checkFourierCut_sound_section FS hBlo hBhi hVlo hVhi hchk
  rw [hobj] at hc
  exact FS.rows118_132_coupled_116 hr0 hrr0 hr01 hm_pos hBlo hBhi hVlo hVhi hc

end YuQ9.Cert.FourierSound
