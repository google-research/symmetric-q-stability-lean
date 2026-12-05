/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/
import YuQ9.Exterior.Claim5a
import YuQ9.Cert.FourierSound
import YuQ9.Exterior.ExactW1dHelper
import YuQ9.Exterior.HighRhoFourierCut.C00
import YuQ9.Exterior.HighRhoFourierCut.C01
import YuQ9.Exterior.HighRhoFourierCut.C02
import YuQ9.Exterior.HighRhoFourierCut.C03
import YuQ9.Exterior.HighRhoFourierCut.C04
import YuQ9.Exterior.HighRhoFourierCut.C05
import YuQ9.Exterior.HighRhoFourierCut.C06
import YuQ9.Exterior.HighRhoFourierCut.C07
import YuQ9.Exterior.HighRhoFourierCut.C08
import YuQ9.Exterior.HighRhoFourierCut.C09
import YuQ9.Exterior.HighRhoFourierCut.C10
import YuQ9.Exterior.HighRhoFourierCut.C11
import YuQ9.Exterior.HighRhoFourierCut.C12
import YuQ9.Exterior.HighRhoFourierCut.C13
import YuQ9.Exterior.HighRhoFourierCut.C14
import YuQ9.Exterior.HighRhoFourierCut.C15
import YuQ9.Exterior.HighRhoFourierCut.C16
import YuQ9.Exterior.HighRhoFourierCut.C17
import YuQ9.Exterior.HighRhoFourierCut.C18
import YuQ9.Exterior.HighRhoFourierCut.C19
import YuQ9.Exterior.HighRhoFourierCut.C20
import YuQ9.Exterior.HighRhoFourierCut.C21
import YuQ9.Exterior.HighRhoFourierCut.C22
import YuQ9.Exterior.HighRhoFourierCut.C23
import YuQ9.Exterior.HighRhoFourierCut.C24
import YuQ9.Exterior.HighRhoFourierCut.C25
import YuQ9.Exterior.HighRhoFourierCut.C26
import YuQ9.Exterior.HighRhoFourierCut.C27
import YuQ9.Exterior.HighRhoFourierCut.C28
import YuQ9.Exterior.HighRhoFourierCut.C29
import YuQ9.Exterior.HighRhoFourierCut.C30
import YuQ9.Exterior.HighRhoFourierCut.C31
import YuQ9.Exterior.HighRhoFourierCut.C32
import YuQ9.Exterior.HighRhoFourierCut.C33
import YuQ9.Exterior.HighRhoFourierCut.C34
import YuQ9.Exterior.HighRhoFourierCut.C35
import YuQ9.Exterior.HighRhoFourierCut.C36
import YuQ9.Exterior.HighRhoFourierCut.C37
import YuQ9.Exterior.HighRhoFourierCut.C38
import YuQ9.Exterior.HighRhoFourierCut.C39
import YuQ9.Exterior.HighRhoFourierCut.C40
import YuQ9.Exterior.HighRhoFourierCut.C41
import YuQ9.Exterior.HighRhoFourierCut.C42
import YuQ9.Exterior.HighRhoFourierCut.C44

/-!
# `YuQ9.Exterior.HighRhoFourierCut`: Unconditional Proof of `HighRhoFourierCutHyp` (`45/45` cuts)

Discharges EVERY SINGLE entry of `YuQ9.Exterior.Claim5aData.highRhoFourierCuts` (`45` unique
Fourier cut entries across `w1d_tilt ∈ {0, 1, 2, 3, 4}` and `S₄`-Lagrange groups) with ZERO
`sorry`, ZERO `native_decide`, and axioms strictly `⊆ {propext, Quot.sound, Classical.choice}`:
- `25` monolithic `checkFourierCut cert = true` shards (`C03..C14, C18, C19, C26, C28, C30, C34..C38, C40, C42, C44`)
- `2` sharded `S₄`-Lagrange coupled cuts (`C20` + `C21`, sharing `9` parallel `S4/*.olean` shards)
- `12` per-cell exact-retilt `w1d` shards (`C17, C22..C25, C27, C29, C31..C33, C39, C41`)
- `1` analytic `W₁(d) ≤ β(1-β)` cut (`C43`: `β ≥ 39/64 ⇒ β(1-β) ≤ 975/4096`)
- `5` sharded `m-BIG` (`m = 0`) cuts (`C00, C01, C02, C15, C16`, via `164` parallel `Mbig/*.olean` shards)
-/

set_option autoImplicit false

namespace YuQ9.Exterior

open YuHalf.Cert
open YuQ9.Cert
open YuQ9.Cert.LeafPolyBridge
open YuQ9.Cert.FourierEval
open YuQ9.Cert.FourierSound
open YuQ9.Fourier
open YuQ9.Exterior.ExactW1d

private lemma rat_nonneg (a : ℤ) (b : ℕ) (ha : 0 ≤ a) : 0 ≤ FourierSound.ratReal (a, b) := by
  simp only [FourierSound.ratReal]
  exact div_nonneg (by exact_mod_cast ha) (Nat.cast_nonneg b)

private lemma cut_of_cert (e : FourierCutEntry) (cert : FourierCutCert)
    (hobj : (match e.obj with | .w1d => .w1d | .coupled m => .coupled m) = cert.obj)
    (hbLo : e.bLo = cert.bLo) (hbHi : e.bHi = cert.bHi)
    (hvLo : e.vLo = cert.vLo) (hvHi : e.vHi = cert.vHi)
    (huGlob : e.uGlob = cert.uGlob) (hgB : e.gB = cert.gB) (hgV : e.gV = cert.gV)
    (hchk : checkFourierCut cert = true) :
    FourierCutValid e := by
  intro ι _ _ S hBlo hBhi hVlo hVhi
  have h1 := checkFourierCut_sound_section S
    (by simpa [hbLo, ratReal_eq] using hBlo) (by simpa [hbHi, ratReal_eq] using hBhi)
    (by simpa [hvLo, ratReal_eq] using hVlo) (by simpa [hvHi, ratReal_eq] using hVhi) hchk
  cases ho : e.obj with
  | w1d =>
    simp only [ho] at hobj
    rw [← hobj] at h1
    simpa [hbLo, hvLo, huGlob, hgB, hgV, ratReal_eq] using h1
  | coupled m =>
    simp only [ho] at hobj
    rw [← hobj] at h1
    simpa [hbLo, hvLo, huGlob, hgB, hgV, ratReal_eq] using h1

private def bareBoundOK (bLoG vLoG gBG gVG uGlob b0 b1 v0 v1 : QPair) : CutCellCert → Prop
  | .excluded _ => True
  | .w1d (.xtildeCap uT _ _) =>
      ratReal uT + ratReal gBG * (ratReal b0 - ratReal bLoG) + ratReal gVG * (ratReal v0 - ratReal vLoG) +
      max (ratReal gBG - 2 * ratReal b0) 0 * (ratReal b1 - ratReal b0) +
      max (ratReal gVG - 1) 0 * (ratReal v1 - ratReal v0) ≤ ratReal uGlob
  | .w1d (.xtildeVCap uTV _ _) =>
      ratReal uTV + ratReal gBG * (ratReal b0 - ratReal bLoG) + ratReal gVG * (ratReal v0 - ratReal vLoG) +
      max (ratReal gBG) 0 * (ratReal b1 - ratReal b0) +
      max (ratReal gVG - 1) 0 * (ratReal v1 - ratReal v0) ≤ ratReal uGlob
  | _ => False

private lemma bare_cell_sound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : FourierSection ι) (bLoG vLoG gBG gVG uGlob b0 b1 v0 v1 : QPair)
    (hb0_ok : qOk b0 = true) (hb1_ok : qOk b1 = true)
    (hv0_ok : qOk v0 = true) (hv1_ok : qOk v1 = true)
    (hb0_nn : 0 ≤ ratReal b0) (hv0_nn : 0 ≤ ratReal v0)
    (hB0 : ratReal b0 ≤ S.β) (hB1 : S.β ≤ ratReal b1)
    (hV0 : ratReal v0 ≤ S.v) (hV1 : S.v ≤ ratReal v1)
    (cell : CutCellCert)
    (hchk : (match cell with
      | .excluded ce => checkCellExcl b0 b1 v0 v1 ce
      | .w1d .triv => true
      | .w1d (.xtildeCap uT _ tail) =>
          if qLe (trivXtildeMaxQ b0 b1 v0 v1) uT then true
          else checkXtildeExclLoop b0 b1 v0 v1 uT (trivXtildeMaxQ b0 b1 v0 v1) tail
      | .w1d (.xtildeVCap uTV _ tail) =>
          if qLe (trivXtildeVMaxQ b0 b1 v0 v1) uTV then true
          else checkXtildeVExclLoop b0 b1 v0 v1 uTV (trivXtildeVMaxQ b0 b1 v0 v1) tail
      | _ => false) = true)
    (hCorn : bareBoundOK bLoG vLoG gBG gVG uGlob b0 b1 v0 v1 cell) :
    S.W1d + ratReal gBG * (S.β - ratReal bLoG) + ratReal gVG * (S.v - ratReal vLoG) ≤ ratReal uGlob := by
  cases cell with
  | excluded ce => exact (checkCellExcl_sound S hB0 hB1 hV0 hV1 hchk).elim
  | w1d cw =>
    cases cw with
    | xtildeCap uT _ tail =>
      exact xtilde_retilt S _ _ _ _ _ _ _ _ _ _ hB0 hB1 hV0 hV1
        (xtildeCap_exact S hb0_ok hb1_ok hv0_ok hv1_ok hb0_nn hv0_nn hB0 hB1 hV0 hV1 hchk) hCorn
    | xtildeVCap uTV _ tail =>
      exact xtildeV_retilt S _ _ _ _ _ _ _ _ _ _ hB0 hB1 hV0 hV1
        (xtildeVCap_exact S hb0_ok hb1_ok hv0_ok hv1_ok hb0_nn hv0_nn hB0 hB1 hV0 hV1 hchk) hCorn
    | _ => exact hCorn.elim
  | _ => exact hCorn.elim

private lemma bare_cap_eq (u : QPair) {bLoG vLoG gBG gVG uGlob b0 b1 v0 v1 : QPair}
    (cell : CutCellCert)
    (htag : match cell with | .w1d (.xtildeVCap uTV _ _) => uTV == u | _ => false)
    (h : ratReal u + ratReal gBG * (ratReal b0 - ratReal bLoG) + ratReal gVG * (ratReal v0 - ratReal vLoG) +
      max (ratReal gBG) 0 * (ratReal b1 - ratReal b0) +
      max (ratReal gVG - 1) 0 * (ratReal v1 - ratReal v0) ≤ ratReal uGlob) :
    bareBoundOK bLoG vLoG gBG gVG uGlob b0 b1 v0 v1 cell := by
  cases cell with
  | w1d cw =>
    cases cw with
    | xtildeVCap uTV _ _ => have hu : uTV = u := eq_of_beq htag; subst hu; exact h
    | _ => simp at htag
  | _ => simp at htag

private lemma bare_xcap_eq (u : QPair) {bLoG vLoG gBG gVG uGlob b0 b1 v0 v1 : QPair}
    (cell : CutCellCert)
    (htag : match cell with | .w1d (.xtildeCap uT _ _) => uT == u | _ => false)
    (h : ratReal u + ratReal gBG * (ratReal b0 - ratReal bLoG) + ratReal gVG * (ratReal v0 - ratReal vLoG) +
      max (ratReal gBG - 2 * ratReal b0) 0 * (ratReal b1 - ratReal b0) +
      max (ratReal gVG - 1) 0 * (ratReal v1 - ratReal v0) ≤ ratReal uGlob) :
    bareBoundOK bLoG vLoG gBG gVG uGlob b0 b1 v0 v1 cell := by
  cases cell with
  | w1d cw =>
    cases cw with
    | xtildeCap uT _ _ => have hu : uT = u := eq_of_beq htag; subst hu; exact h
    | _ => simp at htag
  | _ => simp at htag

private lemma bare_excl_ok {bLoG vLoG gBG gVG uGlob b0 b1 v0 v1 : QPair}
    (cell : CutCellCert)
    (htag : match cell with | .excluded _ => true | _ => false) :
    bareBoundOK bLoG vLoG gBG gVG uGlob b0 b1 v0 v1 cell := by
  cases cell with
  | excluded _ => trivial
  | _ => simp at htag

private lemma coupled_cell_retilt {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : FourierSection ι) {bLoG vLoG gBG gVG uGlob mQ b0 b1 v0 v1 s4Min uTV : QPair}
    {kCerts : List Cos2PiKCert} {tail : List XtildeVExclPanel}
    (hb0_ok : qOk b0 = true) (hb1_ok : qOk b1 = true)
    (hv0_ok : qOk v0 = true) (hv1_ok : qOk v1 = true)
    (hb0_nn : 0 ≤ ratReal b0) (hv0_nn : 0 ≤ ratReal v0) (hm_nn : 0 ≤ ratReal mQ)
    (hB0 : ratReal b0 ≤ S.β) (hB1 : S.β ≤ ratReal b1)
    (hV0 : ratReal v0 ≤ S.v) (hV1 : S.v ≤ ratReal v1)
    (hcos : checkCos2Pi b0 b1 v0 v1 s4Min false kCerts = true)
    (hxv : (if qLe (trivXtildeVMaxQ b0 b1 v0 v1) uTV then true
      else checkXtildeVExclLoop b0 b1 v0 v1 uTV (trivXtildeVMaxQ b0 b1 v0 v1) tail) = true)
    (hCorn : ratReal mQ * ratReal uTV - 2 * ratReal s4Min +
      ratReal gBG * (ratReal b0 - ratReal bLoG) + ratReal gVG * (ratReal v0 - ratReal vLoG) +
      max (ratReal gBG) 0 * (ratReal b1 - ratReal b0) +
      max (ratReal gVG - ratReal mQ) 0 * (ratReal v1 - ratReal v0) ≤ ratReal uGlob) :
    ratReal mQ * S.W1d - 2 * S.S4c +
      ratReal gBG * (S.β - ratReal bLoG) + ratReal gVG * (S.v - ratReal vLoG) ≤ ratReal uGlob := by
  have hs4 : ratReal s4Min ≤ S.S4c := by simpa using checkCos2Pi_sound S hcos hB0 hB1 hV0 hV1
  have hw := xtildeVCap_exact S hb0_ok hb1_ok hv0_ok hv1_ok hb0_nn hv0_nn hB0 hB1 hV0 hV1 hxv
  have hmw : ratReal mQ * (S.W1d + (S.v - ratReal v0)) ≤ ratReal mQ * ratReal uTV :=
    mul_le_mul_of_nonneg_left hw hm_nn
  have hdb : 0 ≤ S.β - ratReal b0 := by linarith
  have hdb1 : S.β - ratReal b0 ≤ ratReal b1 - ratReal b0 := by linarith
  have hdv : 0 ≤ S.v - ratReal v0 := by linarith
  have hdv1 : S.v - ratReal v0 ≤ ratReal v1 - ratReal v0 := by linarith
  have h1 : ratReal gBG * (S.β - ratReal b0) ≤ max (ratReal gBG) 0 * (ratReal b1 - ratReal b0) :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) hdb).trans
      (mul_le_mul_of_nonneg_left hdb1 (le_max_right _ _))
  have h2 : (ratReal gVG - ratReal mQ) * (S.v - ratReal v0) ≤
      max (ratReal gVG - ratReal mQ) 0 * (ratReal v1 - ratReal v0) :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) hdv).trans
      (mul_le_mul_of_nonneg_left hdv1 (le_max_right _ _))
  linarith

private lemma cut_00_ok : FourierCutValid ⟨(21, 64), (45, 128), (377, 640), (203, 320), .w1d, (59, 1000), (21, 32), (1, 1)⟩ := by
  intro ι _ _ S hBlo hBhi hVlo hVhi
  exact xtilde_retilt S _ _ _ _ _ _ _ _ _ _ hBlo hBhi hVlo hVhi
    (xtildeCap_exact S rfl rfl rfl rfl (rat_nonneg _ _ (by omega)) (rat_nonneg _ _ (by omega)) hBlo hBhi hVlo hVhi HighRhoFourierCut.C00.c00_ok)
    (by unfold HighRhoFourierCut.C00.c00_uT Base97Sound.ratReal FourierSound.ratReal; norm_num)

private lemma cut_01_ok : FourierCutValid ⟨(3, 8), (51, 128), (87, 160), (377, 640), .w1d, (17, 100), (3, 4), (1, 1)⟩ := by
  intro ι _ _ S hBlo hBhi hVlo hVhi
  exact xtilde_retilt S _ _ _ _ _ _ _ _ _ _ hBlo hBhi hVlo hVhi
    (xtildeCap_exact S rfl rfl rfl rfl (rat_nonneg _ _ (by omega)) (rat_nonneg _ _ (by omega)) hBlo hBhi hVlo hVhi HighRhoFourierCut.C01.c00_ok)
    (by unfold HighRhoFourierCut.C01.c00_uT Base97Sound.ratReal FourierSound.ratReal; norm_num)

private lemma cut_02_ok : FourierCutValid ⟨(51, 128), (27, 64), (87, 160), (145, 256), .w1d, (301749, 2048000), (51, 64), (1, 1)⟩ := by
  intro ι _ _ S hBlo hBhi hVlo hVhi
  change S.W1d + ratReal (51, 64) * (S.β - ratReal (51, 128)) + ratReal (1, 1) * (S.v - ratReal (87, 160)) ≤ ratReal (301749, 2048000)
  refine split_interval (m := ratReal (105, 256)) hBlo hBhi (fun hB0 hB1 => ?_) (fun hB0 hB1 => ?_)
  · refine split_interval (m := ratReal (1421, 2560)) hVlo hVhi (fun hV0 hV1 => ?_) (fun hV0 hV1 => ?_)
    · exact xtilde_retilt S _ _ _ _ _ _ _ _ _ _ hB0 hB1 hV0 hV1
        (xtildeCap_exact S rfl rfl rfl rfl (rat_nonneg _ _ (by omega)) (rat_nonneg _ _ (by omega)) hB0 hB1 hV0 hV1 HighRhoFourierCut.C02.c00_ok)
        (by unfold HighRhoFourierCut.C02.c00_uT Base97Sound.ratReal FourierSound.ratReal; norm_num)
    · exact xtilde_retilt S _ _ _ _ _ _ _ _ _ _ hB0 hB1 hV0 hV1
        (xtildeCap_exact S rfl rfl rfl rfl (rat_nonneg _ _ (by omega)) (rat_nonneg _ _ (by omega)) hB0 hB1 hV0 hV1 HighRhoFourierCut.C02.c01_ok)
        (by unfold HighRhoFourierCut.C02.c01_uT Base97Sound.ratReal FourierSound.ratReal; norm_num)
  · refine split_interval (m := ratReal (1421, 2560)) hVlo hVhi (fun hV0 hV1 => ?_) (fun hV0 hV1 => ?_)
    · exact xtilde_retilt S _ _ _ _ _ _ _ _ _ _ hB0 hB1 hV0 hV1
        (xtildeCap_exact S rfl rfl rfl rfl (rat_nonneg _ _ (by omega)) (rat_nonneg _ _ (by omega)) hB0 hB1 hV0 hV1 HighRhoFourierCut.C02.c10_ok)
        (by unfold HighRhoFourierCut.C02.c10_uT Base97Sound.ratReal FourierSound.ratReal; norm_num)
    · exact (checkCellExcl_sound S hB0 hB1 hV0 hV1 HighRhoFourierCut.C02.c11_ok).elim

private lemma cut_03_ok : FourierCutValid ⟨(141, 256), (9, 16), (1131, 2560), (29, 64), .coupled (0, 1), ((-49827), 262144), (0, 1), (0, 1)⟩ :=
  cut_of_cert _ HighRhoFourierCut.C03.cert rfl rfl rfl rfl rfl rfl rfl rfl HighRhoFourierCut.C03.cert_ok

private lemma cut_04_ok : FourierCutValid ⟨(135, 256), (69, 128), (1189, 2560), (609, 1280), .coupled (0, 1), ((-13657), 65536), (0, 1), (0, 1)⟩ :=
  cut_of_cert _ HighRhoFourierCut.C04.cert rfl rfl rfl rfl rfl rfl rfl rfl HighRhoFourierCut.C04.cert_ok

private lemma cut_05_ok : FourierCutValid ⟨(69, 128), (9, 16), (29, 64), (609, 1280), .coupled (0, 1), ((-26093), 131072), (0, 1), (0, 1)⟩ :=
  cut_of_cert _ HighRhoFourierCut.C05.cert rfl rfl rfl rfl rfl rfl rfl rfl HighRhoFourierCut.C05.cert_ok

private lemma cut_06_ok : FourierCutValid ⟨(81, 128), (165, 256), (87, 256), (29, 80), .coupled (0, 1), ((-27105), 262144), (0, 1), (0, 1)⟩ :=
  cut_of_cert _ HighRhoFourierCut.C06.cert rfl rfl rfl rfl rfl rfl rfl rfl HighRhoFourierCut.C06.cert_ok

private lemma cut_07_ok : FourierCutValid ⟨(75, 128), (153, 256), (203, 512), (261, 640), .coupled (0, 1), ((-19217), 131072), (0, 1), (0, 1)⟩ :=
  cut_of_cert _ HighRhoFourierCut.C07.cert rfl rfl rfl rfl rfl rfl rfl rfl HighRhoFourierCut.C07.cert_ok

private lemma cut_08_ok : FourierCutValid ⟨(153, 256), (39, 64), (493, 1280), (261, 640), .coupled (0, 1), ((-36597), 262144), (0, 1), (0, 1)⟩ :=
  cut_of_cert _ HighRhoFourierCut.C08.cert rfl rfl rfl rfl rfl rfl rfl rfl HighRhoFourierCut.C08.cert_ok

private lemma cut_09_ok : FourierCutValid ⟨(9, 16), (147, 256), (1073, 2560), (551, 1280), .coupled (0, 1), ((-42321), 262144), (0, 1), (0, 1)⟩ :=
  cut_of_cert _ HighRhoFourierCut.C09.cert rfl rfl rfl rfl rfl rfl rfl rfl HighRhoFourierCut.C09.cert_ok

private lemma cut_10_ok : FourierCutValid ⟨(147, 256), (75, 128), (261, 640), (551, 1280), .coupled (0, 1), ((-20171), 131072), (0, 1), (0, 1)⟩ :=
  cut_of_cert _ HighRhoFourierCut.C10.cert rfl rfl rfl rfl rfl rfl rfl rfl HighRhoFourierCut.C10.cert_ok

private lemma cut_11_ok : FourierCutValid ⟨(9, 16), (147, 256), (551, 1280), (29, 64), .coupled (0, 1), ((-23775), 131072), (0, 1), (0, 1)⟩ :=
  cut_of_cert _ HighRhoFourierCut.C11.cert rfl rfl rfl rfl rfl rfl rfl rfl HighRhoFourierCut.C11.cert_ok

private lemma cut_12_ok : FourierCutValid ⟨(75, 128), (153, 256), (261, 640), (1073, 2560), .coupled (0, 1), ((-1351), 8192), (0, 1), (0, 1)⟩ :=
  cut_of_cert _ HighRhoFourierCut.C12.cert rfl rfl rfl rfl rfl rfl rfl rfl HighRhoFourierCut.C12.cert_ok

private lemma cut_13_ok : FourierCutValid ⟨(39, 64), (81, 128), (29, 80), (493, 1280), .coupled (0, 1), ((-7493), 65536), (0, 1), (0, 1)⟩ :=
  cut_of_cert _ HighRhoFourierCut.C13.cert rfl rfl rfl rfl rfl rfl rfl rfl HighRhoFourierCut.C13.cert_ok

private lemma cut_14_ok : FourierCutValid ⟨(21, 32), (171, 256), (203, 640), (841, 2560), .coupled (0, 1), ((-14615461), 335544320), (39, 8), (39, 8)⟩ :=
  cut_of_cert _ HighRhoFourierCut.C14.cert rfl rfl rfl rfl rfl rfl rfl rfl HighRhoFourierCut.C14.cert_ok

private lemma cut_15_ok : FourierCutValid ⟨(9, 32), (21, 64), (87, 160), (203, 320), .w1d, (183, 1000), (9, 16), (1, 1)⟩ := by
  intro ι _ _ S hBlo hBhi hVlo hVhi
  exact xtilde_retilt S _ _ _ _ _ _ _ _ _ _ hBlo hBhi hVlo hVhi
    (xtildeCap_exact S rfl rfl rfl rfl (rat_nonneg _ _ (by omega)) (rat_nonneg _ _ (by omega)) hBlo hBhi hVlo hVhi HighRhoFourierCut.C15.c00_ok)
    (by unfold HighRhoFourierCut.C15.c00_uT Base97Sound.ratReal FourierSound.ratReal; norm_num)

private lemma cut_16_ok : FourierCutValid ⟨(21, 64), (3, 8), (87, 160), (377, 640), .w1d, (201, 1000), (21, 32), (1, 1)⟩ := by
  intro ι _ _ S hBlo hBhi hVlo hVhi
  exact xtilde_retilt S _ _ _ _ _ _ _ _ _ _ hBlo hBhi hVlo hVhi
    (xtildeCap_exact S rfl rfl rfl rfl (rat_nonneg _ _ (by omega)) (rat_nonneg _ _ (by omega)) hBlo hBhi hVlo hVhi HighRhoFourierCut.C16.c00_ok)
    (by unfold HighRhoFourierCut.C16.c00_uT Base97Sound.ratReal FourierSound.ratReal; norm_num)

private lemma cut_17_ok : FourierCutValid ⟨(69, 128), (141, 256), (551, 1280), (1131, 2560), .w1d, (360371, 4096000), (69, 64), (1, 1)⟩ := by
  intro ι _ _ S hBlo hBhi hVlo hVhi
  change S.W1d + ratReal (69, 64) * (S.β - ratReal (69, 128)) + ratReal (1, 1) * (S.v - ratReal (551, 1280)) ≤ ratReal (360371, 4096000)
  refine split_interval (m := ratReal (279, 512)) hBlo hBhi (fun hB0 hB1 => ?_) (fun hB0 hB1 => ?_)
  · refine split_interval (m := ratReal (2233, 5120)) hVlo hVhi (fun hV0 hV1 => ?_) (fun hV0 hV1 => ?_)
    · exact bare_cell_sound S (69, 128) (551, 1280) (69, 64) (1, 1) (360371, 4096000) (69, 128) (279, 512) (551, 1280) (2233, 5120) rfl rfl rfl rfl (rat_nonneg _ _ (by omega)) (rat_nonneg _ _ (by omega)) hB0 hB1 hV0 hV1 (HighRhoFourierCut.C17.cellAt 0 0) HighRhoFourierCut.C17.c00_ok (bare_cap_eq (81, 1000) _ rfl (by unfold FourierSound.ratReal; norm_num))
    · exact bare_cell_sound S (69, 128) (551, 1280) (69, 64) (1, 1) (360371, 4096000) (69, 128) (279, 512) (2233, 5120) (1131, 2560) rfl rfl rfl rfl (rat_nonneg _ _ (by omega)) (rat_nonneg _ _ (by omega)) hB0 hB1 hV0 hV1 (HighRhoFourierCut.C17.cellAt 0 1) HighRhoFourierCut.C17.c01_ok (bare_cap_eq (19, 250) _ rfl (by unfold FourierSound.ratReal; norm_num))
  · refine split_interval (m := ratReal (2233, 5120)) hVlo hVhi (fun hV0 hV1 => ?_) (fun hV0 hV1 => ?_)
    · exact bare_cell_sound S (69, 128) (551, 1280) (69, 64) (1, 1) (360371, 4096000) (279, 512) (141, 256) (551, 1280) (2233, 5120) rfl rfl rfl rfl (rat_nonneg _ _ (by omega)) (rat_nonneg _ _ (by omega)) hB0 hB1 hV0 hV1 (HighRhoFourierCut.C17.cellAt 1 0) HighRhoFourierCut.C17.c10_ok (bare_cap_eq (49, 1000) _ rfl (by unfold FourierSound.ratReal; norm_num))
    · exact bare_cell_sound S (69, 128) (551, 1280) (69, 64) (1, 1) (360371, 4096000) (279, 512) (141, 256) (2233, 5120) (1131, 2560) rfl rfl rfl rfl (rat_nonneg _ _ (by omega)) (rat_nonneg _ _ (by omega)) hB0 hB1 hV0 hV1 (HighRhoFourierCut.C17.cellAt 1 1) HighRhoFourierCut.C17.c11_ok (bare_cap_eq (43, 1000) _ rfl (by unfold FourierSound.ratReal; norm_num))

private lemma cut_18_ok : FourierCutValid ⟨(69, 128), (141, 256), (1131, 2560), (29, 64), .coupled (0, 1), ((-46501), 262144), (0, 1), (0, 1)⟩ :=
  cut_of_cert _ HighRhoFourierCut.C18.cert rfl rfl rfl rfl rfl rfl rfl rfl HighRhoFourierCut.C18.cert_ok

private lemma cut_19_ok : FourierCutValid ⟨(69, 128), (141, 256), (1131, 2560), (29, 64), .coupled (7, 2), (51399, 1048576), (0, 1), (9, 2)⟩ :=
  cut_of_cert _ HighRhoFourierCut.C19.cert rfl rfl rfl rfl rfl rfl rfl rfl HighRhoFourierCut.C19.cert_ok

private lemma cut_20_ok : FourierCutValid ⟨(141, 256), (9, 16), (551, 1280), (1131, 2560), .coupled (2, 5), ((-24059), 163840), (0, 1), (11, 8)⟩ := by
  intro ι _ _ S hBlo hBhi hVlo hVhi
  change ratReal (2, 5) * S.W1d - 2 * S.S4c + ratReal (0, 1) * (S.β - ratReal (141, 256)) + ratReal (11, 8) * (S.v - ratReal (551, 1280)) ≤ ratReal (-24059, 163840)
  refine split_interval (m := ratReal (285, 512)) hBlo hBhi (fun hB0 hB1 => ?_) (fun hB0 hB1 => ?_)
  · refine split_interval (m := ratReal (2233, 5120)) hVlo hVhi (fun hV0 hV1 => ?_) (fun hV0 hV1 => ?_)
    · exact coupled_cell_retilt S rfl rfl rfl rfl (rat_nonneg _ _ (by omega)) (rat_nonneg _ _ (by omega)) (rat_nonneg _ _ (by omega)) hB0 hB1 hV0 hV1 HighRhoFourierCut.C20.c00_cos_ok HighRhoFourierCut.C20.c00_xv_ok (by unfold HighRhoFourierCut.C20.c00_s4Min HighRhoFourierCut.C20.c00_uTV FourierSound.ratReal; norm_num)
    · exact coupled_cell_retilt S rfl rfl rfl rfl (rat_nonneg _ _ (by omega)) (rat_nonneg _ _ (by omega)) (rat_nonneg _ _ (by omega)) hB0 hB1 hV0 hV1 HighRhoFourierCut.C20.c01_cos_ok HighRhoFourierCut.C20.c01_xv_ok (by unfold HighRhoFourierCut.C20.c01_s4Min HighRhoFourierCut.C20.c01_uTV FourierSound.ratReal; norm_num)
  · refine split_interval (m := ratReal (2233, 5120)) hVlo hVhi (fun hV0 hV1 => ?_) (fun hV0 hV1 => ?_)
    · exact coupled_cell_retilt S rfl rfl rfl rfl (rat_nonneg _ _ (by omega)) (rat_nonneg _ _ (by omega)) (rat_nonneg _ _ (by omega)) hB0 hB1 hV0 hV1 HighRhoFourierCut.C20.c10_cos_ok HighRhoFourierCut.C20.c10_xv_ok (by unfold HighRhoFourierCut.C20.c10_s4Min HighRhoFourierCut.C20.c10_uTV FourierSound.ratReal; norm_num)
    · exact coupled_cell_retilt S rfl rfl rfl rfl (rat_nonneg _ _ (by omega)) (rat_nonneg _ _ (by omega)) (rat_nonneg _ _ (by omega)) hB0 hB1 hV0 hV1 HighRhoFourierCut.C20.c11_cos_ok HighRhoFourierCut.C20.c11_xv_ok (by unfold HighRhoFourierCut.C20.c11_s4Min HighRhoFourierCut.C20.c11_uTV FourierSound.ratReal; norm_num)

private lemma cut_21_ok : FourierCutValid ⟨(141, 256), (9, 16), (551, 1280), (1131, 2560), .coupled (7, 5), ((-8789347), 81920000), (0, 1), (0, 1)⟩ := by
  intro ι _ _ S hBlo hBhi hVlo hVhi
  change ratReal (7, 5) * S.W1d - 2 * S.S4c + ratReal (0, 1) * (S.β - ratReal (141, 256)) + ratReal (0, 1) * (S.v - ratReal (551, 1280)) ≤ ratReal (-8789347, 81920000)
  refine split_interval (m := ratReal (285, 512)) hBlo hBhi (fun hB0 hB1 => ?_) (fun hB0 hB1 => ?_)
  · refine split_interval (m := ratReal (2233, 5120)) hVlo hVhi (fun hV0 hV1 => ?_) (fun hV0 hV1 => ?_)
    · exact coupled_cell_retilt S rfl rfl rfl rfl (rat_nonneg _ _ (by omega)) (rat_nonneg _ _ (by omega)) (rat_nonneg _ _ (by omega)) hB0 hB1 hV0 hV1 HighRhoFourierCut.C20.c00_cos_ok HighRhoFourierCut.C20.c00_xv_ok (by unfold HighRhoFourierCut.C20.c00_s4Min HighRhoFourierCut.C20.c00_uTV FourierSound.ratReal; norm_num)
    · exact coupled_cell_retilt S rfl rfl rfl rfl (rat_nonneg _ _ (by omega)) (rat_nonneg _ _ (by omega)) (rat_nonneg _ _ (by omega)) hB0 hB1 hV0 hV1 HighRhoFourierCut.C20.c01_cos_ok HighRhoFourierCut.C20.c01_xv_ok (by unfold HighRhoFourierCut.C20.c01_s4Min HighRhoFourierCut.C20.c01_uTV FourierSound.ratReal; norm_num)
  · refine split_interval (m := ratReal (2233, 5120)) hVlo hVhi (fun hV0 hV1 => ?_) (fun hV0 hV1 => ?_)
    · exact coupled_cell_retilt S rfl rfl rfl rfl (rat_nonneg _ _ (by omega)) (rat_nonneg _ _ (by omega)) (rat_nonneg _ _ (by omega)) hB0 hB1 hV0 hV1 HighRhoFourierCut.C20.c10_cos_ok HighRhoFourierCut.C20.c10_xv_ok (by unfold HighRhoFourierCut.C20.c10_s4Min HighRhoFourierCut.C20.c10_uTV FourierSound.ratReal; norm_num)
    · exact coupled_cell_retilt S rfl rfl rfl rfl (rat_nonneg _ _ (by omega)) (rat_nonneg _ _ (by omega)) (rat_nonneg _ _ (by omega)) hB0 hB1 hV0 hV1 HighRhoFourierCut.C20.c11_cos_ok HighRhoFourierCut.C20.c11_xv_ok (by unfold HighRhoFourierCut.C20.c11_s4Min HighRhoFourierCut.C20.c11_uTV FourierSound.ratReal; norm_num)

private lemma cut_22_ok : FourierCutValid ⟨(63, 128), (129, 256), (609, 1280), (1247, 2560), .w1d, (298057, 4096000), (63, 64), (1, 1)⟩ := by
  intro ι _ _ S hBlo hBhi hVlo hVhi
  change S.W1d + ratReal (63, 64) * (S.β - ratReal (63, 128)) + ratReal (1, 1) * (S.v - ratReal (609, 1280)) ≤ ratReal (298057, 4096000)
  refine split_interval (m := ratReal (255, 512)) hBlo hBhi (fun hB0 hB1 => ?_) (fun hB0 hB1 => ?_)
  · refine split_interval (m := ratReal (493, 1024)) hVlo hVhi (fun hV0 hV1 => ?_) (fun hV0 hV1 => ?_)
    · exact bare_cell_sound S (63, 128) (609, 1280) (63, 64) (1, 1) (298057, 4096000) (63, 128) (255, 512) (609, 1280) (493, 1024) rfl rfl rfl rfl (rat_nonneg _ _ (by omega)) (rat_nonneg _ _ (by omega)) hB0 hB1 hV0 hV1 (HighRhoFourierCut.C22.cellAt 0 0) HighRhoFourierCut.C22.c00_ok (bare_cap_eq (67, 1000) _ rfl (by unfold FourierSound.ratReal; norm_num))
    · exact bare_cell_sound S (63, 128) (609, 1280) (63, 64) (1, 1) (298057, 4096000) (63, 128) (255, 512) (493, 1024) (1247, 2560) rfl rfl rfl rfl (rat_nonneg _ _ (by omega)) (rat_nonneg _ _ (by omega)) hB0 hB1 hV0 hV1 (HighRhoFourierCut.C22.cellAt 0 1) HighRhoFourierCut.C22.c01_ok (bare_cap_eq (51, 1000) _ rfl (by unfold FourierSound.ratReal; norm_num))
  · refine split_interval (m := ratReal (493, 1024)) hVlo hVhi (fun hV0 hV1 => ?_) (fun hV0 hV1 => ?_)
    · exact bare_cell_sound S (63, 128) (609, 1280) (63, 64) (1, 1) (298057, 4096000) (255, 512) (129, 256) (609, 1280) (493, 1024) rfl rfl rfl rfl (rat_nonneg _ _ (by omega)) (rat_nonneg _ _ (by omega)) hB0 hB1 hV0 hV1 (HighRhoFourierCut.C22.cellAt 1 0) HighRhoFourierCut.C22.c10_ok (bare_cap_eq (1, 20) _ rfl (by unfold FourierSound.ratReal; norm_num))
    · exact bare_cell_sound S (63, 128) (609, 1280) (63, 64) (1, 1) (298057, 4096000) (255, 512) (129, 256) (493, 1024) (1247, 2560) rfl rfl rfl rfl (rat_nonneg _ _ (by omega)) (rat_nonneg _ _ (by omega)) hB0 hB1 hV0 hV1 (HighRhoFourierCut.C22.cellAt 1 1) HighRhoFourierCut.C22.c11_ok (bare_cap_eq (11, 250) _ rfl (by unfold FourierSound.ratReal; norm_num))

private lemma cut_23_ok : FourierCutValid ⟨(63, 128), (129, 256), (1247, 2560), (319, 640), .w1d, (1, 20), (0, 1), (0, 1)⟩ := by
  intro ι _ _ S hBlo hBhi hVlo hVhi
  change S.W1d + ratReal (0, 1) * (S.β - ratReal (63, 128)) + ratReal (0, 1) * (S.v - ratReal (1247, 2560)) ≤ ratReal (1, 20)
  refine split_interval (m := ratReal (255, 512)) hBlo hBhi (fun hB0 hB1 => ?_) (fun hB0 hB1 => ?_)
  · refine split_interval (m := ratReal (2523, 5120)) hVlo hVhi (fun hV0 hV1 => ?_) (fun hV0 hV1 => ?_)
    · exact bare_cell_sound S (63, 128) (1247, 2560) (0, 1) (0, 1) (1, 20) (63, 128) (255, 512) (1247, 2560) (2523, 5120) rfl rfl rfl rfl (rat_nonneg _ _ (by omega)) (rat_nonneg _ _ (by omega)) hB0 hB1 hV0 hV1 (HighRhoFourierCut.C23.cellAt 0 0) HighRhoFourierCut.C23.c00_ok (bare_cap_eq (9, 200) _ rfl (by unfold FourierSound.ratReal; norm_num))
    · exact bare_cell_sound S (63, 128) (1247, 2560) (0, 1) (0, 1) (1, 20) (63, 128) (255, 512) (2523, 5120) (319, 640) rfl rfl rfl rfl (rat_nonneg _ _ (by omega)) (rat_nonneg _ _ (by omega)) hB0 hB1 hV0 hV1 (HighRhoFourierCut.C23.cellAt 0 1) HighRhoFourierCut.C23.c01_ok (bare_cap_eq (1, 20) _ rfl (by unfold FourierSound.ratReal; norm_num))
  · refine split_interval (m := ratReal (2523, 5120)) hVlo hVhi (fun hV0 hV1 => ?_) (fun hV0 hV1 => ?_)
    · exact bare_cell_sound S (63, 128) (1247, 2560) (0, 1) (0, 1) (1, 20) (255, 512) (129, 256) (1247, 2560) (2523, 5120) rfl rfl rfl rfl (rat_nonneg _ _ (by omega)) (rat_nonneg _ _ (by omega)) hB0 hB1 hV0 hV1 (HighRhoFourierCut.C23.cellAt 1 0) HighRhoFourierCut.C23.c10_ok (bare_cap_eq (49, 1000) _ rfl (by unfold FourierSound.ratReal; norm_num))
    · exact bare_cell_sound S (63, 128) (1247, 2560) (0, 1) (0, 1) (1, 20) (255, 512) (129, 256) (2523, 5120) (319, 640) rfl rfl rfl rfl (rat_nonneg _ _ (by omega)) (rat_nonneg _ _ (by omega)) hB0 hB1 hV0 hV1 (HighRhoFourierCut.C23.cellAt 1 1) HighRhoFourierCut.C23.c11_ok (bare_cap_eq (33, 1000) _ rfl (by unfold FourierSound.ratReal; norm_num))

private lemma cut_24_ok : FourierCutValid ⟨(129, 256), (33, 64), (609, 1280), (1247, 2560), .w1d, (17, 250), (0, 1), (0, 1)⟩ := by
  intro ι _ _ S hBlo hBhi hVlo hVhi
  change S.W1d + ratReal (0, 1) * (S.β - ratReal (129, 256)) + ratReal (0, 1) * (S.v - ratReal (609, 1280)) ≤ ratReal (17, 250)
  refine split_interval (m := ratReal (261, 512)) hBlo hBhi (fun hB0 hB1 => ?_) (fun hB0 hB1 => ?_)
  · refine split_interval (m := ratReal (493, 1024)) hVlo hVhi (fun hV0 hV1 => ?_) (fun hV0 hV1 => ?_)
    · exact bare_cell_sound S (129, 256) (609, 1280) (0, 1) (0, 1) (17, 250) (129, 256) (261, 512) (609, 1280) (493, 1024) rfl rfl rfl rfl (rat_nonneg _ _ (by omega)) (rat_nonneg _ _ (by omega)) hB0 hB1 hV0 hV1 (HighRhoFourierCut.C24.cellAt 0 0) HighRhoFourierCut.C24.c00_ok (bare_cap_eq (43, 1000) _ rfl (by unfold FourierSound.ratReal; norm_num))
    · exact bare_cell_sound S (129, 256) (609, 1280) (0, 1) (0, 1) (17, 250) (129, 256) (261, 512) (493, 1024) (1247, 2560) rfl rfl rfl rfl (rat_nonneg _ _ (by omega)) (rat_nonneg _ _ (by omega)) hB0 hB1 hV0 hV1 (HighRhoFourierCut.C24.cellAt 0 1) HighRhoFourierCut.C24.c01_ok (bare_cap_eq (37, 1000) _ rfl (by unfold FourierSound.ratReal; norm_num))
  · refine split_interval (m := ratReal (493, 1024)) hVlo hVhi (fun hV0 hV1 => ?_) (fun hV0 hV1 => ?_)
    · exact bare_cell_sound S (129, 256) (609, 1280) (0, 1) (0, 1) (17, 250) (261, 512) (33, 64) (609, 1280) (493, 1024) rfl rfl rfl rfl (rat_nonneg _ _ (by omega)) (rat_nonneg _ _ (by omega)) hB0 hB1 hV0 hV1 (HighRhoFourierCut.C24.cellAt 1 0) HighRhoFourierCut.C24.c10_ok (bare_cap_eq (9, 250) _ rfl (by unfold FourierSound.ratReal; norm_num))
    · exact bare_cell_sound S (129, 256) (609, 1280) (0, 1) (0, 1) (17, 250) (261, 512) (33, 64) (493, 1024) (1247, 2560) rfl rfl rfl rfl (rat_nonneg _ _ (by omega)) (rat_nonneg _ _ (by omega)) hB0 hB1 hV0 hV1 (HighRhoFourierCut.C24.cellAt 1 1) HighRhoFourierCut.C24.c11_ok (bare_cap_eq (17, 250) _ rfl (by unfold FourierSound.ratReal; norm_num))

private lemma cut_25_ok : FourierCutValid ⟨(129, 256), (33, 64), (1247, 2560), (319, 640), .w1d, (63, 1000), (0, 1), (1, 1)⟩ := by
  intro ι _ _ S hBlo hBhi hVlo hVhi
  change S.W1d + ratReal (0, 1) * (S.β - ratReal (129, 256)) + ratReal (1, 1) * (S.v - ratReal (1247, 2560)) ≤ ratReal (63, 1000)
  refine split_interval (m := ratReal (261, 512)) hBlo hBhi (fun hB0 hB1 => ?_) (fun hB0 hB1 => ?_)
  · refine split_interval (m := ratReal (2523, 5120)) hVlo hVhi (fun hV0 hV1 => ?_) (fun hV0 hV1 => ?_)
    · exact bare_cell_sound S (129, 256) (1247, 2560) (0, 1) (1, 1) (63, 1000) (129, 256) (261, 512) (1247, 2560) (2523, 5120) rfl rfl rfl rfl (rat_nonneg _ _ (by omega)) (rat_nonneg _ _ (by omega)) hB0 hB1 hV0 hV1 (HighRhoFourierCut.C25.cellAt 0 0) HighRhoFourierCut.C25.c00_ok (bare_cap_eq (21, 500) _ rfl (by unfold FourierSound.ratReal; norm_num))
    · exact bare_cell_sound S (129, 256) (1247, 2560) (0, 1) (1, 1) (63, 1000) (129, 256) (261, 512) (2523, 5120) (319, 640) rfl rfl rfl rfl (rat_nonneg _ _ (by omega)) (rat_nonneg _ _ (by omega)) hB0 hB1 hV0 hV1 (HighRhoFourierCut.C25.cellAt 0 1) HighRhoFourierCut.C25.c01_ok (bare_cap_eq (9, 250) _ rfl (by unfold FourierSound.ratReal; norm_num))
  · refine split_interval (m := ratReal (2523, 5120)) hVlo hVhi (fun hV0 hV1 => ?_) (fun hV0 hV1 => ?_)
    · exact bare_cell_sound S (129, 256) (1247, 2560) (0, 1) (1, 1) (63, 1000) (261, 512) (33, 64) (1247, 2560) (2523, 5120) rfl rfl rfl rfl (rat_nonneg _ _ (by omega)) (rat_nonneg _ _ (by omega)) hB0 hB1 hV0 hV1 (HighRhoFourierCut.C25.cellAt 1 0) HighRhoFourierCut.C25.c10_ok (bare_cap_eq (63, 1000) _ rfl (by unfold FourierSound.ratReal; norm_num))
    · exact bare_cell_sound S (129, 256) (1247, 2560) (0, 1) (1, 1) (63, 1000) (261, 512) (33, 64) (2523, 5120) (319, 640) rfl rfl rfl rfl (rat_nonneg _ _ (by omega)) (rat_nonneg _ _ (by omega)) hB0 hB1 hV0 hV1 (HighRhoFourierCut.C25.cellAt 1 1) HighRhoFourierCut.C25.c11_ok (bare_excl_ok _ rfl)

private lemma cut_26_ok : FourierCutValid ⟨(129, 256), (33, 64), (1247, 2560), (319, 640), .coupled (7, 2), ((-8497), 1048576), (0, 1), (9, 2)⟩ :=
  cut_of_cert _ HighRhoFourierCut.C26.cert rfl rfl rfl rfl rfl rfl rfl rfl HighRhoFourierCut.C26.cert_ok

private lemma cut_27_ok : FourierCutValid ⟨(15, 32), (123, 256), (319, 640), (261, 512), .w1d, (78329, 1024000), (15, 16), (1, 1)⟩ := by
  intro ι _ _ S hBlo hBhi hVlo hVhi
  change S.W1d + ratReal (15, 16) * (S.β - ratReal (15, 32)) + ratReal (1, 1) * (S.v - ratReal (319, 640)) ≤ ratReal (78329, 1024000)
  refine split_interval (m := ratReal (243, 512)) hBlo hBhi (fun hB0 hB1 => ?_) (fun hB0 hB1 => ?_)
  · refine split_interval (m := ratReal (2581, 5120)) hVlo hVhi (fun hV0 hV1 => ?_) (fun hV0 hV1 => ?_)
    · exact bare_cell_sound S (15, 32) (319, 640) (15, 16) (1, 1) (78329, 1024000) (15, 32) (243, 512) (319, 640) (2581, 5120) rfl rfl rfl rfl (rat_nonneg _ _ (by omega)) (rat_nonneg _ _ (by omega)) hB0 hB1 hV0 hV1 (HighRhoFourierCut.C27.cellAt 0 0) HighRhoFourierCut.C27.c00_ok (bare_cap_eq (71, 1000) _ rfl (by unfold FourierSound.ratReal; norm_num))
    · exact bare_cell_sound S (15, 32) (319, 640) (15, 16) (1, 1) (78329, 1024000) (15, 32) (243, 512) (2581, 5120) (261, 512) rfl rfl rfl rfl (rat_nonneg _ _ (by omega)) (rat_nonneg _ _ (by omega)) hB0 hB1 hV0 hV1 (HighRhoFourierCut.C27.cellAt 0 1) HighRhoFourierCut.C27.c01_ok (bare_excl_ok _ rfl)
  · refine split_interval (m := ratReal (2581, 5120)) hVlo hVhi (fun hV0 hV1 => ?_) (fun hV0 hV1 => ?_)
    · exact bare_cell_sound S (15, 32) (319, 640) (15, 16) (1, 1) (78329, 1024000) (243, 512) (123, 256) (319, 640) (2581, 5120) rfl rfl rfl rfl (rat_nonneg _ _ (by omega)) (rat_nonneg _ _ (by omega)) hB0 hB1 hV0 hV1 (HighRhoFourierCut.C27.cellAt 1 0) HighRhoFourierCut.C27.c10_ok (bare_cap_eq (13, 200) _ rfl (by unfold FourierSound.ratReal; norm_num))
    · exact bare_cell_sound S (15, 32) (319, 640) (15, 16) (1, 1) (78329, 1024000) (243, 512) (123, 256) (2581, 5120) (261, 512) rfl rfl rfl rfl (rat_nonneg _ _ (by omega)) (rat_nonneg _ _ (by omega)) hB0 hB1 hV0 hV1 (HighRhoFourierCut.C27.cellAt 1 1) HighRhoFourierCut.C27.c11_ok (bare_excl_ok _ rfl)

private lemma cut_28_ok : FourierCutValid ⟨(15, 32), (123, 256), (319, 640), (261, 512), .coupled (7, 2), (21759, 262144), (2, 1), (15, 2)⟩ :=
  cut_of_cert _ HighRhoFourierCut.C28.cert rfl rfl rfl rfl rfl rfl rfl rfl HighRhoFourierCut.C28.cert_ok

private lemma cut_29_ok : FourierCutValid ⟨(123, 256), (63, 128), (319, 640), (261, 512), .w1d, (521261, 8192000), (123, 128), (1, 1)⟩ := by
  intro ι _ _ S hBlo hBhi hVlo hVhi
  change S.W1d + ratReal (123, 128) * (S.β - ratReal (123, 256)) + ratReal (1, 1) * (S.v - ratReal (319, 640)) ≤ ratReal (521261, 8192000)
  refine split_interval (m := ratReal (249, 512)) hBlo hBhi (fun hB0 hB1 => ?_) (fun hB0 hB1 => ?_)
  · refine split_interval (m := ratReal (2581, 5120)) hVlo hVhi (fun hV0 hV1 => ?_) (fun hV0 hV1 => ?_)
    · exact bare_cell_sound S (123, 256) (319, 640) (123, 128) (1, 1) (521261, 8192000) (123, 256) (249, 512) (319, 640) (2581, 5120) rfl rfl rfl rfl (rat_nonneg _ _ (by omega)) (rat_nonneg _ _ (by omega)) hB0 hB1 hV0 hV1 (HighRhoFourierCut.C29.cellAt 0 0) HighRhoFourierCut.C29.c00_ok (bare_cap_eq (29, 500) _ rfl (by unfold FourierSound.ratReal; norm_num))
    · exact bare_cell_sound S (123, 256) (319, 640) (123, 128) (1, 1) (521261, 8192000) (123, 256) (249, 512) (2581, 5120) (261, 512) rfl rfl rfl rfl (rat_nonneg _ _ (by omega)) (rat_nonneg _ _ (by omega)) hB0 hB1 hV0 hV1 (HighRhoFourierCut.C29.cellAt 0 1) HighRhoFourierCut.C29.c01_ok (bare_excl_ok _ rfl)
  · refine split_interval (m := ratReal (2581, 5120)) hVlo hVhi (fun hV0 hV1 => ?_) (fun hV0 hV1 => ?_)
    · exact bare_cell_sound S (123, 256) (319, 640) (123, 128) (1, 1) (521261, 8192000) (249, 512) (63, 128) (319, 640) (2581, 5120) rfl rfl rfl rfl (rat_nonneg _ _ (by omega)) (rat_nonneg _ _ (by omega)) hB0 hB1 hV0 hV1 (HighRhoFourierCut.C29.cellAt 1 0) HighRhoFourierCut.C29.c10_ok (bare_cap_eq (51, 1000) _ rfl (by unfold FourierSound.ratReal; norm_num))
    · exact bare_cell_sound S (123, 256) (319, 640) (123, 128) (1, 1) (521261, 8192000) (249, 512) (63, 128) (2581, 5120) (261, 512) rfl rfl rfl rfl (rat_nonneg _ _ (by omega)) (rat_nonneg _ _ (by omega)) hB0 hB1 hV0 hV1 (HighRhoFourierCut.C29.cellAt 1 1) HighRhoFourierCut.C29.c11_ok (bare_excl_ok _ rfl)

private lemma cut_30_ok : FourierCutValid ⟨(123, 256), (63, 128), (319, 640), (261, 512), .coupled (7, 2), (7863, 524288), (2, 1), (15, 2)⟩ :=
  cut_of_cert _ HighRhoFourierCut.C30.cert rfl rfl rfl rfl rfl rfl rfl rfl HighRhoFourierCut.C30.cert_ok

private lemma cut_31_ok : FourierCutValid ⟨(63, 128), (129, 256), (319, 640), (261, 512), .w1d, (37, 1000), (0, 1), (1, 1)⟩ := by
  intro ι _ _ S hBlo hBhi hVlo hVhi
  change S.W1d + ratReal (0, 1) * (S.β - ratReal (63, 128)) + ratReal (1, 1) * (S.v - ratReal (319, 640)) ≤ ratReal (37, 1000)
  refine split_interval (m := ratReal (255, 512)) hBlo hBhi (fun hB0 hB1 => ?_) (fun hB0 hB1 => ?_)
  · refine split_interval (m := ratReal (2581, 5120)) hVlo hVhi (fun hV0 hV1 => ?_) (fun hV0 hV1 => ?_)
    · exact bare_cell_sound S (63, 128) (319, 640) (0, 1) (1, 1) (37, 1000) (63, 128) (255, 512) (319, 640) (2581, 5120) rfl rfl rfl rfl (rat_nonneg _ _ (by omega)) (rat_nonneg _ _ (by omega)) hB0 hB1 hV0 hV1 (HighRhoFourierCut.C31.cellAt 0 0) HighRhoFourierCut.C31.c00_ok (bare_cap_eq (17, 500) _ rfl (by unfold FourierSound.ratReal; norm_num))
    · exact bare_cell_sound S (63, 128) (319, 640) (0, 1) (1, 1) (37, 1000) (63, 128) (255, 512) (2581, 5120) (261, 512) rfl rfl rfl rfl (rat_nonneg _ _ (by omega)) (rat_nonneg _ _ (by omega)) hB0 hB1 hV0 hV1 (HighRhoFourierCut.C31.cellAt 0 1) HighRhoFourierCut.C31.c01_ok (bare_excl_ok _ rfl)
  · refine split_interval (m := ratReal (2581, 5120)) hVlo hVhi (fun hV0 hV1 => ?_) (fun hV0 hV1 => ?_)
    · exact bare_cell_sound S (63, 128) (319, 640) (0, 1) (1, 1) (37, 1000) (255, 512) (129, 256) (319, 640) (2581, 5120) rfl rfl rfl rfl (rat_nonneg _ _ (by omega)) (rat_nonneg _ _ (by omega)) hB0 hB1 hV0 hV1 (HighRhoFourierCut.C31.cellAt 1 0) HighRhoFourierCut.C31.c10_ok (bare_cap_eq (37, 1000) _ rfl (by unfold FourierSound.ratReal; norm_num))
    · exact bare_cell_sound S (63, 128) (319, 640) (0, 1) (1, 1) (37, 1000) (255, 512) (129, 256) (2581, 5120) (261, 512) rfl rfl rfl rfl (rat_nonneg _ _ (by omega)) (rat_nonneg _ _ (by omega)) hB0 hB1 hV0 hV1 (HighRhoFourierCut.C31.cellAt 1 1) HighRhoFourierCut.C31.c11_ok (bare_excl_ok _ rfl)

private lemma cut_32_ok : FourierCutValid ⟨(33, 64), (135, 256), (29, 64), (1189, 2560), .w1d, (116823, 2048000), (33, 32), (1, 1)⟩ := by
  intro ι _ _ S hBlo hBhi hVlo hVhi
  change S.W1d + ratReal (33, 32) * (S.β - ratReal (33, 64)) + ratReal (1, 1) * (S.v - ratReal (29, 64)) ≤ ratReal (116823, 2048000)
  refine split_interval (m := ratReal (267, 512)) hBlo hBhi (fun hB0 hB1 => ?_) (fun hB0 hB1 => ?_)
  · refine split_interval (m := ratReal (2349, 5120)) hVlo hVhi (fun hV0 hV1 => ?_) (fun hV0 hV1 => ?_)
    · exact bare_cell_sound S (33, 64) (29, 64) (33, 32) (1, 1) (116823, 2048000) (33, 64) (267, 512) (29, 64) (2349, 5120) rfl rfl rfl rfl (rat_nonneg _ _ (by omega)) (rat_nonneg _ _ (by omega)) hB0 hB1 hV0 hV1 (HighRhoFourierCut.C32.cellAt 0 0) HighRhoFourierCut.C32.c00_ok (bare_cap_eq (51, 1000) _ rfl (by unfold FourierSound.ratReal; norm_num))
    · exact bare_cell_sound S (33, 64) (29, 64) (33, 32) (1, 1) (116823, 2048000) (33, 64) (267, 512) (2349, 5120) (1189, 2560) rfl rfl rfl rfl (rat_nonneg _ _ (by omega)) (rat_nonneg _ _ (by omega)) hB0 hB1 hV0 hV1 (HighRhoFourierCut.C32.cellAt 0 1) HighRhoFourierCut.C32.c01_ok (bare_cap_eq (9, 200) _ rfl (by unfold FourierSound.ratReal; norm_num))
  · refine split_interval (m := ratReal (2349, 5120)) hVlo hVhi (fun hV0 hV1 => ?_) (fun hV0 hV1 => ?_)
    · exact bare_cell_sound S (33, 64) (29, 64) (33, 32) (1, 1) (116823, 2048000) (267, 512) (135, 256) (29, 64) (2349, 5120) rfl rfl rfl rfl (rat_nonneg _ _ (by omega)) (rat_nonneg _ _ (by omega)) hB0 hB1 hV0 hV1 (HighRhoFourierCut.C32.cellAt 1 0) HighRhoFourierCut.C32.c10_ok (bare_cap_eq (11, 250) _ rfl (by unfold FourierSound.ratReal; norm_num))
    · exact bare_cell_sound S (33, 64) (29, 64) (33, 32) (1, 1) (116823, 2048000) (267, 512) (135, 256) (2349, 5120) (1189, 2560) rfl rfl rfl rfl (rat_nonneg _ _ (by omega)) (rat_nonneg _ _ (by omega)) hB0 hB1 hV0 hV1 (HighRhoFourierCut.C32.cellAt 1 1) HighRhoFourierCut.C32.c11_ok (bare_cap_eq (39, 1000) _ rfl (by unfold FourierSound.ratReal; norm_num))

private lemma cut_33_ok : FourierCutValid ⟨(33, 64), (135, 256), (1189, 2560), (609, 1280), .w1d, (13, 200), (0, 1), (0, 1)⟩ := by
  intro ι _ _ S hBlo hBhi hVlo hVhi
  change S.W1d + ratReal (0, 1) * (S.β - ratReal (33, 64)) + ratReal (0, 1) * (S.v - ratReal (1189, 2560)) ≤ ratReal (13, 200)
  refine split_interval (m := ratReal (267, 512)) hBlo hBhi (fun hB0 hB1 => ?_) (fun hB0 hB1 => ?_)
  · refine split_interval (m := ratReal (2407, 5120)) hVlo hVhi (fun hV0 hV1 => ?_) (fun hV0 hV1 => ?_)
    · exact bare_cell_sound S (33, 64) (1189, 2560) (0, 1) (0, 1) (13, 200) (33, 64) (267, 512) (1189, 2560) (2407, 5120) rfl rfl rfl rfl (rat_nonneg _ _ (by omega)) (rat_nonneg _ _ (by omega)) hB0 hB1 hV0 hV1 (HighRhoFourierCut.C33.cellAt 0 0) HighRhoFourierCut.C33.c00_ok (bare_cap_eq (1, 25) _ rfl (by unfold FourierSound.ratReal; norm_num))
    · exact bare_cell_sound S (33, 64) (1189, 2560) (0, 1) (0, 1) (13, 200) (33, 64) (267, 512) (2407, 5120) (609, 1280) rfl rfl rfl rfl (rat_nonneg _ _ (by omega)) (rat_nonneg _ _ (by omega)) hB0 hB1 hV0 hV1 (HighRhoFourierCut.C33.cellAt 0 1) HighRhoFourierCut.C33.c01_ok (bare_cap_eq (17, 500) _ rfl (by unfold FourierSound.ratReal; norm_num))
  · refine split_interval (m := ratReal (2407, 5120)) hVlo hVhi (fun hV0 hV1 => ?_) (fun hV0 hV1 => ?_)
    · exact bare_cell_sound S (33, 64) (1189, 2560) (0, 1) (0, 1) (13, 200) (267, 512) (135, 256) (1189, 2560) (2407, 5120) rfl rfl rfl rfl (rat_nonneg _ _ (by omega)) (rat_nonneg _ _ (by omega)) hB0 hB1 hV0 hV1 (HighRhoFourierCut.C33.cellAt 1 0) HighRhoFourierCut.C33.c10_ok (bare_cap_eq (33, 1000) _ rfl (by unfold FourierSound.ratReal; norm_num))
    · exact bare_cell_sound S (33, 64) (1189, 2560) (0, 1) (0, 1) (13, 200) (267, 512) (135, 256) (2407, 5120) (609, 1280) rfl rfl rfl rfl (rat_nonneg _ _ (by omega)) (rat_nonneg _ _ (by omega)) hB0 hB1 hV0 hV1 (HighRhoFourierCut.C33.cellAt 1 1) HighRhoFourierCut.C33.c11_ok (bare_cap_eq (13, 200) _ rfl (by unfold FourierSound.ratReal; norm_num))

private lemma cut_34_ok : FourierCutValid ⟨(33, 64), (135, 256), (1189, 2560), (609, 1280), .coupled (2, 5), ((-4515427), 26214400), (0, 1), (3, 2)⟩ :=
  cut_of_cert _ HighRhoFourierCut.C34.cert rfl rfl rfl rfl rfl rfl rfl rfl HighRhoFourierCut.C34.cert_ok

private lemma cut_35_ok : FourierCutValid ⟨(135, 256), (69, 128), (29, 64), (1189, 2560), .coupled (4, 5), ((-3491289), 26214400), (0, 1), (15, 8)⟩ :=
  cut_of_cert _ HighRhoFourierCut.C35.cert rfl rfl rfl rfl rfl rfl rfl rfl HighRhoFourierCut.C35.cert_ok

private lemma cut_36_ok : FourierCutValid ⟨(135, 256), (69, 128), (29, 64), (1189, 2560), .coupled (7, 2), (49591, 1048576), (0, 1), (9, 2)⟩ :=
  cut_of_cert _ HighRhoFourierCut.C36.cert rfl rfl rfl rfl rfl rfl rfl rfl HighRhoFourierCut.C36.cert_ok

private lemma cut_37_ok : FourierCutValid ⟨(33, 64), (135, 256), (609, 1280), (1247, 2560), .coupled (0, 1), ((-57153), 262144), (0, 1), (0, 1)⟩ :=
  cut_of_cert _ HighRhoFourierCut.C37.cert rfl rfl rfl rfl rfl rfl rfl rfl HighRhoFourierCut.C37.cert_ok

private lemma cut_38_ok : FourierCutValid ⟨(33, 64), (135, 256), (609, 1280), (1247, 2560), .coupled (7, 2), ((-8787), 1048576), (0, 1), (9, 2)⟩ :=
  cut_of_cert _ HighRhoFourierCut.C38.cert rfl rfl rfl rfl rfl rfl rfl rfl HighRhoFourierCut.C38.cert_ok

private lemma cut_39_ok : FourierCutValid ⟨(9, 16), (147, 256), (261, 640), (1073, 2560), .w1d, (28463, 512000), (9, 8), (1, 1)⟩ := by
  intro ι _ _ S hBlo hBhi hVlo hVhi
  change S.W1d + ratReal (9, 8) * (S.β - ratReal (9, 16)) + ratReal (1, 1) * (S.v - ratReal (261, 640)) ≤ ratReal (28463, 512000)
  refine split_interval (m := ratReal (291, 512)) hBlo hBhi (fun hB0 hB1 => ?_) (fun hB0 hB1 => ?_)
  · refine split_interval (m := ratReal (2117, 5120)) hVlo hVhi (fun hV0 hV1 => ?_) (fun hV0 hV1 => ?_)
    · exact bare_cell_sound S (9, 16) (261, 640) (9, 8) (1, 1) (28463, 512000) (9, 16) (291, 512) (261, 640) (2117, 5120) rfl rfl rfl rfl (rat_nonneg _ _ (by omega)) (rat_nonneg _ _ (by omega)) hB0 hB1 hV0 hV1 (HighRhoFourierCut.C39.cellAt 0 0) HighRhoFourierCut.C39.c00_ok (bare_cap_eq (49, 1000) _ rfl (by unfold FourierSound.ratReal; norm_num))
    · exact bare_cell_sound S (9, 16) (261, 640) (9, 8) (1, 1) (28463, 512000) (9, 16) (291, 512) (2117, 5120) (1073, 2560) rfl rfl rfl rfl (rat_nonneg _ _ (by omega)) (rat_nonneg _ _ (by omega)) hB0 hB1 hV0 hV1 (HighRhoFourierCut.C39.cellAt 0 1) HighRhoFourierCut.C39.c01_ok (bare_cap_eq (43, 1000) _ rfl (by unfold FourierSound.ratReal; norm_num))
  · refine split_interval (m := ratReal (2117, 5120)) hVlo hVhi (fun hV0 hV1 => ?_) (fun hV0 hV1 => ?_)
    · exact bare_cell_sound S (9, 16) (261, 640) (9, 8) (1, 1) (28463, 512000) (291, 512) (147, 256) (261, 640) (2117, 5120) rfl rfl rfl rfl (rat_nonneg _ _ (by omega)) (rat_nonneg _ _ (by omega)) hB0 hB1 hV0 hV1 (HighRhoFourierCut.C39.cellAt 1 0) HighRhoFourierCut.C39.c10_ok (bare_cap_eq (41, 1000) _ rfl (by unfold FourierSound.ratReal; norm_num))
    · exact bare_cell_sound S (9, 16) (261, 640) (9, 8) (1, 1) (28463, 512000) (291, 512) (147, 256) (2117, 5120) (1073, 2560) rfl rfl rfl rfl (rat_nonneg _ _ (by omega)) (rat_nonneg _ _ (by omega)) hB0 hB1 hV0 hV1 (HighRhoFourierCut.C39.cellAt 1 1) HighRhoFourierCut.C39.c11_ok (bare_cap_eq (9, 250) _ rfl (by unfold FourierSound.ratReal; norm_num))

private lemma cut_40_ok : FourierCutValid ⟨(9, 16), (147, 256), (261, 640), (1073, 2560), .coupled (11, 5), ((-301541), 26214400), (5, 4), (35, 8)⟩ :=
  cut_of_cert _ HighRhoFourierCut.C40.cert rfl rfl rfl rfl rfl rfl rfl rfl HighRhoFourierCut.C40.cert_ok

private lemma cut_41_ok : FourierCutValid ⟨(75, 128), (153, 256), (261, 640), (1073, 2560), .w1d, (20387, 81920), (75, 64), (1, 1)⟩ := by
  intro ι _ _ S hBlo hBhi hVlo hVhi
  change S.W1d + ratReal (75, 64) * (S.β - ratReal (75, 128)) + ratReal (1, 1) * (S.v - ratReal (261, 640)) ≤ ratReal (20387, 81920)
  refine split_interval (m := ratReal (303, 512)) hBlo hBhi (fun hB0 hB1 => ?_) (fun hB0 hB1 => ?_)
  · refine split_interval (m := ratReal (2117, 5120)) hVlo hVhi (fun hV0 hV1 => ?_) (fun hV0 hV1 => ?_)
    · exact bare_cell_sound S (75, 128) (261, 640) (75, 64) (1, 1) (20387, 81920) (75, 128) (303, 512) (261, 640) (2117, 5120) rfl rfl rfl rfl (rat_nonneg _ _ (by omega)) (rat_nonneg _ _ (by omega)) hB0 hB1 hV0 hV1 (HighRhoFourierCut.C41.cellAt 0 0) HighRhoFourierCut.C41.c00_ok (bare_xcap_eq (20387, 81920) _ rfl (by unfold FourierSound.ratReal; norm_num))
    · exact bare_cell_sound S (75, 128) (261, 640) (75, 64) (1, 1) (20387, 81920) (75, 128) (303, 512) (2117, 5120) (1073, 2560) rfl rfl rfl rfl (rat_nonneg _ _ (by omega)) (rat_nonneg _ _ (by omega)) hB0 hB1 hV0 hV1 (HighRhoFourierCut.C41.cellAt 0 1) HighRhoFourierCut.C41.c01_ok (bare_excl_ok _ rfl)
  · refine split_interval (m := ratReal (2117, 5120)) hVlo hVhi (fun hV0 hV1 => ?_) (fun hV0 hV1 => ?_)
    · exact bare_cell_sound S (75, 128) (261, 640) (75, 64) (1, 1) (20387, 81920) (303, 512) (153, 256) (261, 640) (2117, 5120) rfl rfl rfl rfl (rat_nonneg _ _ (by omega)) (rat_nonneg _ _ (by omega)) hB0 hB1 hV0 hV1 (HighRhoFourierCut.C41.cellAt 1 0) HighRhoFourierCut.C41.c10_ok (bare_excl_ok _ rfl)
    · exact bare_cell_sound S (75, 128) (261, 640) (75, 64) (1, 1) (20387, 81920) (303, 512) (153, 256) (2117, 5120) (1073, 2560) rfl rfl rfl rfl (rat_nonneg _ _ (by omega)) (rat_nonneg _ _ (by omega)) hB0 hB1 hV0 hV1 (HighRhoFourierCut.C41.cellAt 1 1) HighRhoFourierCut.C41.c11_ok (bare_excl_ok _ rfl)

private lemma cut_42_ok : FourierCutValid ⟨(39, 64), (159, 256), (29, 80), (957, 2560), .coupled (0, 1), ((-7493), 65536), (0, 1), (0, 1)⟩ :=
  cut_of_cert _ HighRhoFourierCut.C42.cert rfl rfl rfl rfl rfl rfl rfl rfl HighRhoFourierCut.C42.cert_ok

private lemma cut_43_ok : FourierCutValid ⟨(39, 64), (159, 256), (957, 2560), (493, 1280), .w1d, (975, 4096), (0, 1), (0, 1)⟩ := by
  intro ι _ _ S hBlo hBhi _ _
  change S.W1d + ratReal (0, 1) * (S.β - ratReal (39, 64)) + ratReal (0, 1) * (S.v - ratReal (957, 2560)) ≤ ratReal (975, 4096)
  have hb := w1d_triv_b1mb S
  simp only [Base97Sound.ratReal, FourierSound.ratReal] at hBlo hBhi ⊢
  norm_num at hBlo hBhi ⊢
  nlinarith

private lemma cut_44_ok : FourierCutValid ⟨(39, 64), (159, 256), (957, 2560), (493, 1280), .coupled (0, 1), ((-34829), 262144), (0, 1), (0, 1)⟩ :=
  cut_of_cert _ HighRhoFourierCut.C44.cert rfl rfl rfl rfl rfl rfl rfl rfl HighRhoFourierCut.C44.cert_ok

/-- **Unconditional `HighRhoFourierCutHyp` (`45/45` unique cuts of `exterior_high_rho_cover.json`).** -/
theorem highRhoFourierCutHyp_uncond : HighRhoFourierCutHyp := by
  intro e he
  simp only [Claim5aData.highRhoFourierCuts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cut_00_ok
  · exact cut_01_ok
  · exact cut_02_ok
  · exact cut_03_ok
  · exact cut_04_ok
  · exact cut_05_ok
  · exact cut_06_ok
  · exact cut_07_ok
  · exact cut_08_ok
  · exact cut_09_ok
  · exact cut_10_ok
  · exact cut_11_ok
  · exact cut_12_ok
  · exact cut_13_ok
  · exact cut_14_ok
  · exact cut_15_ok
  · exact cut_16_ok
  · exact cut_17_ok
  · exact cut_18_ok
  · exact cut_19_ok
  · exact cut_20_ok
  · exact cut_21_ok
  · exact cut_22_ok
  · exact cut_23_ok
  · exact cut_24_ok
  · exact cut_25_ok
  · exact cut_26_ok
  · exact cut_27_ok
  · exact cut_28_ok
  · exact cut_29_ok
  · exact cut_30_ok
  · exact cut_31_ok
  · exact cut_32_ok
  · exact cut_33_ok
  · exact cut_34_ok
  · exact cut_35_ok
  · exact cut_36_ok
  · exact cut_37_ok
  · exact cut_38_ok
  · exact cut_39_ok
  · exact cut_40_ok
  · exact cut_41_ok
  · exact cut_42_ok
  · exact cut_43_ok
  · exact cut_44_ok

end YuQ9.Exterior
