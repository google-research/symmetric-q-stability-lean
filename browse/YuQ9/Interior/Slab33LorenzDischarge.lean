/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/
import YuQ9.Interior.LorenzAdapterSound
import YuQ9.Interior.Slab33Bridge
import YuQ9.Interior.Slab33LorenzSummaries
import YuQ9.Interior.Slab33LorenzC00
import YuQ9.Interior.Slab33LorenzC01
import YuQ9.Interior.Slab33LorenzC02
import YuQ9.Interior.Slab33LorenzC03
import YuQ9.Interior.Slab33LorenzPW
import YuQ9.Interior.Slab33LorenzP00
import YuQ9.Interior.Slab33LorenzP01
import YuQ9.Interior.Slab33LorenzP02
import YuQ9.Interior.Slab33LorenzSmooth
import YuQ9.Interior.Fourier.Slab33Excl

/-!
# `YuQ9.Interior.Slab33LorenzDischarge`: 100% Lorenz + Fourier-Exclusion Discharge for Slab33

Discharges ALL Lorenz cuts (`97` pure-1D `U1DEnvCert`s from
`YuQ9.Ell.InteriorAnchorsEnds`, `3` pointwise shards + `33`
frozen-dual patched shards + `28` smooth leaf-sum shards)
AND ALL `fourier_w1d` exclusions (`YuQ9.Interior.Fourier.Slab33Excl`) for Slab33,
leaving ONLY `Slab33FourierCutHyp`!

ZERO `sorry`, ZERO `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

namespace YuQ9.Interior

open YuQ9.Cert YuQ9.Cert.LeafPolyBridge YuQ9.Interior.LorenzAdapter
open YuQ9.Interior.SmoothBridge
open YuQ9.Interior.Slab33Data

private theorem slab33_allSummaries_valid :
    ∀ s ∈ Slab33LorenzSummaries.allSummaries, U1DSummaryValid s := by
  intro s hs
  unfold Slab33LorenzSummaries.allSummaries at hs
  simp only [List.mem_append] at hs
  rcases hs with hL | hR
  ·
    rcases hL with hL | hR
    ·
      rcases hL with hL | hR
      ·
        rw [← Slab33LorenzC00.summaries_eq] at hL
        exact u1dSummariesValid_of_endAnchor .hi_r0820 Slab33LorenzC00.certs_ok s hL
      · rw [← Slab33LorenzC01.summaries_eq] at hR
        exact u1dSummariesValid_of_endAnchor .hi_r0820 Slab33LorenzC01.certs_ok s hR
    · rw [← Slab33LorenzC02.summaries_eq] at hR
      exact u1dSummariesValid_of_endAnchor .hi_r0820 Slab33LorenzC02.certs_ok s hR
  · rw [← Slab33LorenzC03.summaries_eq] at hR
    exact u1dSummariesValid_of_endAnchor .hi_r0820 Slab33LorenzC03.certs_ok s hR

private theorem slab33StdShards_certified_noLor (hFCut : Slab33FourierCutHyp) :
    ∀ sh ∈ Slab33Data.leafShards, ∀ lf ∈ sh, LeafCertified true true lf := by
  exact
    shard_step_lorenz_or_patch slab33_allSummaries_valid hFCut Slab33LorenzP00.patch_S00_ok Slab33DataB00.bridge_S00_ok Slab33Poly3D.S00.entries_ok <|
    shard_step_lorenz_or_patch slab33_allSummaries_valid hFCut Slab33LorenzP00.patch_S01_ok Slab33DataB00.bridge_S01_ok Slab33Poly3D.S01.entries_ok <|
    shard_step_lorenz_or_patch slab33_allSummaries_valid hFCut Slab33LorenzP00.patch_S02_ok Slab33DataB00.bridge_S02_ok Slab33Poly3D.S02.entries_ok <|
    shard_step_lorenz_or_patch slab33_allSummaries_valid hFCut Slab33LorenzP00.patch_S03_ok Slab33DataB00.bridge_S03_ok Slab33Poly3D.S03.entries_ok <|
    shard_step_lorenz_or_patch slab33_allSummaries_valid hFCut Slab33LorenzP00.patch_S04_ok Slab33DataB00.bridge_S04_ok Slab33Poly3D.S04.entries_ok <|
    shard_step_lorenz_or_patch slab33_allSummaries_valid hFCut Slab33LorenzP00.patch_S05_ok Slab33DataB00.bridge_S05_ok Slab33Poly3D.S05.entries_ok <|
    shard_step_lorenz_or_patch slab33_allSummaries_valid hFCut Slab33LorenzP00.patch_S06_ok Slab33DataB00.bridge_S06_ok Slab33Poly3D.S06.entries_ok <|
    shard_step_pointwise slab33_allSummaries_valid hFCut Slab33LorenzPW.pw_S07_ok Slab33DataB00.bridge_S07_ok Slab33Poly3D.S07.entries_ok <|
    shard_step_lorenz_or_patch slab33_allSummaries_valid hFCut Slab33LorenzP00.patch_S08_ok Slab33DataB01.bridge_S08_ok Slab33Poly3D.S08.entries_ok <|
    shard_step_lorenz_or_patch slab33_allSummaries_valid hFCut Slab33LorenzP00.patch_S09_ok Slab33DataB01.bridge_S09_ok Slab33Poly3D.S09.entries_ok <|
    shard_step_lorenz_or_patch slab33_allSummaries_valid hFCut Slab33LorenzP00.patch_S10_ok Slab33DataB01.bridge_S10_ok Slab33Poly3D.S10.entries_ok <|
    shard_step_lorenz_or_patch slab33_allSummaries_valid hFCut Slab33LorenzP00.patch_S11_ok Slab33DataB01.bridge_S11_ok Slab33Poly3D.S11.entries_ok <|
    shard_step_lorenz_or_patch slab33_allSummaries_valid hFCut Slab33LorenzP00.patch_S12_ok Slab33DataB01.bridge_S12_ok Slab33Poly3D.S12.entries_ok <|
    shard_step_lorenz_or_patch slab33_allSummaries_valid hFCut Slab33LorenzP00.patch_S13_ok Slab33DataB01.bridge_S13_ok Slab33Poly3D.S13.entries_ok <|
    shard_step_lorenz_or_patch slab33_allSummaries_valid hFCut Slab33LorenzP01.patch_S14_ok Slab33DataB01.bridge_S14_ok Slab33Poly3D.S14.entries_ok <|
    shard_step_lorenz_or_patch slab33_allSummaries_valid hFCut Slab33LorenzP01.patch_S15_ok Slab33DataB01.bridge_S15_ok Slab33Poly3D.S15.entries_ok <|
    shard_step_lorenz_or_patch slab33_allSummaries_valid hFCut Slab33LorenzP01.patch_S16_ok Slab33DataB02.bridge_S16_ok Slab33Poly3D.S16.entries_ok <|
    shard_step_lorenz_or_patch slab33_allSummaries_valid hFCut Slab33LorenzP01.patch_S17_ok Slab33DataB02.bridge_S17_ok Slab33Poly3D.S17.entries_ok <|
    shard_step_lorenz_or_patch slab33_allSummaries_valid hFCut Slab33LorenzP01.patch_S18_ok Slab33DataB02.bridge_S18_ok Slab33Poly3D.S18.entries_ok <|
    shard_step_lorenz_or_patch slab33_allSummaries_valid hFCut Slab33LorenzP01.patch_S19_ok Slab33DataB02.bridge_S19_ok Slab33Poly3D.S19.entries_ok <|
    shard_step_lorenz_or_patch slab33_allSummaries_valid hFCut Slab33LorenzP01.patch_S20_ok Slab33DataB02.bridge_S20_ok Slab33Poly3D.S20.entries_ok <|
    shard_step_pointwise slab33_allSummaries_valid hFCut Slab33LorenzPW.pw_S21_ok Slab33DataB02.bridge_S21_ok Slab33Poly3D.S21.entries_ok <|
    shard_step_lorenz_or_patch slab33_allSummaries_valid hFCut Slab33LorenzP01.patch_S22_ok Slab33DataB02.bridge_S22_ok Slab33Poly3D.S22.entries_ok <|
    shard_step_lorenz_or_patch slab33_allSummaries_valid hFCut Slab33LorenzP01.patch_S23_ok Slab33DataB02.bridge_S23_ok Slab33Poly3D.S23.entries_ok <|
    shard_step_pointwise slab33_allSummaries_valid hFCut Slab33LorenzPW.pw_S24_ok Slab33DataB03.bridge_S24_ok Slab33Poly3D.S24.entries_ok <|
    shard_step_lorenz_or_patch slab33_allSummaries_valid hFCut Slab33LorenzP01.patch_S25_ok Slab33DataB03.bridge_S25_ok Slab33Poly3D.S25.entries_ok <|
    shard_step_lorenz_or_patch slab33_allSummaries_valid hFCut Slab33LorenzP01.patch_S26_ok Slab33DataB03.bridge_S26_ok Slab33Poly3D.S26.entries_ok <|
    shard_step_lorenz_or_patch slab33_allSummaries_valid hFCut Slab33LorenzP01.patch_S27_ok Slab33DataB03.bridge_S27_ok Slab33Poly3D.S27.entries_ok <|
    shard_step_lorenz_or_patch slab33_allSummaries_valid hFCut Slab33LorenzP01.patch_S28_ok Slab33DataB03.bridge_S28_ok Slab33Poly3D.S28.entries_ok <|
    shard_step_lorenz_or_patch slab33_allSummaries_valid hFCut Slab33LorenzP01.patch_S29_ok Slab33DataB03.bridge_S29_ok Slab33Poly3D.S29.entries_ok <|
    shard_step_lorenz_or_patch slab33_allSummaries_valid hFCut Slab33LorenzP01.patch_S30_ok Slab33DataB03.bridge_S30_ok Slab33Poly3D.S30.entries_ok <|
    shard_step_lorenz_or_patch slab33_allSummaries_valid hFCut Slab33LorenzP01.patch_S31_ok Slab33DataB03.bridge_S31_ok Slab33Poly3D.S31.entries_ok <|
    shard_step_lorenz_or_patch slab33_allSummaries_valid hFCut Slab33LorenzP02.patch_S32_ok Slab33DataB04.bridge_S32_ok Slab33Poly3D.S32.entries_ok <|
    shard_step_lorenz_or_patch slab33_allSummaries_valid hFCut Slab33LorenzP02.patch_S33_ok Slab33DataB04.bridge_S33_ok Slab33Poly3D.S33.entries_ok <|
    shard_step_lorenz_or_patch slab33_allSummaries_valid hFCut Slab33LorenzP02.patch_S34_ok Slab33DataB04.bridge_S34_ok Slab33Poly3D.S34.entries_ok <|
    shard_step_lorenz_or_patch slab33_allSummaries_valid hFCut Slab33LorenzP02.patch_S35_ok Slab33DataB04.bridge_S35_ok Slab33Poly3D.S35.entries_ok <|
    (fun _ hs => by cases hs)

private theorem slab33SmoothShards_certified_noLor (hFCut : Slab33FourierCutHyp) :
    ∀ sh ∈ Slab33Data.smoothShards, ∀ lf ∈ sh, SmoothLeafCertified true true lf := by
  have hSmLor := checkSmoothShardsLorenzSum_sound slab33_allSummaries_valid Slab33LorenzSmooth.smooth_sum_ok
  refine (
    smoothShard_step_lorenzList hFCut Slab33DataSmoothB00.smooth_bridge_L00_ok Slab33DataSmoothB00.tails_L00_ok Slab33DataSmoothB00.panels_L00_ok <|
    smoothShard_step_lorenzList hFCut Slab33DataSmoothB00.smooth_bridge_L01_ok Slab33DataSmoothB00.tails_L01_ok Slab33DataSmoothB00.panels_L01_ok <|
    smoothShard_step_lorenzList hFCut Slab33DataSmoothB00.smooth_bridge_L02_ok Slab33DataSmoothB00.tails_L02_ok Slab33DataSmoothB00.panels_L02_ok <|
    smoothShard_step_lorenzList hFCut Slab33DataSmoothB00.smooth_bridge_L03_ok Slab33DataSmoothB00.tails_L03_ok Slab33DataSmoothB00.panels_L03_ok <|
    smoothShard_step_lorenzList hFCut Slab33DataSmoothB01.smooth_bridge_L04_ok Slab33DataSmoothB01.tails_L04_ok Slab33DataSmoothB01.panels_L04_ok <|
    smoothShard_step_lorenzList hFCut Slab33DataSmoothB01.smooth_bridge_L05_ok Slab33DataSmoothB01.tails_L05_ok Slab33DataSmoothB01.panels_L05_ok <|
    smoothShard_step_lorenzList hFCut Slab33DataSmoothB01.smooth_bridge_L06_ok Slab33DataSmoothB01.tails_L06_ok Slab33DataSmoothB01.panels_L06_ok <|
    smoothShard_step_lorenzList hFCut Slab33DataSmoothB01.smooth_bridge_L07_ok Slab33DataSmoothB01.tails_L07_ok Slab33DataSmoothB01.panels_L07_ok <|
    smoothShard_step_lorenzList hFCut Slab33DataSmoothB02.smooth_bridge_L08_ok Slab33DataSmoothB02.tails_L08_ok Slab33DataSmoothB02.panels_L08_ok <|
    smoothShard_step_lorenzList hFCut Slab33DataSmoothB02.smooth_bridge_L09_ok Slab33DataSmoothB02.tails_L09_ok Slab33DataSmoothB02.panels_L09_ok <|
    smoothShard_step_lorenzList hFCut Slab33DataSmoothB02.smooth_bridge_L10_ok Slab33DataSmoothB02.tails_L10_ok Slab33DataSmoothB02.panels_L10_ok <|
    smoothShard_step_lorenzList hFCut Slab33DataSmoothB02.smooth_bridge_L11_ok Slab33DataSmoothB02.tails_L11_ok Slab33DataSmoothB02.panels_L11_ok <|
    smoothShard_step_lorenzList hFCut Slab33DataSmoothB03.smooth_bridge_L12_ok Slab33DataSmoothB03.tails_L12_ok Slab33DataSmoothB03.panels_L12_ok <|
    smoothShard_step_lorenzList hFCut Slab33DataSmoothB03.smooth_bridge_L13_ok Slab33DataSmoothB03.tails_L13_ok Slab33DataSmoothB03.panels_L13_ok <|
    smoothShard_step_lorenzList hFCut Slab33DataSmoothB03.smooth_bridge_L14_ok Slab33DataSmoothB03.tails_L14_ok Slab33DataSmoothB03.panels_L14_ok <|
    smoothShard_step_lorenzList hFCut Slab33DataSmoothB03.smooth_bridge_L15_ok Slab33DataSmoothB03.tails_L15_ok Slab33DataSmoothB03.panels_L15_ok <|
    smoothShard_step_lorenzList hFCut Slab33DataSmoothB04.smooth_bridge_L16_ok Slab33DataSmoothB04.tails_L16_ok Slab33DataSmoothB04.panels_L16_ok <|
    smoothShard_step_lorenzList hFCut Slab33DataSmoothB04.smooth_bridge_L17_ok Slab33DataSmoothB04.tails_L17_ok Slab33DataSmoothB04.panels_L17_ok <|
    smoothShard_step_lorenzList hFCut Slab33DataSmoothB04.smooth_bridge_L18_ok Slab33DataSmoothB04.tails_L18_ok Slab33DataSmoothB04.panels_L18_ok <|
    smoothShard_step_lorenzList hFCut Slab33DataSmoothB04.smooth_bridge_L19_ok Slab33DataSmoothB04.tails_L19_ok Slab33DataSmoothB04.panels_L19_ok <|
    smoothShard_step_lorenzList hFCut Slab33DataSmoothB05.smooth_bridge_L20_ok Slab33DataSmoothB05.tails_L20_ok Slab33DataSmoothB05.panels_L20_ok <|
    smoothShard_step_lorenzList hFCut Slab33DataSmoothB05.smooth_bridge_L21_ok Slab33DataSmoothB05.tails_L21_ok Slab33DataSmoothB05.panels_L21_ok <|
    smoothShard_step_lorenzList hFCut Slab33DataSmoothB05.smooth_bridge_L22_ok Slab33DataSmoothB05.tails_L22_ok Slab33DataSmoothB05.panels_L22_ok <|
    smoothShard_step_lorenzList hFCut Slab33DataSmoothB05.smooth_bridge_L23_ok Slab33DataSmoothB05.tails_L23_ok Slab33DataSmoothB05.panels_L23_ok <|
    smoothShard_step_lorenzList hFCut Slab33DataSmoothB06.smooth_bridge_L24_ok Slab33DataSmoothB06.tails_L24_ok Slab33DataSmoothB06.panels_L24_ok <|
    smoothShard_step_lorenzList hFCut Slab33DataSmoothB06.smooth_bridge_L25_ok Slab33DataSmoothB06.tails_L25_ok Slab33DataSmoothB06.panels_L25_ok <|
    smoothShard_step_lorenzList hFCut Slab33DataSmoothB06.smooth_bridge_L26_ok Slab33DataSmoothB06.tails_L26_ok Slab33DataSmoothB06.panels_L26_ok <|
    smoothShard_step_lorenzList hFCut Slab33DataSmoothB06.smooth_bridge_L27_ok Slab33DataSmoothB06.tails_L27_ok Slab33DataSmoothB06.panels_L27_ok <|
    (fun _ _ hs => by cases hs)) hSmLor

/-- **Interior Slab33 (`ρ ∈ [4 / 5, 41 / 50]`, Lorenz + Fourier-Excl 100% Discharged)**:
strict `< F₉(ρ)` on `InInteriorD` modulo ONLY `Slab33FourierCutHyp`! -/
theorem slab33_strict_noLor (hFCut : Slab33FourierCutHyp) : SlabStrict (4 / 5) (41 / 50) := by
  have hSub : ∀ iv ∈ Slab33Data.subSlabs, ∃ g : RootGrid3D IntLeaf,
      checkRootGrid3D (checkIntLeaf true true Slab33Data.fourierExcls Slab33Data.leafShards Slab33Data.smoothShards)
        ⟨iv.lo, iv.hi, Slab33Data.domain.bLo, Slab33Data.domain.bHi, Slab33Data.domain.vLo, Slab33Data.domain.vHi⟩ g = true := by
    intro iv hiv
    simp only [Slab33Data.subSlabs, List.mem_cons, List.not_mem_nil, or_false] at hiv
    rcases hiv with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨Slab33Data.sub0Grid, Slab33Data.sub0_ok⟩
    · exact ⟨Slab33Data.sub1Grid, Slab33Data.sub1_ok⟩
    · exact ⟨Slab33Data.sub2Grid, Slab33Data.sub2_ok⟩
    · exact ⟨Slab33Data.sub3Grid, Slab33Data.sub3_ok⟩
    · exact ⟨Slab33Data.sub4Grid, Slab33Data.sub4_ok⟩
    · exact ⟨Slab33Data.sub5Grid, Slab33Data.sub5_ok⟩
  rw [← show Slab33Data.domain.rLo.toReal = 4 / 5 by simp [Slab33Data.domain, QInt.toReal],
      ← show Slab33Data.domain.rHi.toReal = 41 / 50 by simp [Slab33Data.domain, QInt.toReal]]
  intro N g i₀ ρ
  exact slabStrict_of_int_slabs (domain := Slab33Data.domain) (subSlabs := Slab33Data.subSlabs)
    (exclTable := Slab33Data.fourierExcls) (stdShards := Slab33Data.leafShards) (smoothShards := Slab33Data.smoothShards)
    (by simp [Slab33Data.domain, QInt.toReal])
    (by simp [Slab33Data.domain, QInt.toReal])
    (by simp [Slab33Data.domain, QInt.toReal])
    (by simp [Slab33Data.domain, QInt.toReal])
    Slab33Data.subSlabs_cover_ok hSub YuQ9.Interior.Fourier.slab33FourierExclHyp_uncond
    (slab33StdShards_certified_noLor hFCut) (slab33SmoothShards_certified_noLor hFCut)

end YuQ9.Interior
