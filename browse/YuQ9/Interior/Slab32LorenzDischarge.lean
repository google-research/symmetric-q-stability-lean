/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/
import YuQ9.Interior.LorenzAdapterSound
import YuQ9.Interior.Slab32Bridge
import YuQ9.Interior.Slab32LorenzSummaries
import YuQ9.Interior.Slab32LorenzC00
import YuQ9.Interior.Slab32LorenzC01
import YuQ9.Interior.Slab32LorenzC02
import YuQ9.Interior.Slab32LorenzC03
import YuQ9.Interior.Slab32LorenzC04
import YuQ9.Interior.Slab32LorenzC05
import YuQ9.Interior.Slab32LorenzC06
import YuQ9.Interior.Slab32LorenzC07
import YuQ9.Interior.Slab32LorenzC08
import YuQ9.Interior.Slab32LorenzC09
import YuQ9.Interior.Slab32LorenzC10
import YuQ9.Interior.Slab32LorenzC11
import YuQ9.Interior.Slab32LorenzC12
import YuQ9.Interior.Slab32LorenzC13
import YuQ9.Interior.Slab32LorenzC14
import YuQ9.Interior.Slab32LorenzPW
import YuQ9.Interior.Slab32LorenzP00
import YuQ9.Interior.Slab32LorenzP01
import YuQ9.Interior.Slab32LorenzP02
import YuQ9.Interior.Slab32LorenzP03
import YuQ9.Interior.Slab32LorenzP04
import YuQ9.Interior.Slab32LorenzP05
import YuQ9.Interior.Slab32LorenzP06
import YuQ9.Interior.Slab32LorenzP07
import YuQ9.Interior.Slab32LorenzP08
import YuQ9.Interior.Slab32LorenzP09
import YuQ9.Interior.Slab32LorenzSmooth
import YuQ9.Interior.Fourier.Slab32Excl

/-!
# `YuQ9.Interior.Slab32LorenzDischarge`: 100% Lorenz + Fourier-Exclusion Discharge for Slab32

Discharges ALL Lorenz cuts (`412` pure-1D `U1DEnvCert`s from
`YuQ9.Ell.InteriorAnchorsEnds`, `0` pointwise shards + `32`
frozen-dual patched shards + `23` smooth leaf-sum shards)
AND ALL `fourier_w1d` exclusions (`YuQ9.Interior.Fourier.Slab32Excl`) for Slab32,
leaving ONLY `Slab32FourierCutHyp`!

ZERO `sorry`, ZERO `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

namespace YuQ9.Interior

open YuQ9.Cert YuQ9.Cert.LeafPolyBridge YuQ9.Interior.LorenzAdapter
open YuQ9.Interior.SmoothBridge
open YuQ9.Interior.Slab32Data

private theorem slab32_allSummaries_valid :
    ∀ s ∈ Slab32LorenzSummaries.allSummaries, U1DSummaryValid s := by
  intro s hs
  unfold Slab32LorenzSummaries.allSummaries at hs
  simp only [List.mem_append] at hs
  rcases hs with hL | hR
  ·
    rcases hL with hL | hR
    ·
      rcases hL with hL | hR
      ·
        rcases hL with hL | hR
        ·
          rcases hL with hL | hR
          ·
            rcases hL with hL | hR
            ·
              rcases hL with hL | hR
              ·
                rcases hL with hL | hR
                ·
                  rcases hL with hL | hR
                  ·
                    rcases hL with hL | hR
                    ·
                      rcases hL with hL | hR
                      ·
                        rcases hL with hL | hR
                        ·
                          rcases hL with hL | hR
                          ·
                            rcases hL with hL | hR
                            ·
                              rw [← Slab32LorenzC00.summaries_eq] at hL
                              exact u1dSummariesValid_of_endAnchor .hi_r0789 Slab32LorenzC00.certs_ok s hL
                            · rw [← Slab32LorenzC01.summaries_eq] at hR
                              exact u1dSummariesValid_of_endAnchor .hi_r0789 Slab32LorenzC01.certs_ok s hR
                          · rw [← Slab32LorenzC02.summaries_eq] at hR
                            exact u1dSummariesValid_of_endAnchor .hi_r0789 Slab32LorenzC02.certs_ok s hR
                        · rw [← Slab32LorenzC03.summaries_eq] at hR
                          exact u1dSummariesValid_of_endAnchor .hi_r0789 Slab32LorenzC03.certs_ok s hR
                      · rw [← Slab32LorenzC04.summaries_eq] at hR
                        exact u1dSummariesValid_of_endAnchor .hi_r0789 Slab32LorenzC04.certs_ok s hR
                    · rw [← Slab32LorenzC05.summaries_eq] at hR
                      exact u1dSummariesValid_of_endAnchor .hi_r0789 Slab32LorenzC05.certs_ok s hR
                  · rw [← Slab32LorenzC06.summaries_eq] at hR
                    exact u1dSummariesValid_of_endAnchor .hi_r0795 Slab32LorenzC06.certs_ok s hR
                · rw [← Slab32LorenzC07.summaries_eq] at hR
                  exact u1dSummariesValid_of_endAnchor .hi_r0795 Slab32LorenzC07.certs_ok s hR
              · rw [← Slab32LorenzC08.summaries_eq] at hR
                exact u1dSummariesValid_of_endAnchor .hi_r0795 Slab32LorenzC08.certs_ok s hR
            · rw [← Slab32LorenzC09.summaries_eq] at hR
              exact u1dSummariesValid_of_endAnchor .hi_r0797 Slab32LorenzC09.certs_ok s hR
          · rw [← Slab32LorenzC10.summaries_eq] at hR
            exact u1dSummariesValid_of_endAnchor .hi_r0797 Slab32LorenzC10.certs_ok s hR
        · rw [← Slab32LorenzC11.summaries_eq] at hR
          exact u1dSummariesValid_of_endAnchor .hi_r0797 Slab32LorenzC11.certs_ok s hR
      · rw [← Slab32LorenzC12.summaries_eq] at hR
        exact u1dSummariesValid_of_endAnchor .hi_r0800 Slab32LorenzC12.certs_ok s hR
    · rw [← Slab32LorenzC13.summaries_eq] at hR
      exact u1dSummariesValid_of_endAnchor .hi_r0800 Slab32LorenzC13.certs_ok s hR
  · rw [← Slab32LorenzC14.summaries_eq] at hR
    exact u1dSummariesValid_of_endAnchor .hi_r0800 Slab32LorenzC14.certs_ok s hR

private theorem slab32StdShards_certified_noLor (hFCut : Slab32FourierCutHyp) :
    ∀ sh ∈ Slab32Data.leafShards, ∀ lf ∈ sh, LeafCertified true true lf := by
  exact
    shard_step_lorenz_or_patch slab32_allSummaries_valid hFCut Slab32LorenzP00.patch_S00_ok Slab32DataB00.bridge_S00_ok Slab32Poly3D.S00.entries_ok <|
    shard_step_lorenz_or_patch slab32_allSummaries_valid hFCut Slab32LorenzP00.patch_S01_ok Slab32DataB00.bridge_S01_ok Slab32Poly3D.S01.entries_ok <|
    shard_step_lorenz_or_patch slab32_allSummaries_valid hFCut Slab32LorenzP00.patch_S02_ok Slab32DataB00.bridge_S02_ok Slab32Poly3D.S02.entries_ok <|
    shard_step_lorenz_or_patch slab32_allSummaries_valid hFCut Slab32LorenzP01.patch_S03_ok Slab32DataB00.bridge_S03_ok Slab32Poly3D.S03.entries_ok <|
    shard_step_lorenz_or_patch slab32_allSummaries_valid hFCut Slab32LorenzP01.patch_S04_ok Slab32DataB00.bridge_S04_ok Slab32Poly3D.S04.entries_ok <|
    shard_step_lorenz_or_patch slab32_allSummaries_valid hFCut Slab32LorenzP01.patch_S05_ok Slab32DataB00.bridge_S05_ok Slab32Poly3D.S05.entries_ok <|
    shard_step_lorenz_or_patch slab32_allSummaries_valid hFCut Slab32LorenzP02.patch_S06_ok Slab32DataB00.bridge_S06_ok Slab32Poly3D.S06.entries_ok <|
    shard_step_lorenz_or_patch slab32_allSummaries_valid hFCut Slab32LorenzP02.patch_S07_ok Slab32DataB00.bridge_S07_ok Slab32Poly3D.S07.entries_ok <|
    shard_step_lorenz_or_patch slab32_allSummaries_valid hFCut Slab32LorenzP02.patch_S08_ok Slab32DataB01.bridge_S08_ok Slab32Poly3D.S08.entries_ok <|
    shard_step_lorenz_or_patch slab32_allSummaries_valid hFCut Slab32LorenzP02.patch_S09_ok Slab32DataB01.bridge_S09_ok Slab32Poly3D.S09.entries_ok <|
    shard_step_lorenz_or_patch slab32_allSummaries_valid hFCut Slab32LorenzP03.patch_S10_ok Slab32DataB01.bridge_S10_ok Slab32Poly3D.S10.entries_ok <|
    shard_step_lorenz_or_patch slab32_allSummaries_valid hFCut Slab32LorenzP03.patch_S11_ok Slab32DataB01.bridge_S11_ok Slab32Poly3D.S11.entries_ok <|
    shard_step_lorenz_or_patch slab32_allSummaries_valid hFCut Slab32LorenzP03.patch_S12_ok Slab32DataB01.bridge_S12_ok Slab32Poly3D.S12.entries_ok <|
    shard_step_lorenz_or_patch slab32_allSummaries_valid hFCut Slab32LorenzP03.patch_S13_ok Slab32DataB01.bridge_S13_ok Slab32Poly3D.S13.entries_ok <|
    shard_step_lorenz_or_patch slab32_allSummaries_valid hFCut Slab32LorenzP04.patch_S14_ok Slab32DataB01.bridge_S14_ok Slab32Poly3D.S14.entries_ok <|
    shard_step_lorenz_or_patch slab32_allSummaries_valid hFCut Slab32LorenzP04.patch_S15_ok Slab32DataB01.bridge_S15_ok Slab32Poly3D.S15.entries_ok <|
    shard_step_lorenz_or_patch slab32_allSummaries_valid hFCut Slab32LorenzP04.patch_S16_ok Slab32DataB02.bridge_S16_ok Slab32Poly3D.S16.entries_ok <|
    shard_step_lorenz_or_patch slab32_allSummaries_valid hFCut Slab32LorenzP05.patch_S17_ok Slab32DataB02.bridge_S17_ok Slab32Poly3D.S17.entries_ok <|
    shard_step_lorenz_or_patch slab32_allSummaries_valid hFCut Slab32LorenzP05.patch_S18_ok Slab32DataB02.bridge_S18_ok Slab32Poly3D.S18.entries_ok <|
    shard_step_lorenz_or_patch slab32_allSummaries_valid hFCut Slab32LorenzP05.patch_S19_ok Slab32DataB02.bridge_S19_ok Slab32Poly3D.S19.entries_ok <|
    shard_step_lorenz_or_patch slab32_allSummaries_valid hFCut Slab32LorenzP05.patch_S20_ok Slab32DataB02.bridge_S20_ok Slab32Poly3D.S20.entries_ok <|
    shard_step_lorenz_or_patch slab32_allSummaries_valid hFCut Slab32LorenzP06.patch_S21_ok Slab32DataB02.bridge_S21_ok Slab32Poly3D.S21.entries_ok <|
    shard_step_lorenz_or_patch slab32_allSummaries_valid hFCut Slab32LorenzP06.patch_S22_ok Slab32DataB02.bridge_S22_ok Slab32Poly3D.S22.entries_ok <|
    shard_step_lorenz_or_patch slab32_allSummaries_valid hFCut Slab32LorenzP06.patch_S23_ok Slab32DataB02.bridge_S23_ok Slab32Poly3D.S23.entries_ok <|
    shard_step_lorenz_or_patch slab32_allSummaries_valid hFCut Slab32LorenzP06.patch_S24_ok Slab32DataB03.bridge_S24_ok Slab32Poly3D.S24.entries_ok <|
    shard_step_lorenz_or_patch slab32_allSummaries_valid hFCut Slab32LorenzP07.patch_S25_ok Slab32DataB03.bridge_S25_ok Slab32Poly3D.S25.entries_ok <|
    shard_step_lorenz_or_patch slab32_allSummaries_valid hFCut Slab32LorenzP07.patch_S26_ok Slab32DataB03.bridge_S26_ok Slab32Poly3D.S26.entries_ok <|
    shard_step_lorenz_or_patch slab32_allSummaries_valid hFCut Slab32LorenzP07.patch_S27_ok Slab32DataB03.bridge_S27_ok Slab32Poly3D.S27.entries_ok <|
    shard_step_lorenz_or_patch slab32_allSummaries_valid hFCut Slab32LorenzP08.patch_S28_ok Slab32DataB03.bridge_S28_ok Slab32Poly3D.S28.entries_ok <|
    shard_step_lorenz_or_patch slab32_allSummaries_valid hFCut Slab32LorenzP08.patch_S29_ok Slab32DataB03.bridge_S29_ok Slab32Poly3D.S29.entries_ok <|
    shard_step_lorenz_or_patch slab32_allSummaries_valid hFCut Slab32LorenzP08.patch_S30_ok Slab32DataB03.bridge_S30_ok Slab32Poly3D.S30.entries_ok <|
    shard_step_lorenz_or_patch slab32_allSummaries_valid hFCut Slab32LorenzP09.patch_S31_ok Slab32DataB03.bridge_S31_ok Slab32Poly3D.S31.entries_ok <|
    (fun _ hs => by cases hs)

private theorem slab32SmoothShards_certified_noLor (hFCut : Slab32FourierCutHyp) :
    ∀ sh ∈ Slab32Data.smoothShards, ∀ lf ∈ sh, SmoothLeafCertified true true lf := by
  have hSmLor := checkSmoothShardsLorenzSum_sound slab32_allSummaries_valid Slab32LorenzSmooth.smooth_sum_ok
  refine (
    smoothShard_step_lorenzList hFCut Slab32DataSmoothB00.smooth_bridge_L00_ok Slab32DataSmoothB00.tails_L00_ok Slab32DataSmoothB00.panels_L00_ok <|
    smoothShard_step_lorenzList hFCut Slab32DataSmoothB00.smooth_bridge_L01_ok Slab32DataSmoothB00.tails_L01_ok Slab32DataSmoothB00.panels_L01_ok <|
    smoothShard_step_lorenzList hFCut Slab32DataSmoothB00.smooth_bridge_L02_ok Slab32DataSmoothB00.tails_L02_ok Slab32DataSmoothB00.panels_L02_ok <|
    smoothShard_step_lorenzList hFCut Slab32DataSmoothB00.smooth_bridge_L03_ok Slab32DataSmoothB00.tails_L03_ok Slab32DataSmoothB00.panels_L03_ok <|
    smoothShard_step_lorenzList hFCut Slab32DataSmoothB01.smooth_bridge_L04_ok Slab32DataSmoothB01.tails_L04_ok Slab32DataSmoothB01.panels_L04_ok <|
    smoothShard_step_lorenzList hFCut Slab32DataSmoothB01.smooth_bridge_L05_ok Slab32DataSmoothB01.tails_L05_ok Slab32DataSmoothB01.panels_L05_ok <|
    smoothShard_step_lorenzList hFCut Slab32DataSmoothB01.smooth_bridge_L06_ok Slab32DataSmoothB01.tails_L06_ok Slab32DataSmoothB01.panels_L06_ok <|
    smoothShard_step_lorenzList hFCut Slab32DataSmoothB01.smooth_bridge_L07_ok Slab32DataSmoothB01.tails_L07_ok Slab32DataSmoothB01.panels_L07_ok <|
    smoothShard_step_lorenzList hFCut Slab32DataSmoothB02.smooth_bridge_L08_ok Slab32DataSmoothB02.tails_L08_ok Slab32DataSmoothB02.panels_L08_ok <|
    smoothShard_step_lorenzList hFCut Slab32DataSmoothB02.smooth_bridge_L09_ok Slab32DataSmoothB02.tails_L09_ok Slab32DataSmoothB02.panels_L09_ok <|
    smoothShard_step_lorenzList hFCut Slab32DataSmoothB02.smooth_bridge_L10_ok Slab32DataSmoothB02.tails_L10_ok Slab32DataSmoothB02.panels_L10_ok <|
    smoothShard_step_lorenzList hFCut Slab32DataSmoothB02.smooth_bridge_L11_ok Slab32DataSmoothB02.tails_L11_ok Slab32DataSmoothB02.panels_L11_ok <|
    smoothShard_step_lorenzList hFCut Slab32DataSmoothB03.smooth_bridge_L12_ok Slab32DataSmoothB03.tails_L12_ok Slab32DataSmoothB03.panels_L12_ok <|
    smoothShard_step_lorenzList hFCut Slab32DataSmoothB03.smooth_bridge_L13_ok Slab32DataSmoothB03.tails_L13_ok Slab32DataSmoothB03.panels_L13_ok <|
    smoothShard_step_lorenzList hFCut Slab32DataSmoothB03.smooth_bridge_L14_ok Slab32DataSmoothB03.tails_L14_ok Slab32DataSmoothB03.panels_L14_ok <|
    smoothShard_step_lorenzList hFCut Slab32DataSmoothB03.smooth_bridge_L15_ok Slab32DataSmoothB03.tails_L15_ok Slab32DataSmoothB03.panels_L15_ok <|
    smoothShard_step_lorenzList hFCut Slab32DataSmoothB04.smooth_bridge_L16_ok Slab32DataSmoothB04.tails_L16_ok Slab32DataSmoothB04.panels_L16_ok <|
    smoothShard_step_lorenzList hFCut Slab32DataSmoothB04.smooth_bridge_L17_ok Slab32DataSmoothB04.tails_L17_ok Slab32DataSmoothB04.panels_L17_ok <|
    smoothShard_step_lorenzList hFCut Slab32DataSmoothB04.smooth_bridge_L18_ok Slab32DataSmoothB04.tails_L18_ok Slab32DataSmoothB04.panels_L18_ok <|
    smoothShard_step_lorenzList hFCut Slab32DataSmoothB04.smooth_bridge_L19_ok Slab32DataSmoothB04.tails_L19_ok Slab32DataSmoothB04.panels_L19_ok <|
    smoothShard_step_lorenzList hFCut Slab32DataSmoothB05.smooth_bridge_L20_ok Slab32DataSmoothB05.tails_L20_ok Slab32DataSmoothB05.panels_L20_ok <|
    smoothShard_step_lorenzList hFCut Slab32DataSmoothB05.smooth_bridge_L21_ok Slab32DataSmoothB05.tails_L21_ok Slab32DataSmoothB05.panels_L21_ok <|
    smoothShard_step_lorenzList hFCut Slab32DataSmoothB05.smooth_bridge_L22_ok Slab32DataSmoothB05.tails_L22_ok Slab32DataSmoothB05.panels_L22_ok <|
    (fun _ _ hs => by cases hs)) hSmLor

/-- **Interior Slab32 (`ρ ∈ [389 / 500, 4 / 5]`, Lorenz + Fourier-Excl 100% Discharged)**:
strict `< F₉(ρ)` on `InInteriorD` modulo ONLY `Slab32FourierCutHyp`! -/
theorem slab32_strict_noLor (hFCut : Slab32FourierCutHyp) : SlabStrict (389 / 500) (4 / 5) := by
  have hSub : ∀ iv ∈ Slab32Data.subSlabs, ∃ g : RootGrid3D IntLeaf,
      checkRootGrid3D (checkIntLeaf true true Slab32Data.fourierExcls Slab32Data.leafShards Slab32Data.smoothShards)
        ⟨iv.lo, iv.hi, Slab32Data.domain.bLo, Slab32Data.domain.bHi, Slab32Data.domain.vLo, Slab32Data.domain.vHi⟩ g = true := by
    intro iv hiv
    simp only [Slab32Data.subSlabs, List.mem_cons, List.not_mem_nil, or_false] at hiv
    rcases hiv with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨Slab32Data.sub0Grid, Slab32Data.sub0_ok⟩
    · exact ⟨Slab32Data.sub1Grid, Slab32Data.sub1_ok⟩
    · exact ⟨Slab32Data.sub2Grid, Slab32Data.sub2_ok⟩
    · exact ⟨Slab32Data.sub3Grid, Slab32Data.sub3_ok⟩
    · exact ⟨Slab32Data.sub4Grid, Slab32Data.sub4_ok⟩
    · exact ⟨Slab32Data.sub5Grid, Slab32Data.sub5_ok⟩
  rw [← show Slab32Data.domain.rLo.toReal = 389 / 500 by simp [Slab32Data.domain, QInt.toReal],
      ← show Slab32Data.domain.rHi.toReal = 4 / 5 by simp [Slab32Data.domain, QInt.toReal]]
  intro N g i₀ ρ
  exact slabStrict_of_int_slabs (domain := Slab32Data.domain) (subSlabs := Slab32Data.subSlabs)
    (exclTable := Slab32Data.fourierExcls) (stdShards := Slab32Data.leafShards) (smoothShards := Slab32Data.smoothShards)
    (by simp [Slab32Data.domain, QInt.toReal])
    (by simp [Slab32Data.domain, QInt.toReal])
    (by simp [Slab32Data.domain, QInt.toReal])
    (by simp [Slab32Data.domain, QInt.toReal])
    Slab32Data.subSlabs_cover_ok hSub YuQ9.Interior.Fourier.slab32FourierExclHyp_uncond
    (slab32StdShards_certified_noLor hFCut) (slab32SmoothShards_certified_noLor hFCut)

end YuQ9.Interior
