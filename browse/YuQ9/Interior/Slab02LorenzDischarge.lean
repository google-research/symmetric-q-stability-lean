/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/
import YuQ9.Interior.LorenzAdapterSound
import YuQ9.Interior.Slab02Bridge
import YuQ9.Interior.Slab02LorenzSummaries
import YuQ9.Interior.Slab02LorenzC00
import YuQ9.Interior.Slab02LorenzC01
import YuQ9.Interior.Slab02LorenzC02
import YuQ9.Interior.Slab02LorenzC03
import YuQ9.Interior.Slab02LorenzPW
import YuQ9.Interior.Slab02LorenzP00
import YuQ9.Interior.Fourier.Slab02Excl

/-!
# `YuQ9.Interior.Slab02LorenzDischarge`: 100% Lorenz + Fourier-Exclusion Discharge for Slab02

Discharges ALL Lorenz cuts (`113` pure-1D `U1DEnvCert`s from
`YuQ9.Ell.InteriorAnchorsEnds`, `99` pointwise shards + `19`
frozen-dual patched shards)
AND ALL `fourier_w1d` exclusions (`YuQ9.Interior.Fourier.Slab02Excl`) for Slab02,
leaving ONLY `Slab02FourierCutHyp`!

ZERO `sorry`, ZERO `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

namespace YuQ9.Interior

open YuQ9.Cert YuQ9.Cert.LeafPolyBridge YuQ9.Interior.LorenzAdapter
open YuQ9.Interior.Slab02Data

private theorem slab02_allSummaries_valid :
    ∀ s ∈ Slab02LorenzSummaries.allSummaries, U1DSummaryValid s := by
  intro s hs
  unfold Slab02LorenzSummaries.allSummaries at hs
  simp only [List.mem_append] at hs
  rcases hs with hL | hR
  ·
    rcases hL with hL | hR
    ·
      rcases hL with hL | hR
      ·
        rw [← Slab02LorenzC00.summaries_eq] at hL
        exact u1dSummariesValid_of_endAnchor .low_r0400 Slab02LorenzC00.certs_ok s hL
      · rw [← Slab02LorenzC01.summaries_eq] at hR
        exact u1dSummariesValid_of_endAnchor .low_r0400 Slab02LorenzC01.certs_ok s hR
    · rw [← Slab02LorenzC02.summaries_eq] at hR
      exact u1dSummariesValid_of_endAnchor .low_r0400 Slab02LorenzC02.certs_ok s hR
  · rw [← Slab02LorenzC03.summaries_eq] at hR
    exact u1dSummariesValid_of_endAnchor .low_r0400 Slab02LorenzC03.certs_ok s hR

private theorem slab02StdShards_certified_noLor (hFCut : Slab02FourierCutHyp) :
    ∀ sh ∈ Slab02Data.leafShards, ∀ lf ∈ sh, LeafCertified true true lf := by
  exact
    shard_step_pointwise slab02_allSummaries_valid hFCut Slab02LorenzPW.pw_S00_ok Slab02DataB00.bridge_S00_ok Slab02Poly3D.S00.entries_ok <|
    shard_step_pointwise slab02_allSummaries_valid hFCut Slab02LorenzPW.pw_S01_ok Slab02DataB00.bridge_S01_ok Slab02Poly3D.S01.entries_ok <|
    shard_step_pointwise slab02_allSummaries_valid hFCut Slab02LorenzPW.pw_S02_ok Slab02DataB00.bridge_S02_ok Slab02Poly3D.S02.entries_ok <|
    shard_step_pointwise slab02_allSummaries_valid hFCut Slab02LorenzPW.pw_S03_ok Slab02DataB00.bridge_S03_ok Slab02Poly3D.S03.entries_ok <|
    shard_step_lorenz_or_patch slab02_allSummaries_valid hFCut Slab02LorenzP00.patch_S04_ok Slab02DataB00.bridge_S04_ok Slab02Poly3D.S04.entries_ok <|
    shard_step_pointwise slab02_allSummaries_valid hFCut Slab02LorenzPW.pw_S05_ok Slab02DataB00.bridge_S05_ok Slab02Poly3D.S05.entries_ok <|
    shard_step_pointwise slab02_allSummaries_valid hFCut Slab02LorenzPW.pw_S06_ok Slab02DataB00.bridge_S06_ok Slab02Poly3D.S06.entries_ok <|
    shard_step_pointwise slab02_allSummaries_valid hFCut Slab02LorenzPW.pw_S07_ok Slab02DataB00.bridge_S07_ok Slab02Poly3D.S07.entries_ok <|
    shard_step_pointwise slab02_allSummaries_valid hFCut Slab02LorenzPW.pw_S08_ok Slab02DataB01.bridge_S08_ok Slab02Poly3D.S08.entries_ok <|
    shard_step_pointwise slab02_allSummaries_valid hFCut Slab02LorenzPW.pw_S09_ok Slab02DataB01.bridge_S09_ok Slab02Poly3D.S09.entries_ok <|
    shard_step_pointwise slab02_allSummaries_valid hFCut Slab02LorenzPW.pw_S10_ok Slab02DataB01.bridge_S10_ok Slab02Poly3D.S10.entries_ok <|
    shard_step_pointwise slab02_allSummaries_valid hFCut Slab02LorenzPW.pw_S100_ok Slab02DataB01.bridge_S100_ok Slab02Poly3D.S100.entries_ok <|
    shard_step_lorenz_or_patch slab02_allSummaries_valid hFCut Slab02LorenzP00.patch_S101_ok Slab02DataB01.bridge_S101_ok Slab02Poly3D.S101.entries_ok <|
    shard_step_pointwise slab02_allSummaries_valid hFCut Slab02LorenzPW.pw_S102_ok Slab02DataB01.bridge_S102_ok Slab02Poly3D.S102.entries_ok <|
    shard_step_pointwise slab02_allSummaries_valid hFCut Slab02LorenzPW.pw_S103_ok Slab02DataB01.bridge_S103_ok Slab02Poly3D.S103.entries_ok <|
    shard_step_pointwise slab02_allSummaries_valid hFCut Slab02LorenzPW.pw_S104_ok Slab02DataB01.bridge_S104_ok Slab02Poly3D.S104.entries_ok <|
    shard_step_lorenz_or_patch slab02_allSummaries_valid hFCut Slab02LorenzP00.patch_S105_ok Slab02DataB02.bridge_S105_ok Slab02Poly3D.S105.entries_ok <|
    shard_step_lorenz_or_patch slab02_allSummaries_valid hFCut Slab02LorenzP00.patch_S106_ok Slab02DataB02.bridge_S106_ok Slab02Poly3D.S106.entries_ok <|
    shard_step_pointwise slab02_allSummaries_valid hFCut Slab02LorenzPW.pw_S107_ok Slab02DataB02.bridge_S107_ok Slab02Poly3D.S107.entries_ok <|
    shard_step_pointwise slab02_allSummaries_valid hFCut Slab02LorenzPW.pw_S108_ok Slab02DataB02.bridge_S108_ok Slab02Poly3D.S108.entries_ok <|
    shard_step_pointwise slab02_allSummaries_valid hFCut Slab02LorenzPW.pw_S109_ok Slab02DataB02.bridge_S109_ok Slab02Poly3D.S109.entries_ok <|
    shard_step_pointwise slab02_allSummaries_valid hFCut Slab02LorenzPW.pw_S11_ok Slab02DataB02.bridge_S11_ok Slab02Poly3D.S11.entries_ok <|
    shard_step_lorenz_or_patch slab02_allSummaries_valid hFCut Slab02LorenzP00.patch_S110_ok Slab02DataB02.bridge_S110_ok Slab02Poly3D.S110.entries_ok <|
    shard_step_pointwise slab02_allSummaries_valid hFCut Slab02LorenzPW.pw_S111_ok Slab02DataB02.bridge_S111_ok Slab02Poly3D.S111.entries_ok <|
    shard_step_pointwise slab02_allSummaries_valid hFCut Slab02LorenzPW.pw_S112_ok Slab02DataB03.bridge_S112_ok Slab02Poly3D.S112.entries_ok <|
    shard_step_pointwise slab02_allSummaries_valid hFCut Slab02LorenzPW.pw_S113_ok Slab02DataB03.bridge_S113_ok Slab02Poly3D.S113.entries_ok <|
    shard_step_pointwise slab02_allSummaries_valid hFCut Slab02LorenzPW.pw_S114_ok Slab02DataB03.bridge_S114_ok Slab02Poly3D.S114.entries_ok <|
    shard_step_pointwise slab02_allSummaries_valid hFCut Slab02LorenzPW.pw_S115_ok Slab02DataB03.bridge_S115_ok Slab02Poly3D.S115.entries_ok <|
    shard_step_pointwise slab02_allSummaries_valid hFCut Slab02LorenzPW.pw_S116_ok Slab02DataB03.bridge_S116_ok Slab02Poly3D.S116.entries_ok <|
    shard_step_pointwise slab02_allSummaries_valid hFCut Slab02LorenzPW.pw_S117_ok Slab02DataB03.bridge_S117_ok Slab02Poly3D.S117.entries_ok <|
    shard_step_lorenz_or_patch slab02_allSummaries_valid hFCut Slab02LorenzP00.patch_S12_ok Slab02DataB03.bridge_S12_ok Slab02Poly3D.S12.entries_ok <|
    shard_step_pointwise slab02_allSummaries_valid hFCut Slab02LorenzPW.pw_S13_ok Slab02DataB03.bridge_S13_ok Slab02Poly3D.S13.entries_ok <|
    shard_step_pointwise slab02_allSummaries_valid hFCut Slab02LorenzPW.pw_S14_ok Slab02DataB04.bridge_S14_ok Slab02Poly3D.S14.entries_ok <|
    shard_step_pointwise slab02_allSummaries_valid hFCut Slab02LorenzPW.pw_S15_ok Slab02DataB04.bridge_S15_ok Slab02Poly3D.S15.entries_ok <|
    shard_step_pointwise slab02_allSummaries_valid hFCut Slab02LorenzPW.pw_S16_ok Slab02DataB04.bridge_S16_ok Slab02Poly3D.S16.entries_ok <|
    shard_step_pointwise slab02_allSummaries_valid hFCut Slab02LorenzPW.pw_S17_ok Slab02DataB04.bridge_S17_ok Slab02Poly3D.S17.entries_ok <|
    shard_step_pointwise slab02_allSummaries_valid hFCut Slab02LorenzPW.pw_S18_ok Slab02DataB04.bridge_S18_ok Slab02Poly3D.S18.entries_ok <|
    shard_step_pointwise slab02_allSummaries_valid hFCut Slab02LorenzPW.pw_S19_ok Slab02DataB04.bridge_S19_ok Slab02Poly3D.S19.entries_ok <|
    shard_step_pointwise slab02_allSummaries_valid hFCut Slab02LorenzPW.pw_S20_ok Slab02DataB04.bridge_S20_ok Slab02Poly3D.S20.entries_ok <|
    shard_step_lorenz_or_patch slab02_allSummaries_valid hFCut Slab02LorenzP00.patch_S21_ok Slab02DataB04.bridge_S21_ok Slab02Poly3D.S21.entries_ok <|
    shard_step_pointwise slab02_allSummaries_valid hFCut Slab02LorenzPW.pw_S22_ok Slab02DataB05.bridge_S22_ok Slab02Poly3D.S22.entries_ok <|
    shard_step_pointwise slab02_allSummaries_valid hFCut Slab02LorenzPW.pw_S23_ok Slab02DataB05.bridge_S23_ok Slab02Poly3D.S23.entries_ok <|
    shard_step_pointwise slab02_allSummaries_valid hFCut Slab02LorenzPW.pw_S24_ok Slab02DataB05.bridge_S24_ok Slab02Poly3D.S24.entries_ok <|
    shard_step_pointwise slab02_allSummaries_valid hFCut Slab02LorenzPW.pw_S25_ok Slab02DataB05.bridge_S25_ok Slab02Poly3D.S25.entries_ok <|
    shard_step_pointwise slab02_allSummaries_valid hFCut Slab02LorenzPW.pw_S26_ok Slab02DataB05.bridge_S26_ok Slab02Poly3D.S26.entries_ok <|
    shard_step_pointwise slab02_allSummaries_valid hFCut Slab02LorenzPW.pw_S27_ok Slab02DataB05.bridge_S27_ok Slab02Poly3D.S27.entries_ok <|
    shard_step_pointwise slab02_allSummaries_valid hFCut Slab02LorenzPW.pw_S28_ok Slab02DataB05.bridge_S28_ok Slab02Poly3D.S28.entries_ok <|
    shard_step_pointwise slab02_allSummaries_valid hFCut Slab02LorenzPW.pw_S29_ok Slab02DataB05.bridge_S29_ok Slab02Poly3D.S29.entries_ok <|
    shard_step_pointwise slab02_allSummaries_valid hFCut Slab02LorenzPW.pw_S30_ok Slab02DataB06.bridge_S30_ok Slab02Poly3D.S30.entries_ok <|
    shard_step_pointwise slab02_allSummaries_valid hFCut Slab02LorenzPW.pw_S31_ok Slab02DataB06.bridge_S31_ok Slab02Poly3D.S31.entries_ok <|
    shard_step_pointwise slab02_allSummaries_valid hFCut Slab02LorenzPW.pw_S32_ok Slab02DataB06.bridge_S32_ok Slab02Poly3D.S32.entries_ok <|
    shard_step_pointwise slab02_allSummaries_valid hFCut Slab02LorenzPW.pw_S33_ok Slab02DataB06.bridge_S33_ok Slab02Poly3D.S33.entries_ok <|
    shard_step_pointwise slab02_allSummaries_valid hFCut Slab02LorenzPW.pw_S34_ok Slab02DataB06.bridge_S34_ok Slab02Poly3D.S34.entries_ok <|
    shard_step_pointwise slab02_allSummaries_valid hFCut Slab02LorenzPW.pw_S35_ok Slab02DataB06.bridge_S35_ok Slab02Poly3D.S35.entries_ok <|
    shard_step_pointwise slab02_allSummaries_valid hFCut Slab02LorenzPW.pw_S36_ok Slab02DataB06.bridge_S36_ok Slab02Poly3D.S36.entries_ok <|
    shard_step_pointwise slab02_allSummaries_valid hFCut Slab02LorenzPW.pw_S37_ok Slab02DataB06.bridge_S37_ok Slab02Poly3D.S37.entries_ok <|
    shard_step_lorenz_or_patch slab02_allSummaries_valid hFCut Slab02LorenzP00.patch_S38_ok Slab02DataB07.bridge_S38_ok Slab02Poly3D.S38.entries_ok <|
    shard_step_pointwise slab02_allSummaries_valid hFCut Slab02LorenzPW.pw_S39_ok Slab02DataB07.bridge_S39_ok Slab02Poly3D.S39.entries_ok <|
    shard_step_lorenz_or_patch slab02_allSummaries_valid hFCut Slab02LorenzP00.patch_S40_ok Slab02DataB07.bridge_S40_ok Slab02Poly3D.S40.entries_ok <|
    shard_step_pointwise slab02_allSummaries_valid hFCut Slab02LorenzPW.pw_S41_ok Slab02DataB07.bridge_S41_ok Slab02Poly3D.S41.entries_ok <|
    shard_step_lorenz_or_patch slab02_allSummaries_valid hFCut Slab02LorenzP00.patch_S42_ok Slab02DataB07.bridge_S42_ok Slab02Poly3D.S42.entries_ok <|
    shard_step_pointwise slab02_allSummaries_valid hFCut Slab02LorenzPW.pw_S43_ok Slab02DataB07.bridge_S43_ok Slab02Poly3D.S43.entries_ok <|
    shard_step_pointwise slab02_allSummaries_valid hFCut Slab02LorenzPW.pw_S44_ok Slab02DataB07.bridge_S44_ok Slab02Poly3D.S44.entries_ok <|
    shard_step_pointwise slab02_allSummaries_valid hFCut Slab02LorenzPW.pw_S45_ok Slab02DataB07.bridge_S45_ok Slab02Poly3D.S45.entries_ok <|
    shard_step_pointwise slab02_allSummaries_valid hFCut Slab02LorenzPW.pw_S46_ok Slab02DataB08.bridge_S46_ok Slab02Poly3D.S46.entries_ok <|
    shard_step_lorenz_or_patch slab02_allSummaries_valid hFCut Slab02LorenzP00.patch_S47_ok Slab02DataB08.bridge_S47_ok Slab02Poly3D.S47.entries_ok <|
    shard_step_lorenz_or_patch slab02_allSummaries_valid hFCut Slab02LorenzP00.patch_S48_ok Slab02DataB08.bridge_S48_ok Slab02Poly3D.S48.entries_ok <|
    shard_step_pointwise slab02_allSummaries_valid hFCut Slab02LorenzPW.pw_S49_ok Slab02DataB08.bridge_S49_ok Slab02Poly3D.S49.entries_ok <|
    shard_step_lorenz_or_patch slab02_allSummaries_valid hFCut Slab02LorenzP00.patch_S50_ok Slab02DataB08.bridge_S50_ok Slab02Poly3D.S50.entries_ok <|
    shard_step_pointwise slab02_allSummaries_valid hFCut Slab02LorenzPW.pw_S51_ok Slab02DataB08.bridge_S51_ok Slab02Poly3D.S51.entries_ok <|
    shard_step_pointwise slab02_allSummaries_valid hFCut Slab02LorenzPW.pw_S52_ok Slab02DataB08.bridge_S52_ok Slab02Poly3D.S52.entries_ok <|
    shard_step_pointwise slab02_allSummaries_valid hFCut Slab02LorenzPW.pw_S53_ok Slab02DataB08.bridge_S53_ok Slab02Poly3D.S53.entries_ok <|
    shard_step_pointwise slab02_allSummaries_valid hFCut Slab02LorenzPW.pw_S54_ok Slab02DataB09.bridge_S54_ok Slab02Poly3D.S54.entries_ok <|
    shard_step_lorenz_or_patch slab02_allSummaries_valid hFCut Slab02LorenzP00.patch_S55_ok Slab02DataB09.bridge_S55_ok Slab02Poly3D.S55.entries_ok <|
    shard_step_pointwise slab02_allSummaries_valid hFCut Slab02LorenzPW.pw_S56_ok Slab02DataB09.bridge_S56_ok Slab02Poly3D.S56.entries_ok <|
    shard_step_pointwise slab02_allSummaries_valid hFCut Slab02LorenzPW.pw_S57_ok Slab02DataB09.bridge_S57_ok Slab02Poly3D.S57.entries_ok <|
    shard_step_pointwise slab02_allSummaries_valid hFCut Slab02LorenzPW.pw_S58_ok Slab02DataB09.bridge_S58_ok Slab02Poly3D.S58.entries_ok <|
    shard_step_pointwise slab02_allSummaries_valid hFCut Slab02LorenzPW.pw_S59_ok Slab02DataB09.bridge_S59_ok Slab02Poly3D.S59.entries_ok <|
    shard_step_pointwise slab02_allSummaries_valid hFCut Slab02LorenzPW.pw_S60_ok Slab02DataB09.bridge_S60_ok Slab02Poly3D.S60.entries_ok <|
    shard_step_pointwise slab02_allSummaries_valid hFCut Slab02LorenzPW.pw_S61_ok Slab02DataB09.bridge_S61_ok Slab02Poly3D.S61.entries_ok <|
    shard_step_lorenz_or_patch slab02_allSummaries_valid hFCut Slab02LorenzP00.patch_S62_ok Slab02DataB10.bridge_S62_ok Slab02Poly3D.S62.entries_ok <|
    shard_step_pointwise slab02_allSummaries_valid hFCut Slab02LorenzPW.pw_S63_ok Slab02DataB10.bridge_S63_ok Slab02Poly3D.S63.entries_ok <|
    shard_step_pointwise slab02_allSummaries_valid hFCut Slab02LorenzPW.pw_S64_ok Slab02DataB10.bridge_S64_ok Slab02Poly3D.S64.entries_ok <|
    shard_step_pointwise slab02_allSummaries_valid hFCut Slab02LorenzPW.pw_S65_ok Slab02DataB10.bridge_S65_ok Slab02Poly3D.S65.entries_ok <|
    shard_step_pointwise slab02_allSummaries_valid hFCut Slab02LorenzPW.pw_S66_ok Slab02DataB10.bridge_S66_ok Slab02Poly3D.S66.entries_ok <|
    shard_step_lorenz_or_patch slab02_allSummaries_valid hFCut Slab02LorenzP00.patch_S67_ok Slab02DataB10.bridge_S67_ok Slab02Poly3D.S67.entries_ok <|
    shard_step_pointwise slab02_allSummaries_valid hFCut Slab02LorenzPW.pw_S68_ok Slab02DataB10.bridge_S68_ok Slab02Poly3D.S68.entries_ok <|
    shard_step_pointwise slab02_allSummaries_valid hFCut Slab02LorenzPW.pw_S69_ok Slab02DataB10.bridge_S69_ok Slab02Poly3D.S69.entries_ok <|
    shard_step_pointwise slab02_allSummaries_valid hFCut Slab02LorenzPW.pw_S70_ok Slab02DataB11.bridge_S70_ok Slab02Poly3D.S70.entries_ok <|
    shard_step_pointwise slab02_allSummaries_valid hFCut Slab02LorenzPW.pw_S71_ok Slab02DataB11.bridge_S71_ok Slab02Poly3D.S71.entries_ok <|
    shard_step_pointwise slab02_allSummaries_valid hFCut Slab02LorenzPW.pw_S72_ok Slab02DataB11.bridge_S72_ok Slab02Poly3D.S72.entries_ok <|
    shard_step_pointwise slab02_allSummaries_valid hFCut Slab02LorenzPW.pw_S73_ok Slab02DataB11.bridge_S73_ok Slab02Poly3D.S73.entries_ok <|
    shard_step_pointwise slab02_allSummaries_valid hFCut Slab02LorenzPW.pw_S74_ok Slab02DataB11.bridge_S74_ok Slab02Poly3D.S74.entries_ok <|
    shard_step_pointwise slab02_allSummaries_valid hFCut Slab02LorenzPW.pw_S75_ok Slab02DataB11.bridge_S75_ok Slab02Poly3D.S75.entries_ok <|
    shard_step_lorenz_or_patch slab02_allSummaries_valid hFCut Slab02LorenzP00.patch_S76_ok Slab02DataB11.bridge_S76_ok Slab02Poly3D.S76.entries_ok <|
    shard_step_pointwise slab02_allSummaries_valid hFCut Slab02LorenzPW.pw_S77_ok Slab02DataB11.bridge_S77_ok Slab02Poly3D.S77.entries_ok <|
    shard_step_pointwise slab02_allSummaries_valid hFCut Slab02LorenzPW.pw_S78_ok Slab02DataB12.bridge_S78_ok Slab02Poly3D.S78.entries_ok <|
    shard_step_pointwise slab02_allSummaries_valid hFCut Slab02LorenzPW.pw_S79_ok Slab02DataB12.bridge_S79_ok Slab02Poly3D.S79.entries_ok <|
    shard_step_pointwise slab02_allSummaries_valid hFCut Slab02LorenzPW.pw_S80_ok Slab02DataB12.bridge_S80_ok Slab02Poly3D.S80.entries_ok <|
    shard_step_pointwise slab02_allSummaries_valid hFCut Slab02LorenzPW.pw_S81_ok Slab02DataB12.bridge_S81_ok Slab02Poly3D.S81.entries_ok <|
    shard_step_pointwise slab02_allSummaries_valid hFCut Slab02LorenzPW.pw_S82_ok Slab02DataB12.bridge_S82_ok Slab02Poly3D.S82.entries_ok <|
    shard_step_pointwise slab02_allSummaries_valid hFCut Slab02LorenzPW.pw_S83_ok Slab02DataB12.bridge_S83_ok Slab02Poly3D.S83.entries_ok <|
    shard_step_pointwise slab02_allSummaries_valid hFCut Slab02LorenzPW.pw_S84_ok Slab02DataB12.bridge_S84_ok Slab02Poly3D.S84.entries_ok <|
    shard_step_pointwise slab02_allSummaries_valid hFCut Slab02LorenzPW.pw_S85_ok Slab02DataB12.bridge_S85_ok Slab02Poly3D.S85.entries_ok <|
    shard_step_lorenz_or_patch slab02_allSummaries_valid hFCut Slab02LorenzP00.patch_S86_ok Slab02DataB13.bridge_S86_ok Slab02Poly3D.S86.entries_ok <|
    shard_step_pointwise slab02_allSummaries_valid hFCut Slab02LorenzPW.pw_S87_ok Slab02DataB13.bridge_S87_ok Slab02Poly3D.S87.entries_ok <|
    shard_step_pointwise slab02_allSummaries_valid hFCut Slab02LorenzPW.pw_S88_ok Slab02DataB13.bridge_S88_ok Slab02Poly3D.S88.entries_ok <|
    shard_step_pointwise slab02_allSummaries_valid hFCut Slab02LorenzPW.pw_S89_ok Slab02DataB13.bridge_S89_ok Slab02Poly3D.S89.entries_ok <|
    shard_step_pointwise slab02_allSummaries_valid hFCut Slab02LorenzPW.pw_S90_ok Slab02DataB13.bridge_S90_ok Slab02Poly3D.S90.entries_ok <|
    shard_step_pointwise slab02_allSummaries_valid hFCut Slab02LorenzPW.pw_S91_ok Slab02DataB13.bridge_S91_ok Slab02Poly3D.S91.entries_ok <|
    shard_step_pointwise slab02_allSummaries_valid hFCut Slab02LorenzPW.pw_S92_ok Slab02DataB13.bridge_S92_ok Slab02Poly3D.S92.entries_ok <|
    shard_step_pointwise slab02_allSummaries_valid hFCut Slab02LorenzPW.pw_S93_ok Slab02DataB13.bridge_S93_ok Slab02Poly3D.S93.entries_ok <|
    shard_step_lorenz_or_patch slab02_allSummaries_valid hFCut Slab02LorenzP00.patch_S94_ok Slab02DataB14.bridge_S94_ok Slab02Poly3D.S94.entries_ok <|
    shard_step_pointwise slab02_allSummaries_valid hFCut Slab02LorenzPW.pw_S95_ok Slab02DataB14.bridge_S95_ok Slab02Poly3D.S95.entries_ok <|
    shard_step_pointwise slab02_allSummaries_valid hFCut Slab02LorenzPW.pw_S96_ok Slab02DataB14.bridge_S96_ok Slab02Poly3D.S96.entries_ok <|
    shard_step_pointwise slab02_allSummaries_valid hFCut Slab02LorenzPW.pw_S97_ok Slab02DataB14.bridge_S97_ok Slab02Poly3D.S97.entries_ok <|
    shard_step_pointwise slab02_allSummaries_valid hFCut Slab02LorenzPW.pw_S98_ok Slab02DataB14.bridge_S98_ok Slab02Poly3D.S98.entries_ok <|
    shard_step_pointwise slab02_allSummaries_valid hFCut Slab02LorenzPW.pw_S99_ok Slab02DataB14.bridge_S99_ok Slab02Poly3D.S99.entries_ok <|
    (fun _ hs => by cases hs)

private theorem slab02Lor_sub0_noW1Gt25 : gridNoW1Gt25 Slab02Data.sub0Grid = true := by decide +kernel
private theorem slab02Lor_sub1_noW1Gt25 : gridNoW1Gt25 Slab02Data.sub1Grid = true := by decide +kernel
private theorem slab02Lor_sub2_noW1Gt25 : gridNoW1Gt25 Slab02Data.sub2Grid = true := by decide +kernel
private theorem slab02Lor_sub3_noW1Gt25 : gridNoW1Gt25 Slab02Data.sub3Grid = true := by decide +kernel

/-- **Interior Slab02 (`ρ ∈ [17 / 50, 2 / 5]`, Lorenz + Fourier-Excl 100% Discharged)**:
strict `< F₉(ρ)` on `InInteriorD` modulo ONLY `Slab02FourierCutHyp`! -/
theorem slab02_strict_noLor (hFCut : Slab02FourierCutHyp) : SlabStrict (17 / 50) (2 / 5) := by
  have hSub : ∀ iv ∈ Slab02Data.subSlabs, ∃ g : RootGrid3D ExtLeaf,
      checkRootGrid3D (checkExtLeaf true true Slab02Data.fourierExcls Slab02Data.leafShards)
        ⟨iv.lo, iv.hi, Slab02Data.domain.bLo, Slab02Data.domain.bHi, Slab02Data.domain.vLo, Slab02Data.domain.vHi⟩ g = true ∧
      gridNoW1Gt25 g = true := by
    intro iv hiv
    simp only [Slab02Data.subSlabs, List.mem_cons, List.not_mem_nil, or_false] at hiv
    rcases hiv with rfl | rfl | rfl | rfl
    · exact ⟨Slab02Data.sub0Grid, Slab02Data.sub0_ok, slab02Lor_sub0_noW1Gt25⟩
    · exact ⟨Slab02Data.sub1Grid, Slab02Data.sub1_ok, slab02Lor_sub1_noW1Gt25⟩
    · exact ⟨Slab02Data.sub2Grid, Slab02Data.sub2_ok, slab02Lor_sub2_noW1Gt25⟩
    · exact ⟨Slab02Data.sub3Grid, Slab02Data.sub3_ok, slab02Lor_sub3_noW1Gt25⟩
  rw [← show Slab02Data.domain.rLo.toReal = 17 / 50 by simp [Slab02Data.domain, QInt.toReal],
      ← show Slab02Data.domain.rHi.toReal = 2 / 5 by simp [Slab02Data.domain, QInt.toReal]]
  intro N g i₀ ρ
  exact slabStrict_of_std_slabs (domain := Slab02Data.domain) (subSlabs := Slab02Data.subSlabs)
    (exclTable := Slab02Data.fourierExcls) (leafShards := Slab02Data.leafShards)
    (by simp [Slab02Data.domain, QInt.toReal])
    (by simp [Slab02Data.domain, QInt.toReal])
    (by simp [Slab02Data.domain, QInt.toReal])
    (by simp [Slab02Data.domain, QInt.toReal])
    Slab02Data.subSlabs_cover_ok hSub YuQ9.Interior.Fourier.slab02FourierExclHyp_uncond
    (slab02StdShards_certified_noLor hFCut)

end YuQ9.Interior
