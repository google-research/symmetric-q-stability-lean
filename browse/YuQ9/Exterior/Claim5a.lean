/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/
import YuQ9.Cert.LeafPolyBridge
import YuQ9.Exterior.Claim5aDataGrid
import YuQ9.Exterior.Claim5aDataB00
import YuQ9.Exterior.Claim5aDataB01
import YuQ9.Exterior.Claim5aDataB02
import YuQ9.Exterior.Claim5aDataB03
import YuQ9.Exterior.Claim5aDataB04
import YuQ9.Exterior.Claim5aDataB05
import YuQ9.Exterior.Claim5aDataB06
import YuQ9.Exterior.Claim5aDataB07
import YuQ9.Exterior.HighRhoPoly3D
import YuQ9.Exterior.BaseBridge
import YuQ9.Exterior.Claim4Scalar

/-!
# `YuQ9.Exterior.Claim5a`: Complete Claim 5a High-`ρ` Subcover (`ρ ∈ [15/16, 99/100]`, `d(g) ≥ 1/32`)

Assembles all `1,717` leaves of `exterior_high_rho_cover.json`:
- `230` non-Fourier exclusions (`114` `w1_range`, `86` `source_parseval`, `15` `refined`,
  `12` `island_khintchine`, `3` `stein97`) checked via `decide +kernel` in `Claim5aDataGrid.slab{0,1,2}_ok`,
- `36` `fourier_w1d` exclusions across `14` unique `(B, V)` boxes,
- `1,451` certified leaves (`4,353` states across `64` shards `S00..S63`) verified against
  `YuQ9.Exterior.HighRhoPoly3D.S00..S63` via `decide +kernel` in `Claim5aDataB00..B07`,
combined with `Claim4Scalar.claim4_high_scalar_strict` (for `W₁(g) ≤ 2/5`) and
`BaseBridge.claim1_structural_cap_uncond` (for `β ≤ 15/16` and `W₁(g) ≤ 29/32`),
modulo ONLY the finite Fourier cut (`45` entries) and exclusion (`14` entries) tables!
-/

set_option autoImplicit false

namespace YuQ9.Exterior

open YuQ9.Cert YuQ9.Cert.LeafPolyBridge
open YuQ9.Exterior.Claim5aData

/-- Finite `45`-entry Fourier cut validity hypothesis for Claim 5a High-`ρ`.
Matches `YuQ9.Cert.FourierEval.checkFourierCut` verbatim. -/
def HighRhoFourierCutHyp : Prop :=
  ∀ e ∈ Claim5aData.highRhoFourierCuts, FourierCutValid e

/-- Finite `14`-entry `fourier_w1d` box exclusion validity hypothesis for Claim 5a High-`ρ`.
Matches `YuQ9.Cert.FourierEval.checkFourierExcl` verbatim. -/
def HighRhoFourierExclHyp : Prop :=
  ∀ e ∈ Claim5aData.highRhoFourierExcls, FourierExclValid e

private theorem highRhoShards_noLorenz :
    shardsNoLorenz Claim5aData.highRhoLeafShards = true := by
  decide +kernel

private theorem slab0_noW1Gt25 : gridNoW1Gt25 slab0Grid = true := by decide +kernel
private theorem slab1_noW1Gt25 : gridNoW1Gt25 slab1Grid = true := by decide +kernel
private theorem slab2_noW1Gt25 : gridNoW1Gt25 slab2Grid = true := by decide +kernel

private lemma shard_step (hFCut : HighRhoFourierCutHyp)
    {sh : List CertLeafData} {rest : List (List CertLeafData)}
    {entries : List (ℕ × ℤ × Poly3D.Poly3DSpec × Poly3D.Poly3DCert)}
    (hbr : checkShardAgainstPoly3D highRhoFourierCuts true true sh entries = true)
    (hpo : entries.all (fun e => Poly3D.checkPoly3D e.2.2.1 e.2.2.2) = true)
    (htail : rest.all shardNoLorenz = true → ∀ s ∈ rest, ∀ lf ∈ s, LeafCertified true true lf) :
    (sh :: rest).all shardNoLorenz = true →
    ∀ s ∈ sh :: rest, ∀ lf ∈ s, LeafCertified true true lf := by
  intro hnl s hs
  simp only [List.all_cons, Bool.and_eq_true] at hnl
  rcases List.mem_cons.mp hs with rfl | hs'
  · exact checkShardAgainstPoly3D_sound hFCut (shardNoLorenz_sound hnl.1) hbr hpo
  · exact htail hnl.2 s hs'

private theorem highRhoLeafShards_certified (hFCut : HighRhoFourierCutHyp) :
    ∀ sh ∈ Claim5aData.highRhoLeafShards, ∀ lf ∈ sh, LeafCertified true true lf := by
  refine (
    shard_step hFCut Claim5aDataB00.bridge_S00_ok HighRhoPoly3D.S00.entries_ok <|
    shard_step hFCut Claim5aDataB00.bridge_S01_ok HighRhoPoly3D.S01.entries_ok <|
    shard_step hFCut Claim5aDataB00.bridge_S02_ok HighRhoPoly3D.S02.entries_ok <|
    shard_step hFCut Claim5aDataB00.bridge_S03_ok HighRhoPoly3D.S03.entries_ok <|
    shard_step hFCut Claim5aDataB00.bridge_S04_ok HighRhoPoly3D.S04.entries_ok <|
    shard_step hFCut Claim5aDataB00.bridge_S05_ok HighRhoPoly3D.S05.entries_ok <|
    shard_step hFCut Claim5aDataB00.bridge_S06_ok HighRhoPoly3D.S06.entries_ok <|
    shard_step hFCut Claim5aDataB00.bridge_S07_ok HighRhoPoly3D.S07.entries_ok <|
    shard_step hFCut Claim5aDataB01.bridge_S08_ok HighRhoPoly3D.S08.entries_ok <|
    shard_step hFCut Claim5aDataB01.bridge_S09_ok HighRhoPoly3D.S09.entries_ok <|
    shard_step hFCut Claim5aDataB01.bridge_S10_ok HighRhoPoly3D.S10.entries_ok <|
    shard_step hFCut Claim5aDataB01.bridge_S11_ok HighRhoPoly3D.S11.entries_ok <|
    shard_step hFCut Claim5aDataB01.bridge_S12_ok HighRhoPoly3D.S12.entries_ok <|
    shard_step hFCut Claim5aDataB01.bridge_S13_ok HighRhoPoly3D.S13.entries_ok <|
    shard_step hFCut Claim5aDataB01.bridge_S14_ok HighRhoPoly3D.S14.entries_ok <|
    shard_step hFCut Claim5aDataB01.bridge_S15_ok HighRhoPoly3D.S15.entries_ok <|
    shard_step hFCut Claim5aDataB02.bridge_S16_ok HighRhoPoly3D.S16.entries_ok <|
    shard_step hFCut Claim5aDataB02.bridge_S17_ok HighRhoPoly3D.S17.entries_ok <|
    shard_step hFCut Claim5aDataB02.bridge_S18_ok HighRhoPoly3D.S18.entries_ok <|
    shard_step hFCut Claim5aDataB02.bridge_S19_ok HighRhoPoly3D.S19.entries_ok <|
    shard_step hFCut Claim5aDataB02.bridge_S20_ok HighRhoPoly3D.S20.entries_ok <|
    shard_step hFCut Claim5aDataB02.bridge_S21_ok HighRhoPoly3D.S21.entries_ok <|
    shard_step hFCut Claim5aDataB02.bridge_S22_ok HighRhoPoly3D.S22.entries_ok <|
    shard_step hFCut Claim5aDataB02.bridge_S23_ok HighRhoPoly3D.S23.entries_ok <|
    shard_step hFCut Claim5aDataB03.bridge_S24_ok HighRhoPoly3D.S24.entries_ok <|
    shard_step hFCut Claim5aDataB03.bridge_S25_ok HighRhoPoly3D.S25.entries_ok <|
    shard_step hFCut Claim5aDataB03.bridge_S26_ok HighRhoPoly3D.S26.entries_ok <|
    shard_step hFCut Claim5aDataB03.bridge_S27_ok HighRhoPoly3D.S27.entries_ok <|
    shard_step hFCut Claim5aDataB03.bridge_S28_ok HighRhoPoly3D.S28.entries_ok <|
    shard_step hFCut Claim5aDataB03.bridge_S29_ok HighRhoPoly3D.S29.entries_ok <|
    shard_step hFCut Claim5aDataB03.bridge_S30_ok HighRhoPoly3D.S30.entries_ok <|
    shard_step hFCut Claim5aDataB03.bridge_S31_ok HighRhoPoly3D.S31.entries_ok <|
    shard_step hFCut Claim5aDataB04.bridge_S32_ok HighRhoPoly3D.S32.entries_ok <|
    shard_step hFCut Claim5aDataB04.bridge_S33_ok HighRhoPoly3D.S33.entries_ok <|
    shard_step hFCut Claim5aDataB04.bridge_S34_ok HighRhoPoly3D.S34.entries_ok <|
    shard_step hFCut Claim5aDataB04.bridge_S35_ok HighRhoPoly3D.S35.entries_ok <|
    shard_step hFCut Claim5aDataB04.bridge_S36_ok HighRhoPoly3D.S36.entries_ok <|
    shard_step hFCut Claim5aDataB04.bridge_S37_ok HighRhoPoly3D.S37.entries_ok <|
    shard_step hFCut Claim5aDataB04.bridge_S38_ok HighRhoPoly3D.S38.entries_ok <|
    shard_step hFCut Claim5aDataB04.bridge_S39_ok HighRhoPoly3D.S39.entries_ok <|
    shard_step hFCut Claim5aDataB05.bridge_S40_ok HighRhoPoly3D.S40.entries_ok <|
    shard_step hFCut Claim5aDataB05.bridge_S41_ok HighRhoPoly3D.S41.entries_ok <|
    shard_step hFCut Claim5aDataB05.bridge_S42_ok HighRhoPoly3D.S42.entries_ok <|
    shard_step hFCut Claim5aDataB05.bridge_S43_ok HighRhoPoly3D.S43.entries_ok <|
    shard_step hFCut Claim5aDataB05.bridge_S44_ok HighRhoPoly3D.S44.entries_ok <|
    shard_step hFCut Claim5aDataB05.bridge_S45_ok HighRhoPoly3D.S45.entries_ok <|
    shard_step hFCut Claim5aDataB05.bridge_S46_ok HighRhoPoly3D.S46.entries_ok <|
    shard_step hFCut Claim5aDataB05.bridge_S47_ok HighRhoPoly3D.S47.entries_ok <|
    shard_step hFCut Claim5aDataB06.bridge_S48_ok HighRhoPoly3D.S48.entries_ok <|
    shard_step hFCut Claim5aDataB06.bridge_S49_ok HighRhoPoly3D.S49.entries_ok <|
    shard_step hFCut Claim5aDataB06.bridge_S50_ok HighRhoPoly3D.S50.entries_ok <|
    shard_step hFCut Claim5aDataB06.bridge_S51_ok HighRhoPoly3D.S51.entries_ok <|
    shard_step hFCut Claim5aDataB06.bridge_S52_ok HighRhoPoly3D.S52.entries_ok <|
    shard_step hFCut Claim5aDataB06.bridge_S53_ok HighRhoPoly3D.S53.entries_ok <|
    shard_step hFCut Claim5aDataB06.bridge_S54_ok HighRhoPoly3D.S54.entries_ok <|
    shard_step hFCut Claim5aDataB06.bridge_S55_ok HighRhoPoly3D.S55.entries_ok <|
    shard_step hFCut Claim5aDataB07.bridge_S56_ok HighRhoPoly3D.S56.entries_ok <|
    shard_step hFCut Claim5aDataB07.bridge_S57_ok HighRhoPoly3D.S57.entries_ok <|
    shard_step hFCut Claim5aDataB07.bridge_S58_ok HighRhoPoly3D.S58.entries_ok <|
    shard_step hFCut Claim5aDataB07.bridge_S59_ok HighRhoPoly3D.S59.entries_ok <|
    shard_step hFCut Claim5aDataB07.bridge_S60_ok HighRhoPoly3D.S60.entries_ok <|
    shard_step hFCut Claim5aDataB07.bridge_S61_ok HighRhoPoly3D.S61.entries_ok <|
    shard_step hFCut Claim5aDataB07.bridge_S62_ok HighRhoPoly3D.S62.entries_ok <|
    shard_step hFCut Claim5aDataB07.bridge_S63_ok HighRhoPoly3D.S63.entries_ok <|
    (fun _ _ hs => by cases hs)) highRhoShards_noLorenz

/-- **Claim 5a High-`ρ` Subcover (`ρ ∈ [15/16, 99/100]`, `d(g) ≥ 1/32`)**:
For every balanced monotone Boolean function `g : (Fin N → Bool) → ℝ` with `d(g) ≥ 1/32`
and every `ρ ∈ [15/16, 99/100]`, `E[F₉(T_ρ g)] < F₉(ρ)` strictly
(modulo `HighRhoFourierCutHyp` and `HighRhoFourierExclHyp`). -/
theorem claim5a_high_rho_strict
    (hFCut : HighRhoFourierCutHyp) (hFExcl : HighRhoFourierExclHyp)
    {N : ℕ} {g : (Fin N → Bool) → ℝ}
    (hbal : YuQ9.Spec.IsBalanced g) (hB : YuQ9.Spec.IsBoolean g)
    (hmono : YuQ9.Bridge.IsMonotone g) (hd : DistToDictatorsGe g (1 / 32))
    {ρ : ℝ} (hρ_lo : 15 / 16 ≤ ρ) (hρ_hi : ρ ≤ 99 / 100) :
    YuQ9.Spec.expect (fun x => YuQ9.Spec.F9 (YuQ9.Spec.noiseOp ρ g x)) < YuQ9.Spec.F9 ρ := by
  rcases le_or_gt (QStab.W1 g) (2 / 5) with hW1_le | hW1_gt
  · exact claim4_high_scalar_strict hbal hB hW1_le (by linarith) hρ_hi
  · obtain ⟨hfc_cap, hW1_cap⟩ := claim1_structural_cap_uncond hB hmono hd
    obtain ⟨i₀, hi₀_nn, hmax, hsq_le⟩ := exists_max_fc_coord hbal hB hmono
    have hv_lo : 0 ≤ QStab.W1 g - QStab.fc g {i₀} ^ 2 := by linarith
    have hv_hi : QStab.W1 g - QStab.fc g {i₀} ^ 2 ≤ 29 / 32 := by
      have : 0 ≤ QStab.fc g {i₀} ^ 2 := sq_nonneg _
      linarith
    have hmem : MemBox3D highRhoDomain ρ (QStab.fc g {i₀}) (QStab.W1 g - QStab.fc g {i₀} ^ 2) := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [highRhoDomain, QInt.toReal]; norm_num; linarith
      · simp only [highRhoDomain, QInt.toReal]; norm_num; linarith
      · simp only [highRhoDomain, QInt.toReal]; norm_num; linarith
      · simp only [highRhoDomain, QInt.toReal]; norm_num; exact hfc_cap i₀
      · simp only [highRhoDomain, QInt.toReal]; norm_num; linarith
      · simp only [highRhoDomain, QInt.toReal]; norm_num; linarith
    have hleaf := checkExtLeaf_sound (allow1 := true) (allow2 := true) (guardGt25 := true)
      (exclTable := highRhoFourierExcls) (leafShards := highRhoLeafShards)
      hFExcl (highRhoLeafShards_certified hFCut)
      hbal hB hmono hmax (fun _ => hW1_cap) (fun _ => le_of_lt hW1_gt) (fun h => by cases h)
    have hleaf' : ∀ (box : Box3D) (lf : ExtLeaf),
        YuQ9.Cert.band (isNotW1Gt25 lf) (checkExtLeaf true true highRhoFourierExcls highRhoLeafShards box lf) = true →
        ∀ r β v, MemBox3D box r β v →
          β = QStab.fc g {i₀} → v = QStab.W1 g - QStab.fc g {i₀} ^ 2 →
          YuQ9.Spec.expect (fun x => YuQ9.Spec.F9 (YuQ9.Spec.noiseOp r g x)) < YuQ9.Spec.F9 r := by
      intro box lf hok
      exact hleaf box lf (by simpa using hok)
    have hcov : ∀ r β v, MemBox3D highRhoDomain r β v →
        β = QStab.fc g {i₀} → v = QStab.W1 g - QStab.fc g {i₀} ^ 2 →
        YuQ9.Spec.expect (fun x => YuQ9.Spec.F9 (YuQ9.Spec.noiseOp r g x)) < YuQ9.Spec.F9 r := by
      refine slabCover3D_sharded Claim5aData.highRhoSlabs_cover_ok ?_
      intro iv hiv
      simp only [highRhoSlabs, List.mem_cons, List.not_mem_nil, or_false] at hiv
      rcases hiv with rfl | rfl | rfl
      · exact rootGrid3D_sound hleaf' (checkRootGrid3D_strengthen_noW1Gt25 Claim5aData.slab0_ok slab0_noW1Gt25)
      · exact rootGrid3D_sound hleaf' (checkRootGrid3D_strengthen_noW1Gt25 Claim5aData.slab1_ok slab1_noW1Gt25)
      · exact rootGrid3D_sound hleaf' (checkRootGrid3D_strengthen_noW1Gt25 Claim5aData.slab2_ok slab2_noW1Gt25)
    exact hcov ρ (QStab.fc g {i₀}) (QStab.W1 g - QStab.fc g {i₀} ^ 2) hmem rfl rfl

end YuQ9.Exterior
