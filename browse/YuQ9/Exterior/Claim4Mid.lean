/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/
import YuQ9.Cert.LeafPolyBridge
import YuQ9.Exterior.Claim4MidData
import YuQ9.Exterior.Claim4MidDataBridge
import YuQ9.Exterior.MidPoly3D

/-!
# `YuQ9.Exterior.Claim4Mid`: Complete Claim 4 Mid Subcover (`ρ ∈ [1/4, 42/100]`, `W₁(g) ≤ 2/5`)

Assembles all `257` leaves of `exterior_w1_mid_cover.json`:
- `64` `w1_gt_2_5` exclusions (`B_lo² + V_lo > 2/5`) checked via `decide +kernel` in
  `Claim4MidData.midGrid_ok`,
- `193` certified leaves (`579` states across `16` shards `S00..S15`) verified against
  `YuQ9.Exterior.MidPoly3D.S00..S15` via `decide +kernel` in `Claim4MidDataBridge.bridge_S00..S15_ok`,
modulo ONLY the finite `34`-entry Fourier cut table `MidFourierHyp` (matching `FourierEval` verbatim!).
-/

set_option autoImplicit false

namespace YuQ9.Exterior

open YuQ9.Cert YuQ9.Cert.LeafPolyBridge
open YuQ9.Exterior.Claim4MidData

/-- Finite `34`-entry Fourier cut validity hypothesis for Claim 4 Mid (`w1d_tilt = 3`).
Matches `YuQ9.Cert.FourierEval.checkFourierCut` verbatim. -/
def MidFourierHyp : Prop :=
  ∀ e ∈ Claim4MidData.midFourierCuts, FourierCutValid e

private theorem midShards_noLorenz :
    shardsNoLorenz Claim4MidData.midLeafShards = true := by
  decide +kernel

private theorem midLeafShards_certified (hF : MidFourierHyp) :
    ∀ sh ∈ Claim4MidData.midLeafShards, ∀ lf ∈ sh, LeafCertified false false lf := by
  have hnl := shardsNoLorenz_sound midShards_noLorenz
  intro sh hsh
  simp only [midLeafShards, List.mem_cons, List.not_mem_nil, or_false] at hsh
  rcases hsh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                  rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkShardAgainstPoly3D_sound hF (hnl _ (by simp [midLeafShards])) Claim4MidDataBridge.bridge_S00_ok MidPoly3D.S00.entries_ok
  · exact checkShardAgainstPoly3D_sound hF (hnl _ (by simp [midLeafShards])) Claim4MidDataBridge.bridge_S01_ok MidPoly3D.S01.entries_ok
  · exact checkShardAgainstPoly3D_sound hF (hnl _ (by simp [midLeafShards])) Claim4MidDataBridge.bridge_S02_ok MidPoly3D.S02.entries_ok
  · exact checkShardAgainstPoly3D_sound hF (hnl _ (by simp [midLeafShards])) Claim4MidDataBridge.bridge_S03_ok MidPoly3D.S03.entries_ok
  · exact checkShardAgainstPoly3D_sound hF (hnl _ (by simp [midLeafShards])) Claim4MidDataBridge.bridge_S04_ok MidPoly3D.S04.entries_ok
  · exact checkShardAgainstPoly3D_sound hF (hnl _ (by simp [midLeafShards])) Claim4MidDataBridge.bridge_S05_ok MidPoly3D.S05.entries_ok
  · exact checkShardAgainstPoly3D_sound hF (hnl _ (by simp [midLeafShards])) Claim4MidDataBridge.bridge_S06_ok MidPoly3D.S06.entries_ok
  · exact checkShardAgainstPoly3D_sound hF (hnl _ (by simp [midLeafShards])) Claim4MidDataBridge.bridge_S07_ok MidPoly3D.S07.entries_ok
  · exact checkShardAgainstPoly3D_sound hF (hnl _ (by simp [midLeafShards])) Claim4MidDataBridge.bridge_S08_ok MidPoly3D.S08.entries_ok
  · exact checkShardAgainstPoly3D_sound hF (hnl _ (by simp [midLeafShards])) Claim4MidDataBridge.bridge_S09_ok MidPoly3D.S09.entries_ok
  · exact checkShardAgainstPoly3D_sound hF (hnl _ (by simp [midLeafShards])) Claim4MidDataBridge.bridge_S10_ok MidPoly3D.S10.entries_ok
  · exact checkShardAgainstPoly3D_sound hF (hnl _ (by simp [midLeafShards])) Claim4MidDataBridge.bridge_S11_ok MidPoly3D.S11.entries_ok
  · exact checkShardAgainstPoly3D_sound hF (hnl _ (by simp [midLeafShards])) Claim4MidDataBridge.bridge_S12_ok MidPoly3D.S12.entries_ok
  · exact checkShardAgainstPoly3D_sound hF (hnl _ (by simp [midLeafShards])) Claim4MidDataBridge.bridge_S13_ok MidPoly3D.S13.entries_ok
  · exact checkShardAgainstPoly3D_sound hF (hnl _ (by simp [midLeafShards])) Claim4MidDataBridge.bridge_S14_ok MidPoly3D.S14.entries_ok
  · exact checkShardAgainstPoly3D_sound hF (hnl _ (by simp [midLeafShards])) Claim4MidDataBridge.bridge_S15_ok MidPoly3D.S15.entries_ok

/-- **Claim 4 Mid Subcover (`ρ ∈ [1/4, 42/100]`, `W₁(g) ≤ 2/5`)**:
For every balanced monotone Boolean function `g : (Fin N → Bool) → ℝ` with `W₁(g) ≤ 2/5`
and every `ρ ∈ [1/4, 42/100]`, `E[F₉(T_ρ g)] < F₉(ρ)` strictly (modulo `MidFourierHyp`). -/
theorem claim4_mid_strict
    (hF : MidFourierHyp) {N : ℕ} {g : (Fin N → Bool) → ℝ}
    (hbal : YuQ9.Spec.IsBalanced g) (hB : YuQ9.Spec.IsBoolean g)
    (hmono : YuQ9.Bridge.IsMonotone g) (hW1 : QStab.W1 g ≤ 2 / 5)
    {ρ : ℝ} (hρ_lo : 1 / 4 ≤ ρ) (hρ_hi : ρ ≤ 42 / 100) :
    YuQ9.Spec.expect (fun x => YuQ9.Spec.F9 (YuQ9.Spec.noiseOp ρ g x)) < YuQ9.Spec.F9 ρ := by
  obtain ⟨i₀, hi₀_nn, hmax, hsq_le⟩ := exists_max_fc_coord hbal hB hmono
  have hβ_hi : QStab.fc g {i₀} ≤ 13 / 20 := by
    by_contra hlt
    push Not at hlt
    have hsq : (13 / 20 : ℝ) ^ 2 < QStab.fc g {i₀} ^ 2 := by nlinarith
    linarith [hsq_le, hW1]
  have hv_lo : 0 ≤ QStab.W1 g - QStab.fc g {i₀} ^ 2 := by linarith
  have hv_hi : QStab.W1 g - QStab.fc g {i₀} ^ 2 ≤ 2 / 5 := by
    have : 0 ≤ QStab.fc g {i₀} ^ 2 := sq_nonneg _
    linarith
  have hmem : MemBox3D midDomain ρ (QStab.fc g {i₀}) (QStab.W1 g - QStab.fc g {i₀} ^ 2) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [midDomain, QInt.toReal]; norm_num; linarith
    · simp only [midDomain, QInt.toReal]; norm_num; linarith
    · simp only [midDomain, QInt.toReal]; norm_num; linarith
    · simp only [midDomain, QInt.toReal]; norm_num; linarith
    · simp only [midDomain, QInt.toReal]; norm_num; linarith
    · simp only [midDomain, QInt.toReal]; norm_num; linarith
  have hleaf := checkExtLeaf_sound (allow1 := false) (allow2 := false) (guardGt25 := false)
    (exclTable := []) (leafShards := midLeafShards)
    (fun _ h => nomatch h) (midLeafShards_certified hF)
    hbal hB hmono hmax (fun h => by cases h) (fun h => by cases h) (fun _ => hW1)
  have hleaf' : ∀ (box : Box3D) (lf : ExtLeaf),
      checkExtLeaf false false [] midLeafShards box lf = true →
      ∀ r β v, MemBox3D box r β v →
        β = QStab.fc g {i₀} → v = QStab.W1 g - QStab.fc g {i₀} ^ 2 →
        YuQ9.Spec.expect (fun x => YuQ9.Spec.F9 (YuQ9.Spec.noiseOp r g x)) < YuQ9.Spec.F9 r := by
    intro box lf hok
    exact hleaf box lf (by simpa using hok)
  exact rootGrid3D_sound hleaf' Claim4MidData.midGrid_ok ρ (QStab.fc g {i₀})
    (QStab.W1 g - QStab.fc g {i₀} ^ 2) hmem rfl rfl

end YuQ9.Exterior
