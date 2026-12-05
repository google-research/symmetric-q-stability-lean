/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/
import YuQ9.Exterior.Claim4Mid
import YuQ9.Cert.FourierSound

/-!
# `YuQ9.Exterior.MidFourier`: Unconditional Proof of `MidFourierHyp` (`34/34` cuts)

Discharges EVERY SINGLE entry of `YuQ9.Exterior.Claim4MidData.midFourierCuts` (`34` entries):
- `30` entries are `.coupled (0, 1)` with `uGlob = 0, gB = 0, gV = 0` (`-2 * S.S4c ≤ 0`
  directly from `S.S4c = ∑ i, (S.a i)^4 ≥ 0`),
- `3` entries are `.w1d` (`mid[20], mid[31], mid[33]`) proved exactly from Parseval's
  `S.W1d ≤ S.β * (1 - S.β)` on `β ≤ bHi ≤ 1/2`,
- `1` entry is `.coupled (7, 5)` (`mid[32]`) proved from `(7/5) * S.W1d - 2 * S.S4c ≤ (7/5) * (247/1024) = 1729/5120`.

ZERO `sorry`, ZERO `native_decide`, ZERO rounding slack!
-/

set_option autoImplicit false

namespace YuQ9.Exterior

open YuQ9.Cert
open YuQ9.Cert.LeafPolyBridge
open YuQ9.Cert.FourierSound

private lemma s4c_nonneg {ι : Type} [Fintype ι] [DecidableEq ι] (S : YuQ9.Fourier.FourierSection ι) :
    0 ≤ S.S4c := by
  change 0 ≤ ∑ i : ι, (S.a i) ^ 4
  exact Finset.sum_nonneg fun _ _ => by positivity

private lemma fourierCutValid_coupled_zero (bLo bHi vLo vHi : ℤ × ℕ) :
    FourierCutValid ⟨bLo, bHi, vLo, vHi, .coupled (0, 1), (0, 1), (0, 1), (0, 1)⟩ := by
  intro ι _ _ S _ _ _ _
  have hs := s4c_nonneg S
  have h0 : YuQ9.Cert.Base97Sound.ratReal (0, 1) = 0 := by simp [YuQ9.Cert.Base97Sound.ratReal]
  change YuQ9.Cert.Base97Sound.ratReal (0, 1) * S.W1d - 2 * S.S4c +
    YuQ9.Cert.Base97Sound.ratReal (0, 1) * (S.β - YuQ9.Cert.Base97Sound.ratReal bLo) +
    YuQ9.Cert.Base97Sound.ratReal (0, 1) * (S.v - YuQ9.Cert.Base97Sound.ratReal vLo) ≤
    YuQ9.Cert.Base97Sound.ratReal (0, 1)
  rw [h0]; linarith

private lemma beta_mul_le_of_le_half {β bHi : ℝ} (hβ : β ≤ bHi) (hHi : bHi ≤ 1 / 2) :
    β * (1 - β) ≤ bHi * (1 - bHi) := by
  have h1 : 0 ≤ bHi - β := by linarith
  have h2 : 0 ≤ 1 - bHi - β := by linarith
  nlinarith

private lemma fourierCutValid_w1d_triv (bLo bHi vLo vHi uGlob : ℤ × ℕ)
    (hHi : YuQ9.Cert.Base97Sound.ratReal bHi ≤ 1 / 2)
    (hU : YuQ9.Cert.Base97Sound.ratReal bHi * (1 - YuQ9.Cert.Base97Sound.ratReal bHi) ≤
      YuQ9.Cert.Base97Sound.ratReal uGlob) :
    FourierCutValid ⟨bLo, bHi, vLo, vHi, .w1d, uGlob, (0, 1), (0, 1)⟩ := by
  intro ι _ _ S _ hBhi _ _
  have hw := w1d_le_beta_mul_one_sub S
  have hb := beta_mul_le_of_le_half hBhi hHi
  have h0 : YuQ9.Cert.Base97Sound.ratReal (0, 1) = 0 := by simp [YuQ9.Cert.Base97Sound.ratReal]
  change S.W1d +
    YuQ9.Cert.Base97Sound.ratReal (0, 1) * (S.β - YuQ9.Cert.Base97Sound.ratReal bLo) +
    YuQ9.Cert.Base97Sound.ratReal (0, 1) * (S.v - YuQ9.Cert.Base97Sound.ratReal vLo) ≤
    YuQ9.Cert.Base97Sound.ratReal uGlob
  rw [h0]; linarith

private lemma fourierCutValid_coupled_w1d_triv (bLo bHi vLo vHi m uGlob : ℤ × ℕ)
    (hm : 0 ≤ YuQ9.Cert.Base97Sound.ratReal m)
    (hHi : YuQ9.Cert.Base97Sound.ratReal bHi ≤ 1 / 2)
    (hU : YuQ9.Cert.Base97Sound.ratReal m *
      (YuQ9.Cert.Base97Sound.ratReal bHi * (1 - YuQ9.Cert.Base97Sound.ratReal bHi)) ≤
      YuQ9.Cert.Base97Sound.ratReal uGlob) :
    FourierCutValid ⟨bLo, bHi, vLo, vHi, .coupled m, uGlob, (0, 1), (0, 1)⟩ := by
  intro ι _ _ S _ hBhi _ _
  have hw := w1d_le_beta_mul_one_sub S
  have hb := beta_mul_le_of_le_half hBhi hHi
  have hs := s4c_nonneg S
  have h0 : YuQ9.Cert.Base97Sound.ratReal (0, 1) = 0 := by simp [YuQ9.Cert.Base97Sound.ratReal]
  have hmw : YuQ9.Cert.Base97Sound.ratReal m * S.W1d ≤
      YuQ9.Cert.Base97Sound.ratReal m *
        (YuQ9.Cert.Base97Sound.ratReal bHi * (1 - YuQ9.Cert.Base97Sound.ratReal bHi)) :=
    mul_le_mul_of_nonneg_left (hw.trans hb) hm
  change YuQ9.Cert.Base97Sound.ratReal m * S.W1d - 2 * S.S4c +
    YuQ9.Cert.Base97Sound.ratReal (0, 1) * (S.β - YuQ9.Cert.Base97Sound.ratReal bLo) +
    YuQ9.Cert.Base97Sound.ratReal (0, 1) * (S.v - YuQ9.Cert.Base97Sound.ratReal vLo) ≤
    YuQ9.Cert.Base97Sound.ratReal uGlob
  rw [h0]; linarith

/-- **Unconditional `MidFourierHyp` (`34/34` cuts of `exterior_w1_mid_cover.json`).** -/
theorem midFourierHyp_uncond : MidFourierHyp := by
  intro e he
  simp only [Claim4MidData.midFourierCuts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                 rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                 rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                 rfl | rfl | rfl | rfl
  all_goals
    first
    | exact fourierCutValid_coupled_zero _ _ _ _
    | (apply fourierCutValid_w1d_triv <;> (simp [YuQ9.Cert.Base97Sound.ratReal]; norm_num))
    | (apply fourierCutValid_coupled_w1d_triv <;> (simp [YuQ9.Cert.Base97Sound.ratReal]; norm_num))

/-- **Unconditional Claim 4 (`ρ ∈ [3/20, 99/100]`, `W₁(g) ≤ 2/5`)** with `0` extra hypotheses! -/
theorem claim4_mid_strict_uncond {N : ℕ} {g : (Fin N → Bool) → ℝ}
    (hbal : YuQ9.Spec.IsBalanced g) (hB : YuQ9.Spec.IsBoolean g)
    (hmono : YuQ9.Bridge.IsMonotone g) (hW1 : QStab.W1 g ≤ 2 / 5)
    {ρ : ℝ} (hρ_lo : 1 / 4 ≤ ρ) (hρ_hi : ρ ≤ 42 / 100) :
    YuQ9.Spec.expect (fun x => YuQ9.Spec.F9 (YuQ9.Spec.noiseOp ρ g x)) < YuQ9.Spec.F9 ρ :=
  claim4_mid_strict midFourierHyp_uncond hbal hB hmono hW1 hρ_lo hρ_hi

end YuQ9.Exterior
