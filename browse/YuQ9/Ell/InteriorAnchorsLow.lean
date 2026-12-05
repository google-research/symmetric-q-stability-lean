/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/
import YuQ9.Ell.SOSChannelSound
import YuQ9.Ell.InteriorAnchorsLowData_r0400_s0
import YuQ9.Ell.InteriorAnchorsLowData_r0400_s1
import YuQ9.Ell.InteriorAnchorsLowData_r0430_s0
import YuQ9.Ell.InteriorAnchorsLowData_r0430_s1
import YuQ9.Ell.InteriorAnchorsLowData_r0465_s0
import YuQ9.Ell.InteriorAnchorsLowData_r0465_s1
import YuQ9.Ell.InteriorAnchorsLowData_r0480_s0
import YuQ9.Ell.InteriorAnchorsLowData_r0480_s1

/-!
# `YuQ9.Ell.InteriorAnchorsLow`: Certified Interior 4D SOS Anchor Ladder (Low-`r` Band)

Every 4D polynomial/sqrt-ideal SOS atom is verified by pure-kernel `decide +kernel` in its
dedicated pure-`Init` data shard and lifted here to `YuQ9.Ell.TwoPointValid` + `SOSChannelSound`
channel-bridge hypotheses (`hp` / `hs`), strictly using `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

namespace YuQ9.Ell.InteriorAnchorsLow

open YuQ9.Ell YuQ9.Ell.PolySOSEval YuQ9.Ell.SqrtIdealSOSEval YuQ9.Ell.SOSChannelEval

def low_r0400_rAnc : QVal := ⟨2, 5⟩
def low_r0400_polyCerts : List PolySOSCertKron := []
def low_r0400_sqrtCerts : List SqrtSOSCertKron := [YuQ9.Ell.InteriorAnchorsLowData_r0400_s0.low_r0400_s0, YuQ9.Ell.InteriorAnchorsLowData_r0400_s1.low_r0400_s1]
theorem low_r0400_hp : ∀ c ∈ low_r0400_polyCerts,
    checkPolySOSCertKron c = true ∧ (c.rNum : ℝ) / (c.rDen : ℝ) = evalQVal low_r0400_rAnc := by
  intro c hc; cases hc
theorem low_r0400_hs : ∀ c ∈ low_r0400_sqrtCerts,
    checkSqrtSOSCertKron c = true ∧ (c.rNum : ℝ) / (c.rDen : ℝ) = evalQVal low_r0400_rAnc := by
  intro c hc; simp only [low_r0400_sqrtCerts, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact ⟨YuQ9.Ell.InteriorAnchorsLowData_r0400_s0.low_r0400_s0_ok, by unfold evalQVal low_r0400_rAnc; rfl⟩
  · exact ⟨YuQ9.Ell.InteriorAnchorsLowData_r0400_s1.low_r0400_s1_ok, by unfold evalQVal low_r0400_rAnc; rfl⟩
theorem low_r0400_twoPointValid :
    TwoPointValid (evalQVal low_r0400_rAnc) (envelopePhi low_r0400_polyCerts low_r0400_sqrtCerts) := by
  refine twoPointValid_envelopePhi ?_ low_r0400_hp low_r0400_hs
  rw [abs_le]; unfold evalQVal low_r0400_rAnc; dsimp only; constructor <;> norm_num

def low_r0430_rAnc : QVal := ⟨43, 100⟩
def low_r0430_polyCerts : List PolySOSCertKron := []
def low_r0430_sqrtCerts : List SqrtSOSCertKron := [YuQ9.Ell.InteriorAnchorsLowData_r0430_s0.low_r0430_s0, YuQ9.Ell.InteriorAnchorsLowData_r0430_s1.low_r0430_s1]
theorem low_r0430_hp : ∀ c ∈ low_r0430_polyCerts,
    checkPolySOSCertKron c = true ∧ (c.rNum : ℝ) / (c.rDen : ℝ) = evalQVal low_r0430_rAnc := by
  intro c hc; cases hc
theorem low_r0430_hs : ∀ c ∈ low_r0430_sqrtCerts,
    checkSqrtSOSCertKron c = true ∧ (c.rNum : ℝ) / (c.rDen : ℝ) = evalQVal low_r0430_rAnc := by
  intro c hc; simp only [low_r0430_sqrtCerts, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact ⟨YuQ9.Ell.InteriorAnchorsLowData_r0430_s0.low_r0430_s0_ok, by unfold evalQVal low_r0430_rAnc; rfl⟩
  · exact ⟨YuQ9.Ell.InteriorAnchorsLowData_r0430_s1.low_r0430_s1_ok, by unfold evalQVal low_r0430_rAnc; rfl⟩
theorem low_r0430_twoPointValid :
    TwoPointValid (evalQVal low_r0430_rAnc) (envelopePhi low_r0430_polyCerts low_r0430_sqrtCerts) := by
  refine twoPointValid_envelopePhi ?_ low_r0430_hp low_r0430_hs
  rw [abs_le]; unfold evalQVal low_r0430_rAnc; dsimp only; constructor <;> norm_num

def low_r0465_rAnc : QVal := ⟨93, 200⟩
def low_r0465_polyCerts : List PolySOSCertKron := []
def low_r0465_sqrtCerts : List SqrtSOSCertKron := [YuQ9.Ell.InteriorAnchorsLowData_r0465_s0.low_r0465_s0, YuQ9.Ell.InteriorAnchorsLowData_r0465_s1.low_r0465_s1]
theorem low_r0465_hp : ∀ c ∈ low_r0465_polyCerts,
    checkPolySOSCertKron c = true ∧ (c.rNum : ℝ) / (c.rDen : ℝ) = evalQVal low_r0465_rAnc := by
  intro c hc; cases hc
theorem low_r0465_hs : ∀ c ∈ low_r0465_sqrtCerts,
    checkSqrtSOSCertKron c = true ∧ (c.rNum : ℝ) / (c.rDen : ℝ) = evalQVal low_r0465_rAnc := by
  intro c hc; simp only [low_r0465_sqrtCerts, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact ⟨YuQ9.Ell.InteriorAnchorsLowData_r0465_s0.low_r0465_s0_ok, by unfold evalQVal low_r0465_rAnc; rfl⟩
  · exact ⟨YuQ9.Ell.InteriorAnchorsLowData_r0465_s1.low_r0465_s1_ok, by unfold evalQVal low_r0465_rAnc; rfl⟩
theorem low_r0465_twoPointValid :
    TwoPointValid (evalQVal low_r0465_rAnc) (envelopePhi low_r0465_polyCerts low_r0465_sqrtCerts) := by
  refine twoPointValid_envelopePhi ?_ low_r0465_hp low_r0465_hs
  rw [abs_le]; unfold evalQVal low_r0465_rAnc; dsimp only; constructor <;> norm_num

def low_r0480_rAnc : QVal := ⟨12, 25⟩
def low_r0480_polyCerts : List PolySOSCertKron := []
def low_r0480_sqrtCerts : List SqrtSOSCertKron := [YuQ9.Ell.InteriorAnchorsLowData_r0480_s0.low_r0480_s0, YuQ9.Ell.InteriorAnchorsLowData_r0480_s1.low_r0480_s1]
theorem low_r0480_hp : ∀ c ∈ low_r0480_polyCerts,
    checkPolySOSCertKron c = true ∧ (c.rNum : ℝ) / (c.rDen : ℝ) = evalQVal low_r0480_rAnc := by
  intro c hc; cases hc
theorem low_r0480_hs : ∀ c ∈ low_r0480_sqrtCerts,
    checkSqrtSOSCertKron c = true ∧ (c.rNum : ℝ) / (c.rDen : ℝ) = evalQVal low_r0480_rAnc := by
  intro c hc; simp only [low_r0480_sqrtCerts, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact ⟨YuQ9.Ell.InteriorAnchorsLowData_r0480_s0.low_r0480_s0_ok, by unfold evalQVal low_r0480_rAnc; rfl⟩
  · exact ⟨YuQ9.Ell.InteriorAnchorsLowData_r0480_s1.low_r0480_s1_ok, by unfold evalQVal low_r0480_rAnc; rfl⟩
theorem low_r0480_twoPointValid :
    TwoPointValid (evalQVal low_r0480_rAnc) (envelopePhi low_r0480_polyCerts low_r0480_sqrtCerts) := by
  refine twoPointValid_envelopePhi ?_ low_r0480_hp low_r0480_hs
  rw [abs_le]; unfold evalQVal low_r0480_rAnc; dsimp only; constructor <;> norm_num

end YuQ9.Ell.InteriorAnchorsLow
