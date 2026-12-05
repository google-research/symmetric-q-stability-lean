/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/
import YuQ9.Ell.SOSChannelSound
import YuQ9.Ell.InteriorAnchorsHighData_hi_r0820_p0
import YuQ9.Ell.InteriorAnchorsHighData_hi_r0820_p1
import YuQ9.Ell.InteriorAnchorsHighData_hi_r0800_p0
import YuQ9.Ell.InteriorAnchorsHighData_hi_r0800_p1
import YuQ9.Ell.InteriorAnchorsHighData_hi_r0797_p0
import YuQ9.Ell.InteriorAnchorsHighData_hi_r0797_p1
import YuQ9.Ell.InteriorAnchorsHighData_hi_r0795_p0
import YuQ9.Ell.InteriorAnchorsHighData_hi_r0795_p1
import YuQ9.Ell.InteriorAnchorsHighData_hi_r0789_p0
import YuQ9.Ell.InteriorAnchorsHighData_hi_r0789_p1
import YuQ9.Ell.InteriorAnchorsHighData_hi_r0778_p0
import YuQ9.Ell.InteriorAnchorsHighData_hi_r0778_p1
import YuQ9.Ell.InteriorAnchorsHighData_hi_r0767_p0
import YuQ9.Ell.InteriorAnchorsHighData_hi_r0767_p1
import YuQ9.Ell.InteriorAnchorsHighData_hi_r0756_p0
import YuQ9.Ell.InteriorAnchorsHighData_hi_r0756_p1
import YuQ9.Ell.InteriorAnchorsHighData_hi_r0746_p0
import YuQ9.Ell.InteriorAnchorsHighData_hi_r0746_p1
import YuQ9.Ell.InteriorAnchorsHighData_hi_r0735_p0
import YuQ9.Ell.InteriorAnchorsHighData_hi_r0735_p1
import YuQ9.Ell.InteriorAnchorsHighData_hi_r0725_p0
import YuQ9.Ell.InteriorAnchorsHighData_hi_r0725_p1

/-!
# `YuQ9.Ell.InteriorAnchorsHigh`: Certified Interior 4D SOS Anchor Ladder (High-`r` Band)

Every 4D polynomial/sqrt-ideal SOS atom is verified by pure-kernel `decide +kernel` in its
dedicated pure-`Init` data shard and lifted here to `YuQ9.Ell.TwoPointValid` + `SOSChannelSound`
channel-bridge hypotheses (`hp` / `hs`), strictly using `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

namespace YuQ9.Ell.InteriorAnchorsHigh

open YuQ9.Ell YuQ9.Ell.PolySOSEval YuQ9.Ell.SqrtIdealSOSEval YuQ9.Ell.SOSChannelEval

def hi_r0820_rAnc : QVal := ⟨41, 50⟩
def hi_r0820_polyCerts : List PolySOSCertKron := [YuQ9.Ell.InteriorAnchorsHighData_hi_r0820_p0.hi_r0820_p0, YuQ9.Ell.InteriorAnchorsHighData_hi_r0820_p1.hi_r0820_p1]
def hi_r0820_sqrtCerts : List SqrtSOSCertKron := []
theorem hi_r0820_hp : ∀ c ∈ hi_r0820_polyCerts,
    checkPolySOSCertKron c = true ∧ (c.rNum : ℝ) / (c.rDen : ℝ) = evalQVal hi_r0820_rAnc := by
  intro c hc; simp only [hi_r0820_polyCerts, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact ⟨YuQ9.Ell.InteriorAnchorsHighData_hi_r0820_p0.hi_r0820_p0_ok, by unfold evalQVal hi_r0820_rAnc; rfl⟩
  · exact ⟨YuQ9.Ell.InteriorAnchorsHighData_hi_r0820_p1.hi_r0820_p1_ok, by unfold evalQVal hi_r0820_rAnc; rfl⟩
theorem hi_r0820_hs : ∀ c ∈ hi_r0820_sqrtCerts,
    checkSqrtSOSCertKron c = true ∧ (c.rNum : ℝ) / (c.rDen : ℝ) = evalQVal hi_r0820_rAnc := by
  intro c hc; cases hc
theorem hi_r0820_twoPointValid :
    TwoPointValid (evalQVal hi_r0820_rAnc) (envelopePhi hi_r0820_polyCerts hi_r0820_sqrtCerts) := by
  refine twoPointValid_envelopePhi ?_ hi_r0820_hp hi_r0820_hs
  rw [abs_le]; unfold evalQVal hi_r0820_rAnc; dsimp only; constructor <;> norm_num

def hi_r0800_rAnc : QVal := ⟨4, 5⟩
def hi_r0800_polyCerts : List PolySOSCertKron := [YuQ9.Ell.InteriorAnchorsHighData_hi_r0800_p0.hi_r0800_p0, YuQ9.Ell.InteriorAnchorsHighData_hi_r0800_p1.hi_r0800_p1]
def hi_r0800_sqrtCerts : List SqrtSOSCertKron := []
theorem hi_r0800_hp : ∀ c ∈ hi_r0800_polyCerts,
    checkPolySOSCertKron c = true ∧ (c.rNum : ℝ) / (c.rDen : ℝ) = evalQVal hi_r0800_rAnc := by
  intro c hc; simp only [hi_r0800_polyCerts, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact ⟨YuQ9.Ell.InteriorAnchorsHighData_hi_r0800_p0.hi_r0800_p0_ok, by unfold evalQVal hi_r0800_rAnc; rfl⟩
  · exact ⟨YuQ9.Ell.InteriorAnchorsHighData_hi_r0800_p1.hi_r0800_p1_ok, by unfold evalQVal hi_r0800_rAnc; rfl⟩
theorem hi_r0800_hs : ∀ c ∈ hi_r0800_sqrtCerts,
    checkSqrtSOSCertKron c = true ∧ (c.rNum : ℝ) / (c.rDen : ℝ) = evalQVal hi_r0800_rAnc := by
  intro c hc; cases hc
theorem hi_r0800_twoPointValid :
    TwoPointValid (evalQVal hi_r0800_rAnc) (envelopePhi hi_r0800_polyCerts hi_r0800_sqrtCerts) := by
  refine twoPointValid_envelopePhi ?_ hi_r0800_hp hi_r0800_hs
  rw [abs_le]; unfold evalQVal hi_r0800_rAnc; dsimp only; constructor <;> norm_num

def hi_r0797_rAnc : QVal := ⟨797, 1000⟩
def hi_r0797_polyCerts : List PolySOSCertKron := [YuQ9.Ell.InteriorAnchorsHighData_hi_r0797_p0.hi_r0797_p0, YuQ9.Ell.InteriorAnchorsHighData_hi_r0797_p1.hi_r0797_p1]
def hi_r0797_sqrtCerts : List SqrtSOSCertKron := []
theorem hi_r0797_hp : ∀ c ∈ hi_r0797_polyCerts,
    checkPolySOSCertKron c = true ∧ (c.rNum : ℝ) / (c.rDen : ℝ) = evalQVal hi_r0797_rAnc := by
  intro c hc; simp only [hi_r0797_polyCerts, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact ⟨YuQ9.Ell.InteriorAnchorsHighData_hi_r0797_p0.hi_r0797_p0_ok, by unfold evalQVal hi_r0797_rAnc; rfl⟩
  · exact ⟨YuQ9.Ell.InteriorAnchorsHighData_hi_r0797_p1.hi_r0797_p1_ok, by unfold evalQVal hi_r0797_rAnc; rfl⟩
theorem hi_r0797_hs : ∀ c ∈ hi_r0797_sqrtCerts,
    checkSqrtSOSCertKron c = true ∧ (c.rNum : ℝ) / (c.rDen : ℝ) = evalQVal hi_r0797_rAnc := by
  intro c hc; cases hc
theorem hi_r0797_twoPointValid :
    TwoPointValid (evalQVal hi_r0797_rAnc) (envelopePhi hi_r0797_polyCerts hi_r0797_sqrtCerts) := by
  refine twoPointValid_envelopePhi ?_ hi_r0797_hp hi_r0797_hs
  rw [abs_le]; unfold evalQVal hi_r0797_rAnc; dsimp only; constructor <;> norm_num

def hi_r0795_rAnc : QVal := ⟨159, 200⟩
def hi_r0795_polyCerts : List PolySOSCertKron := [YuQ9.Ell.InteriorAnchorsHighData_hi_r0795_p0.hi_r0795_p0, YuQ9.Ell.InteriorAnchorsHighData_hi_r0795_p1.hi_r0795_p1]
def hi_r0795_sqrtCerts : List SqrtSOSCertKron := []
theorem hi_r0795_hp : ∀ c ∈ hi_r0795_polyCerts,
    checkPolySOSCertKron c = true ∧ (c.rNum : ℝ) / (c.rDen : ℝ) = evalQVal hi_r0795_rAnc := by
  intro c hc; simp only [hi_r0795_polyCerts, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact ⟨YuQ9.Ell.InteriorAnchorsHighData_hi_r0795_p0.hi_r0795_p0_ok, by unfold evalQVal hi_r0795_rAnc; rfl⟩
  · exact ⟨YuQ9.Ell.InteriorAnchorsHighData_hi_r0795_p1.hi_r0795_p1_ok, by unfold evalQVal hi_r0795_rAnc; rfl⟩
theorem hi_r0795_hs : ∀ c ∈ hi_r0795_sqrtCerts,
    checkSqrtSOSCertKron c = true ∧ (c.rNum : ℝ) / (c.rDen : ℝ) = evalQVal hi_r0795_rAnc := by
  intro c hc; cases hc
theorem hi_r0795_twoPointValid :
    TwoPointValid (evalQVal hi_r0795_rAnc) (envelopePhi hi_r0795_polyCerts hi_r0795_sqrtCerts) := by
  refine twoPointValid_envelopePhi ?_ hi_r0795_hp hi_r0795_hs
  rw [abs_le]; unfold evalQVal hi_r0795_rAnc; dsimp only; constructor <;> norm_num

def hi_r0789_rAnc : QVal := ⟨789, 1000⟩
def hi_r0789_polyCerts : List PolySOSCertKron := [YuQ9.Ell.InteriorAnchorsHighData_hi_r0789_p0.hi_r0789_p0, YuQ9.Ell.InteriorAnchorsHighData_hi_r0789_p1.hi_r0789_p1]
def hi_r0789_sqrtCerts : List SqrtSOSCertKron := []
theorem hi_r0789_hp : ∀ c ∈ hi_r0789_polyCerts,
    checkPolySOSCertKron c = true ∧ (c.rNum : ℝ) / (c.rDen : ℝ) = evalQVal hi_r0789_rAnc := by
  intro c hc; simp only [hi_r0789_polyCerts, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact ⟨YuQ9.Ell.InteriorAnchorsHighData_hi_r0789_p0.hi_r0789_p0_ok, by unfold evalQVal hi_r0789_rAnc; rfl⟩
  · exact ⟨YuQ9.Ell.InteriorAnchorsHighData_hi_r0789_p1.hi_r0789_p1_ok, by unfold evalQVal hi_r0789_rAnc; rfl⟩
theorem hi_r0789_hs : ∀ c ∈ hi_r0789_sqrtCerts,
    checkSqrtSOSCertKron c = true ∧ (c.rNum : ℝ) / (c.rDen : ℝ) = evalQVal hi_r0789_rAnc := by
  intro c hc; cases hc
theorem hi_r0789_twoPointValid :
    TwoPointValid (evalQVal hi_r0789_rAnc) (envelopePhi hi_r0789_polyCerts hi_r0789_sqrtCerts) := by
  refine twoPointValid_envelopePhi ?_ hi_r0789_hp hi_r0789_hs
  rw [abs_le]; unfold evalQVal hi_r0789_rAnc; dsimp only; constructor <;> norm_num

def hi_r0778_rAnc : QVal := ⟨389, 500⟩
def hi_r0778_polyCerts : List PolySOSCertKron := [YuQ9.Ell.InteriorAnchorsHighData_hi_r0778_p0.hi_r0778_p0, YuQ9.Ell.InteriorAnchorsHighData_hi_r0778_p1.hi_r0778_p1]
def hi_r0778_sqrtCerts : List SqrtSOSCertKron := []
theorem hi_r0778_hp : ∀ c ∈ hi_r0778_polyCerts,
    checkPolySOSCertKron c = true ∧ (c.rNum : ℝ) / (c.rDen : ℝ) = evalQVal hi_r0778_rAnc := by
  intro c hc; simp only [hi_r0778_polyCerts, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact ⟨YuQ9.Ell.InteriorAnchorsHighData_hi_r0778_p0.hi_r0778_p0_ok, by unfold evalQVal hi_r0778_rAnc; rfl⟩
  · exact ⟨YuQ9.Ell.InteriorAnchorsHighData_hi_r0778_p1.hi_r0778_p1_ok, by unfold evalQVal hi_r0778_rAnc; rfl⟩
theorem hi_r0778_hs : ∀ c ∈ hi_r0778_sqrtCerts,
    checkSqrtSOSCertKron c = true ∧ (c.rNum : ℝ) / (c.rDen : ℝ) = evalQVal hi_r0778_rAnc := by
  intro c hc; cases hc
theorem hi_r0778_twoPointValid :
    TwoPointValid (evalQVal hi_r0778_rAnc) (envelopePhi hi_r0778_polyCerts hi_r0778_sqrtCerts) := by
  refine twoPointValid_envelopePhi ?_ hi_r0778_hp hi_r0778_hs
  rw [abs_le]; unfold evalQVal hi_r0778_rAnc; dsimp only; constructor <;> norm_num

def hi_r0767_rAnc : QVal := ⟨767, 1000⟩
def hi_r0767_polyCerts : List PolySOSCertKron := [YuQ9.Ell.InteriorAnchorsHighData_hi_r0767_p0.hi_r0767_p0, YuQ9.Ell.InteriorAnchorsHighData_hi_r0767_p1.hi_r0767_p1]
def hi_r0767_sqrtCerts : List SqrtSOSCertKron := []
theorem hi_r0767_hp : ∀ c ∈ hi_r0767_polyCerts,
    checkPolySOSCertKron c = true ∧ (c.rNum : ℝ) / (c.rDen : ℝ) = evalQVal hi_r0767_rAnc := by
  intro c hc; simp only [hi_r0767_polyCerts, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact ⟨YuQ9.Ell.InteriorAnchorsHighData_hi_r0767_p0.hi_r0767_p0_ok, by unfold evalQVal hi_r0767_rAnc; rfl⟩
  · exact ⟨YuQ9.Ell.InteriorAnchorsHighData_hi_r0767_p1.hi_r0767_p1_ok, by unfold evalQVal hi_r0767_rAnc; rfl⟩
theorem hi_r0767_hs : ∀ c ∈ hi_r0767_sqrtCerts,
    checkSqrtSOSCertKron c = true ∧ (c.rNum : ℝ) / (c.rDen : ℝ) = evalQVal hi_r0767_rAnc := by
  intro c hc; cases hc
theorem hi_r0767_twoPointValid :
    TwoPointValid (evalQVal hi_r0767_rAnc) (envelopePhi hi_r0767_polyCerts hi_r0767_sqrtCerts) := by
  refine twoPointValid_envelopePhi ?_ hi_r0767_hp hi_r0767_hs
  rw [abs_le]; unfold evalQVal hi_r0767_rAnc; dsimp only; constructor <;> norm_num

def hi_r0756_rAnc : QVal := ⟨189, 250⟩
def hi_r0756_polyCerts : List PolySOSCertKron := [YuQ9.Ell.InteriorAnchorsHighData_hi_r0756_p0.hi_r0756_p0, YuQ9.Ell.InteriorAnchorsHighData_hi_r0756_p1.hi_r0756_p1]
def hi_r0756_sqrtCerts : List SqrtSOSCertKron := []
theorem hi_r0756_hp : ∀ c ∈ hi_r0756_polyCerts,
    checkPolySOSCertKron c = true ∧ (c.rNum : ℝ) / (c.rDen : ℝ) = evalQVal hi_r0756_rAnc := by
  intro c hc; simp only [hi_r0756_polyCerts, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact ⟨YuQ9.Ell.InteriorAnchorsHighData_hi_r0756_p0.hi_r0756_p0_ok, by unfold evalQVal hi_r0756_rAnc; rfl⟩
  · exact ⟨YuQ9.Ell.InteriorAnchorsHighData_hi_r0756_p1.hi_r0756_p1_ok, by unfold evalQVal hi_r0756_rAnc; rfl⟩
theorem hi_r0756_hs : ∀ c ∈ hi_r0756_sqrtCerts,
    checkSqrtSOSCertKron c = true ∧ (c.rNum : ℝ) / (c.rDen : ℝ) = evalQVal hi_r0756_rAnc := by
  intro c hc; cases hc
theorem hi_r0756_twoPointValid :
    TwoPointValid (evalQVal hi_r0756_rAnc) (envelopePhi hi_r0756_polyCerts hi_r0756_sqrtCerts) := by
  refine twoPointValid_envelopePhi ?_ hi_r0756_hp hi_r0756_hs
  rw [abs_le]; unfold evalQVal hi_r0756_rAnc; dsimp only; constructor <;> norm_num

def hi_r0746_rAnc : QVal := ⟨373, 500⟩
def hi_r0746_polyCerts : List PolySOSCertKron := [YuQ9.Ell.InteriorAnchorsHighData_hi_r0746_p0.hi_r0746_p0, YuQ9.Ell.InteriorAnchorsHighData_hi_r0746_p1.hi_r0746_p1]
def hi_r0746_sqrtCerts : List SqrtSOSCertKron := []
theorem hi_r0746_hp : ∀ c ∈ hi_r0746_polyCerts,
    checkPolySOSCertKron c = true ∧ (c.rNum : ℝ) / (c.rDen : ℝ) = evalQVal hi_r0746_rAnc := by
  intro c hc; simp only [hi_r0746_polyCerts, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact ⟨YuQ9.Ell.InteriorAnchorsHighData_hi_r0746_p0.hi_r0746_p0_ok, by unfold evalQVal hi_r0746_rAnc; rfl⟩
  · exact ⟨YuQ9.Ell.InteriorAnchorsHighData_hi_r0746_p1.hi_r0746_p1_ok, by unfold evalQVal hi_r0746_rAnc; rfl⟩
theorem hi_r0746_hs : ∀ c ∈ hi_r0746_sqrtCerts,
    checkSqrtSOSCertKron c = true ∧ (c.rNum : ℝ) / (c.rDen : ℝ) = evalQVal hi_r0746_rAnc := by
  intro c hc; cases hc
theorem hi_r0746_twoPointValid :
    TwoPointValid (evalQVal hi_r0746_rAnc) (envelopePhi hi_r0746_polyCerts hi_r0746_sqrtCerts) := by
  refine twoPointValid_envelopePhi ?_ hi_r0746_hp hi_r0746_hs
  rw [abs_le]; unfold evalQVal hi_r0746_rAnc; dsimp only; constructor <;> norm_num

def hi_r0735_rAnc : QVal := ⟨147, 200⟩
def hi_r0735_polyCerts : List PolySOSCertKron := [YuQ9.Ell.InteriorAnchorsHighData_hi_r0735_p0.hi_r0735_p0, YuQ9.Ell.InteriorAnchorsHighData_hi_r0735_p1.hi_r0735_p1]
def hi_r0735_sqrtCerts : List SqrtSOSCertKron := []
theorem hi_r0735_hp : ∀ c ∈ hi_r0735_polyCerts,
    checkPolySOSCertKron c = true ∧ (c.rNum : ℝ) / (c.rDen : ℝ) = evalQVal hi_r0735_rAnc := by
  intro c hc; simp only [hi_r0735_polyCerts, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact ⟨YuQ9.Ell.InteriorAnchorsHighData_hi_r0735_p0.hi_r0735_p0_ok, by unfold evalQVal hi_r0735_rAnc; rfl⟩
  · exact ⟨YuQ9.Ell.InteriorAnchorsHighData_hi_r0735_p1.hi_r0735_p1_ok, by unfold evalQVal hi_r0735_rAnc; rfl⟩
theorem hi_r0735_hs : ∀ c ∈ hi_r0735_sqrtCerts,
    checkSqrtSOSCertKron c = true ∧ (c.rNum : ℝ) / (c.rDen : ℝ) = evalQVal hi_r0735_rAnc := by
  intro c hc; cases hc
theorem hi_r0735_twoPointValid :
    TwoPointValid (evalQVal hi_r0735_rAnc) (envelopePhi hi_r0735_polyCerts hi_r0735_sqrtCerts) := by
  refine twoPointValid_envelopePhi ?_ hi_r0735_hp hi_r0735_hs
  rw [abs_le]; unfold evalQVal hi_r0735_rAnc; dsimp only; constructor <;> norm_num

def hi_r0725_rAnc : QVal := ⟨29, 40⟩
def hi_r0725_polyCerts : List PolySOSCertKron := [YuQ9.Ell.InteriorAnchorsHighData_hi_r0725_p0.hi_r0725_p0, YuQ9.Ell.InteriorAnchorsHighData_hi_r0725_p1.hi_r0725_p1]
def hi_r0725_sqrtCerts : List SqrtSOSCertKron := []
theorem hi_r0725_hp : ∀ c ∈ hi_r0725_polyCerts,
    checkPolySOSCertKron c = true ∧ (c.rNum : ℝ) / (c.rDen : ℝ) = evalQVal hi_r0725_rAnc := by
  intro c hc; simp only [hi_r0725_polyCerts, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact ⟨YuQ9.Ell.InteriorAnchorsHighData_hi_r0725_p0.hi_r0725_p0_ok, by unfold evalQVal hi_r0725_rAnc; rfl⟩
  · exact ⟨YuQ9.Ell.InteriorAnchorsHighData_hi_r0725_p1.hi_r0725_p1_ok, by unfold evalQVal hi_r0725_rAnc; rfl⟩
theorem hi_r0725_hs : ∀ c ∈ hi_r0725_sqrtCerts,
    checkSqrtSOSCertKron c = true ∧ (c.rNum : ℝ) / (c.rDen : ℝ) = evalQVal hi_r0725_rAnc := by
  intro c hc; cases hc
theorem hi_r0725_twoPointValid :
    TwoPointValid (evalQVal hi_r0725_rAnc) (envelopePhi hi_r0725_polyCerts hi_r0725_sqrtCerts) := by
  refine twoPointValid_envelopePhi ?_ hi_r0725_hp hi_r0725_hs
  rw [abs_le]; unfold evalQVal hi_r0725_rAnc; dsimp only; constructor <;> norm_num

end YuQ9.Ell.InteriorAnchorsHigh
