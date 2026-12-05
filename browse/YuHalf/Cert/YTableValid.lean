/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/
import YuHalf.Cert.Data.YTabValid0
import YuHalf.Cert.Data.YTabValid1
import YuHalf.Cert.Data.YTabValid2
import YuHalf.Cert.Data.YTabValid3
import YuHalf.Cert.Data.YTabValid4
import YuHalf.Cert.Data.YTabValid5

namespace YuHalf.Cert.YTable

theorem lookupTier0_valid (idx : Nat) : YCellValid (lookupTier0 idx) := by
  unfold lookupTier0 yt0_0_1025
  cases Nat.blt idx 512 with | false => exact yt0_512_1025_valid idx | true => exact yt0_0_512_valid idx

theorem lookupTier1_valid (idx : Nat) : YCellValid (lookupTier1 idx) := by
  unfold lookupTier1 yt1_0_1024
  cases Nat.blt idx 512 with | false => exact yt1_512_1024_valid idx | true => exact yt1_0_512_valid idx

theorem lookupTier2_valid (idx : Nat) : YCellValid (lookupTier2 idx) := by
  unfold lookupTier2 yt2_0_696
  cases Nat.blt idx 348 with | false => exact yt2_348_696_valid idx | true => exact yt2_0_348_valid idx

private theorem bsel_valid (b : Bool) {x y : YCell}
    (hx : YCellValid x) (hy : YCellValid y) : YCellValid (bsel b x y) := by
  cases b with | false => exact hy | true => exact hx

private theorem of_eq_valid {a b : YCell} (h : a = b) (hb : YCellValid b) : YCellValid a :=
  h ▸ hb

private theorem lookupYCell_def (p : B) :
    lookupYCell p =
      (let off96 := Nat.sub p.M B.cO
       bsel (B.lt p c9_256)
         (lookupTier0 (B.natMin 1024 (Nat.sub (Nat.shiftRight off96 81) 127)))
         (bsel (B.lt p c41_256)
           (lookupTier1 (B.natMin 1023 (Nat.sub (Nat.shiftRight off96 83) 288)))
           (lookupTier2 (B.natMin 695 (Nat.sub (Nat.shiftRight off96 85) 328))))) := rfl

theorem lookupYCell_valid (p : B) : YCellValid (lookupYCell p) :=
  of_eq_valid (lookupYCell_def p)
    (bsel_valid (B.lt p c9_256)
      (lookupTier0_valid _)
      (bsel_valid (B.lt p c41_256) (lookupTier1_valid _) (lookupTier2_valid _)))

end YuHalf.Cert.YTable
