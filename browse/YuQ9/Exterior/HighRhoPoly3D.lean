/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/
import YuQ9.Exterior.HighRhoPoly3D.S00
import YuQ9.Exterior.HighRhoPoly3D.S01
import YuQ9.Exterior.HighRhoPoly3D.S02
import YuQ9.Exterior.HighRhoPoly3D.S03
import YuQ9.Exterior.HighRhoPoly3D.S04
import YuQ9.Exterior.HighRhoPoly3D.S05
import YuQ9.Exterior.HighRhoPoly3D.S06
import YuQ9.Exterior.HighRhoPoly3D.S07
import YuQ9.Exterior.HighRhoPoly3D.S08
import YuQ9.Exterior.HighRhoPoly3D.S09
import YuQ9.Exterior.HighRhoPoly3D.S10
import YuQ9.Exterior.HighRhoPoly3D.S11
import YuQ9.Exterior.HighRhoPoly3D.S12
import YuQ9.Exterior.HighRhoPoly3D.S13
import YuQ9.Exterior.HighRhoPoly3D.S14
import YuQ9.Exterior.HighRhoPoly3D.S15
import YuQ9.Exterior.HighRhoPoly3D.S16
import YuQ9.Exterior.HighRhoPoly3D.S17
import YuQ9.Exterior.HighRhoPoly3D.S18
import YuQ9.Exterior.HighRhoPoly3D.S19
import YuQ9.Exterior.HighRhoPoly3D.S20
import YuQ9.Exterior.HighRhoPoly3D.S21
import YuQ9.Exterior.HighRhoPoly3D.S22
import YuQ9.Exterior.HighRhoPoly3D.S23
import YuQ9.Exterior.HighRhoPoly3D.S24
import YuQ9.Exterior.HighRhoPoly3D.S25
import YuQ9.Exterior.HighRhoPoly3D.S26
import YuQ9.Exterior.HighRhoPoly3D.S27
import YuQ9.Exterior.HighRhoPoly3D.S28
import YuQ9.Exterior.HighRhoPoly3D.S29
import YuQ9.Exterior.HighRhoPoly3D.S30
import YuQ9.Exterior.HighRhoPoly3D.S31
import YuQ9.Exterior.HighRhoPoly3D.S32
import YuQ9.Exterior.HighRhoPoly3D.S33
import YuQ9.Exterior.HighRhoPoly3D.S34
import YuQ9.Exterior.HighRhoPoly3D.S35
import YuQ9.Exterior.HighRhoPoly3D.S36
import YuQ9.Exterior.HighRhoPoly3D.S37
import YuQ9.Exterior.HighRhoPoly3D.S38
import YuQ9.Exterior.HighRhoPoly3D.S39
import YuQ9.Exterior.HighRhoPoly3D.S40
import YuQ9.Exterior.HighRhoPoly3D.S41
import YuQ9.Exterior.HighRhoPoly3D.S42
import YuQ9.Exterior.HighRhoPoly3D.S43
import YuQ9.Exterior.HighRhoPoly3D.S44
import YuQ9.Exterior.HighRhoPoly3D.S45
import YuQ9.Exterior.HighRhoPoly3D.S46
import YuQ9.Exterior.HighRhoPoly3D.S47
import YuQ9.Exterior.HighRhoPoly3D.S48
import YuQ9.Exterior.HighRhoPoly3D.S49
import YuQ9.Exterior.HighRhoPoly3D.S50
import YuQ9.Exterior.HighRhoPoly3D.S51
import YuQ9.Exterior.HighRhoPoly3D.S52
import YuQ9.Exterior.HighRhoPoly3D.S53
import YuQ9.Exterior.HighRhoPoly3D.S54
import YuQ9.Exterior.HighRhoPoly3D.S55
import YuQ9.Exterior.HighRhoPoly3D.S56
import YuQ9.Exterior.HighRhoPoly3D.S57
import YuQ9.Exterior.HighRhoPoly3D.S58
import YuQ9.Exterior.HighRhoPoly3D.S59
import YuQ9.Exterior.HighRhoPoly3D.S60
import YuQ9.Exterior.HighRhoPoly3D.S61
import YuQ9.Exterior.HighRhoPoly3D.S62
import YuQ9.Exterior.HighRhoPoly3D.S63

/-!
# `YuQ9.Exterior.HighRhoPoly3D`: Aggregated Pure-`Init` 3D Positivity Certificates

Combines all `64` shards (`1451` certified leaves, `4353` states)
exported from `exterior_high_rho_cover.json` via `decide +kernel` (`[propext]` only, ZERO Mathlib imports).
-/

namespace YuQ9.Exterior.HighRhoPoly3D

open YuQ9.Cert.Poly3D

private theorem len_flatten_cons {α : Type} {x : List α} {xs : List (List α)} {m n : Nat}
    (hx : x.length = m) (hxs : xs.flatten.length = n) :
    (x :: xs).flatten.length = m + n := by
  simp only [List.flatten_cons, List.length_append, hx, hxs]

private theorem all_flatten_cons {α : Type} {f : α → Bool} {x : List α} {xs : List (List α)}
    (hx : x.all f = true) (hxs : xs.flatten.all f = true) :
    (x :: xs).flatten.all f = true := by
  simp only [List.flatten_cons, List.all_append, hx, hxs, Bool.and_true]

def allEntries : List (Nat × Int × Poly3DSpec × Poly3DCert) :=
  List.flatten [
    S00.entries,
    S01.entries,
    S02.entries,
    S03.entries,
    S04.entries,
    S05.entries,
    S06.entries,
    S07.entries,
    S08.entries,
    S09.entries,
    S10.entries,
    S11.entries,
    S12.entries,
    S13.entries,
    S14.entries,
    S15.entries,
    S16.entries,
    S17.entries,
    S18.entries,
    S19.entries,
    S20.entries,
    S21.entries,
    S22.entries,
    S23.entries,
    S24.entries,
    S25.entries,
    S26.entries,
    S27.entries,
    S28.entries,
    S29.entries,
    S30.entries,
    S31.entries,
    S32.entries,
    S33.entries,
    S34.entries,
    S35.entries,
    S36.entries,
    S37.entries,
    S38.entries,
    S39.entries,
    S40.entries,
    S41.entries,
    S42.entries,
    S43.entries,
    S44.entries,
    S45.entries,
    S46.entries,
    S47.entries,
    S48.entries,
    S49.entries,
    S50.entries,
    S51.entries,
    S52.entries,
    S53.entries,
    S54.entries,
    S55.entries,
    S56.entries,
    S57.entries,
    S58.entries,
    S59.entries,
    S60.entries,
    S61.entries,
    S62.entries,
    S63.entries
  ]

theorem allEntries_length : allEntries.length = 4353 := by
  unfold allEntries
  exact len_flatten_cons S00.entries_length (len_flatten_cons S01.entries_length (len_flatten_cons S02.entries_length (len_flatten_cons S03.entries_length (len_flatten_cons S04.entries_length (len_flatten_cons S05.entries_length (len_flatten_cons S06.entries_length (len_flatten_cons S07.entries_length (len_flatten_cons S08.entries_length (len_flatten_cons S09.entries_length (len_flatten_cons S10.entries_length (len_flatten_cons S11.entries_length (len_flatten_cons S12.entries_length (len_flatten_cons S13.entries_length (len_flatten_cons S14.entries_length (len_flatten_cons S15.entries_length (len_flatten_cons S16.entries_length (len_flatten_cons S17.entries_length (len_flatten_cons S18.entries_length (len_flatten_cons S19.entries_length (len_flatten_cons S20.entries_length (len_flatten_cons S21.entries_length (len_flatten_cons S22.entries_length (len_flatten_cons S23.entries_length (len_flatten_cons S24.entries_length (len_flatten_cons S25.entries_length (len_flatten_cons S26.entries_length (len_flatten_cons S27.entries_length (len_flatten_cons S28.entries_length (len_flatten_cons S29.entries_length (len_flatten_cons S30.entries_length (len_flatten_cons S31.entries_length (len_flatten_cons S32.entries_length (len_flatten_cons S33.entries_length (len_flatten_cons S34.entries_length (len_flatten_cons S35.entries_length (len_flatten_cons S36.entries_length (len_flatten_cons S37.entries_length (len_flatten_cons S38.entries_length (len_flatten_cons S39.entries_length (len_flatten_cons S40.entries_length (len_flatten_cons S41.entries_length (len_flatten_cons S42.entries_length (len_flatten_cons S43.entries_length (len_flatten_cons S44.entries_length (len_flatten_cons S45.entries_length (len_flatten_cons S46.entries_length (len_flatten_cons S47.entries_length (len_flatten_cons S48.entries_length (len_flatten_cons S49.entries_length (len_flatten_cons S50.entries_length (len_flatten_cons S51.entries_length (len_flatten_cons S52.entries_length (len_flatten_cons S53.entries_length (len_flatten_cons S54.entries_length (len_flatten_cons S55.entries_length (len_flatten_cons S56.entries_length (len_flatten_cons S57.entries_length (len_flatten_cons S58.entries_length (len_flatten_cons S59.entries_length (len_flatten_cons S60.entries_length (len_flatten_cons S61.entries_length (len_flatten_cons S62.entries_length (len_flatten_cons S63.entries_length (rfl))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem allEntries_ok : allEntries.all (fun e => checkPoly3D e.2.2.1 e.2.2.2) = true := by
  unfold allEntries
  exact all_flatten_cons S00.entries_ok (all_flatten_cons S01.entries_ok (all_flatten_cons S02.entries_ok (all_flatten_cons S03.entries_ok (all_flatten_cons S04.entries_ok (all_flatten_cons S05.entries_ok (all_flatten_cons S06.entries_ok (all_flatten_cons S07.entries_ok (all_flatten_cons S08.entries_ok (all_flatten_cons S09.entries_ok (all_flatten_cons S10.entries_ok (all_flatten_cons S11.entries_ok (all_flatten_cons S12.entries_ok (all_flatten_cons S13.entries_ok (all_flatten_cons S14.entries_ok (all_flatten_cons S15.entries_ok (all_flatten_cons S16.entries_ok (all_flatten_cons S17.entries_ok (all_flatten_cons S18.entries_ok (all_flatten_cons S19.entries_ok (all_flatten_cons S20.entries_ok (all_flatten_cons S21.entries_ok (all_flatten_cons S22.entries_ok (all_flatten_cons S23.entries_ok (all_flatten_cons S24.entries_ok (all_flatten_cons S25.entries_ok (all_flatten_cons S26.entries_ok (all_flatten_cons S27.entries_ok (all_flatten_cons S28.entries_ok (all_flatten_cons S29.entries_ok (all_flatten_cons S30.entries_ok (all_flatten_cons S31.entries_ok (all_flatten_cons S32.entries_ok (all_flatten_cons S33.entries_ok (all_flatten_cons S34.entries_ok (all_flatten_cons S35.entries_ok (all_flatten_cons S36.entries_ok (all_flatten_cons S37.entries_ok (all_flatten_cons S38.entries_ok (all_flatten_cons S39.entries_ok (all_flatten_cons S40.entries_ok (all_flatten_cons S41.entries_ok (all_flatten_cons S42.entries_ok (all_flatten_cons S43.entries_ok (all_flatten_cons S44.entries_ok (all_flatten_cons S45.entries_ok (all_flatten_cons S46.entries_ok (all_flatten_cons S47.entries_ok (all_flatten_cons S48.entries_ok (all_flatten_cons S49.entries_ok (all_flatten_cons S50.entries_ok (all_flatten_cons S51.entries_ok (all_flatten_cons S52.entries_ok (all_flatten_cons S53.entries_ok (all_flatten_cons S54.entries_ok (all_flatten_cons S55.entries_ok (all_flatten_cons S56.entries_ok (all_flatten_cons S57.entries_ok (all_flatten_cons S58.entries_ok (all_flatten_cons S59.entries_ok (all_flatten_cons S60.entries_ok (all_flatten_cons S61.entries_ok (all_flatten_cons S62.entries_ok (all_flatten_cons S63.entries_ok (rfl))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

end YuQ9.Exterior.HighRhoPoly3D
