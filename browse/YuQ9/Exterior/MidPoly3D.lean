/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/
import YuQ9.Exterior.MidPoly3D.S00
import YuQ9.Exterior.MidPoly3D.S01
import YuQ9.Exterior.MidPoly3D.S02
import YuQ9.Exterior.MidPoly3D.S03
import YuQ9.Exterior.MidPoly3D.S04
import YuQ9.Exterior.MidPoly3D.S05
import YuQ9.Exterior.MidPoly3D.S06
import YuQ9.Exterior.MidPoly3D.S07
import YuQ9.Exterior.MidPoly3D.S08
import YuQ9.Exterior.MidPoly3D.S09
import YuQ9.Exterior.MidPoly3D.S10
import YuQ9.Exterior.MidPoly3D.S11
import YuQ9.Exterior.MidPoly3D.S12
import YuQ9.Exterior.MidPoly3D.S13
import YuQ9.Exterior.MidPoly3D.S14
import YuQ9.Exterior.MidPoly3D.S15

/-!
# `YuQ9.Exterior.MidPoly3D`: Aggregated Pure-`Init` 3D Positivity Certificates

Combines all `16` shards (`193` certified leaves, `579` states)
exported from `exterior_w1_mid_cover.json` via `decide +kernel` (`[propext]` only, ZERO Mathlib imports).
-/

namespace YuQ9.Exterior.MidPoly3D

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
    S15.entries
  ]

theorem allEntries_length : allEntries.length = 579 := by
  unfold allEntries
  exact len_flatten_cons S00.entries_length (len_flatten_cons S01.entries_length (len_flatten_cons S02.entries_length (len_flatten_cons S03.entries_length (len_flatten_cons S04.entries_length (len_flatten_cons S05.entries_length (len_flatten_cons S06.entries_length (len_flatten_cons S07.entries_length (len_flatten_cons S08.entries_length (len_flatten_cons S09.entries_length (len_flatten_cons S10.entries_length (len_flatten_cons S11.entries_length (len_flatten_cons S12.entries_length (len_flatten_cons S13.entries_length (len_flatten_cons S14.entries_length (len_flatten_cons S15.entries_length (rfl))))))))))))))))

theorem allEntries_ok : allEntries.all (fun e => checkPoly3D e.2.2.1 e.2.2.2) = true := by
  unfold allEntries
  exact all_flatten_cons S00.entries_ok (all_flatten_cons S01.entries_ok (all_flatten_cons S02.entries_ok (all_flatten_cons S03.entries_ok (all_flatten_cons S04.entries_ok (all_flatten_cons S05.entries_ok (all_flatten_cons S06.entries_ok (all_flatten_cons S07.entries_ok (all_flatten_cons S08.entries_ok (all_flatten_cons S09.entries_ok (all_flatten_cons S10.entries_ok (all_flatten_cons S11.entries_ok (all_flatten_cons S12.entries_ok (all_flatten_cons S13.entries_ok (all_flatten_cons S14.entries_ok (all_flatten_cons S15.entries_ok (rfl))))))))))))))))

end YuQ9.Exterior.MidPoly3D
