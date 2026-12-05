/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/
import YuHalf.Cert.Check4Eval
import YuHalf.Cert.Data.C4_B0a
import YuHalf.Cert.Data.C4_B0b
import YuHalf.Cert.Data.C4_B0c
import YuHalf.Cert.Data.C4_B0d
import YuHalf.Cert.Data.C4_B1a
import YuHalf.Cert.Data.C4_B1b
import YuHalf.Cert.Data.C4_B2a
import YuHalf.Cert.Data.C4_B2b
import YuHalf.Cert.Data.C4_B3
import YuHalf.Cert.Data.C4_B4
import YuHalf.Cert.Data.C4_B5
import YuHalf.Cert.Data.C4_B6
import YuHalf.Cert.Data.C4_B7
import YuHalf.Cert.Data.C4_B8
import YuHalf.Cert.Data.C4_B9
import YuHalf.Cert.Data.C4_B10
import YuHalf.Cert.Data.C4_B11
import YuHalf.Cert.Data.C4_B12
import YuHalf.Cert.Data.C4_B13

namespace YuHalf.Cert

open YuHalf.Cert.KernelEval
open YuHalf.Cert.Check4Eval

def allC4Bands : List BandSpec := [Data.bandC4_B0a, Data.bandC4_B0b, Data.bandC4_B0c, Data.bandC4_B0d, Data.bandC4_B1a, Data.bandC4_B1b, Data.bandC4_B2a, Data.bandC4_B2b, Data.bandC4_B3, Data.bandC4_B4, Data.bandC4_B5, Data.bandC4_B6, Data.bandC4_B7, Data.bandC4_B8, Data.bandC4_B9, Data.bandC4_B10, Data.bandC4_B11, Data.bandC4_B12, Data.bandC4_B13]

theorem allC4Bands_eq : allC4Bands = allBands := rfl

theorem check4_band_idx (i : Fin 19) :
    C4BandHolds (allBands.get (i.cast rfl)) := by
  rcases i with ⟨i, hi⟩
  match i with
  | 0 => exact Data.checkC4_B0a_holds
  | 1 => exact Data.checkC4_B0b_holds
  | 2 => exact Data.checkC4_B0c_holds
  | 3 => exact Data.checkC4_B0d_holds
  | 4 => exact Data.checkC4_B1a_holds
  | 5 => exact Data.checkC4_B1b_holds
  | 6 => exact Data.checkC4_B2a_holds
  | 7 => exact Data.checkC4_B2b_holds
  | 8 => exact Data.checkC4_B3_holds
  | 9 => exact Data.checkC4_B4_holds
  | 10 => exact Data.checkC4_B5_holds
  | 11 => exact Data.checkC4_B6_holds
  | 12 => exact Data.checkC4_B7_holds
  | 13 => exact Data.checkC4_B8_holds
  | 14 => exact Data.checkC4_B9_holds
  | 15 => exact Data.checkC4_B10_holds
  | 16 => exact Data.checkC4_B11_holds
  | 17 => exact Data.checkC4_B12_holds
  | 18 => exact Data.checkC4_B13_holds
  | n + 19 => omega

end YuHalf.Cert
