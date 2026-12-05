/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/
import YuHalf.Cert.Check2Eval
import YuHalf.Cert.Data.C2_B0a
import YuHalf.Cert.Data.C2_B0b
import YuHalf.Cert.Data.C2_B0c
import YuHalf.Cert.Data.C2_B0d
import YuHalf.Cert.Data.C2_B1a
import YuHalf.Cert.Data.C2_B1b
import YuHalf.Cert.Data.C2_B2a
import YuHalf.Cert.Data.C2_B2b
import YuHalf.Cert.Data.C2_B3
import YuHalf.Cert.Data.C2_B4
import YuHalf.Cert.Data.C2_B5
import YuHalf.Cert.Data.C2_B6
import YuHalf.Cert.Data.C2_B7
import YuHalf.Cert.Data.C2_B8
import YuHalf.Cert.Data.C2_B9
import YuHalf.Cert.Data.C2_B10
import YuHalf.Cert.Data.C2_B11
import YuHalf.Cert.Data.C2_B12
import YuHalf.Cert.Data.C2_B13

namespace YuHalf.Cert

open YuHalf.Cert.KernelEval
open YuHalf.Cert.Check2Eval

def allC2Bands : List BandSpec := [Data.bandC2_B0a, Data.bandC2_B0b, Data.bandC2_B0c, Data.bandC2_B0d, Data.bandC2_B1a, Data.bandC2_B1b, Data.bandC2_B2a, Data.bandC2_B2b, Data.bandC2_B3, Data.bandC2_B4, Data.bandC2_B5, Data.bandC2_B6, Data.bandC2_B7, Data.bandC2_B8, Data.bandC2_B9, Data.bandC2_B10, Data.bandC2_B11, Data.bandC2_B12, Data.bandC2_B13]

theorem allC2Bands_eq : allC2Bands = allBands := rfl

theorem check2_band_idx (i : Fin 19) :
    C2BandHolds (allBands.get (i.cast rfl)) := by
  rcases i with ⟨i, hi⟩
  match i with
  | 0 => exact Data.checkC2_B0a_holds
  | 1 => exact Data.checkC2_B0b_holds
  | 2 => exact Data.checkC2_B0c_holds
  | 3 => exact Data.checkC2_B0d_holds
  | 4 => exact Data.checkC2_B1a_holds
  | 5 => exact Data.checkC2_B1b_holds
  | 6 => exact Data.checkC2_B2a_holds
  | 7 => exact Data.checkC2_B2b_holds
  | 8 => exact Data.checkC2_B3_holds
  | 9 => exact Data.checkC2_B4_holds
  | 10 => exact Data.checkC2_B5_holds
  | 11 => exact Data.checkC2_B6_holds
  | 12 => exact Data.checkC2_B7_holds
  | 13 => exact Data.checkC2_B8_holds
  | 14 => exact Data.checkC2_B9_holds
  | 15 => exact Data.checkC2_B10_holds
  | 16 => exact Data.checkC2_B11_holds
  | 17 => exact Data.checkC2_B12_holds
  | 18 => exact Data.checkC2_B13_holds
  | n + 19 => omega

end YuHalf.Cert
