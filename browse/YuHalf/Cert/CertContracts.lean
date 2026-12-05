/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/
import YuHalf.Cert.Check2Eval
import YuHalf.Cert.Check4Eval
import YuHalf.Cert.Check2All
import YuHalf.Cert.Check4All

/-!
# `YuHalf.Cert.CertContracts`: Certificate Shard Contracts (`Check 2` & `Check 4`)

Aggregates the kernel-verified 19-band certificates `YuHalf.Cert.Check2All` (`423,275` leaves across
`299` shards) and `YuHalf.Cert.Check4All` (`122,306` leaves across `153` shards) for consumption by
`YuHalf/Check2/Theorem51.lean` and `YuHalf/Duality/Check4.lean`.
-/

namespace YuHalf.Cert

open YuHalf.Cert.KernelEval
open YuHalf.Cert.Check2Eval
open YuHalf.Cert.Check4Eval

theorem all_check2_bands (i : Fin 19) :
    C2BandHolds (allBands.get (i.cast rfl)) :=
  check2_band_idx i

theorem all_check4_bands (i : Fin 19) :
    C4BandHolds (allBands.get (i.cast rfl)) :=
  check4_band_idx i

end YuHalf.Cert
