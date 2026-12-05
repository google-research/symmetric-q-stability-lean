/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/
import YuQ9.Exterior.Claim5a
import YuQ9.Cert.FourierSound
import YuQ9.Exterior.HighRhoFourierExcl.E00
import YuQ9.Exterior.HighRhoFourierExcl.E01
import YuQ9.Exterior.HighRhoFourierExcl.E02
import YuQ9.Exterior.HighRhoFourierExcl.E03
import YuQ9.Exterior.HighRhoFourierExcl.E04
import YuQ9.Exterior.HighRhoFourierExcl.E05
import YuQ9.Exterior.HighRhoFourierExcl.E06
import YuQ9.Exterior.HighRhoFourierExcl.E07
import YuQ9.Exterior.HighRhoFourierExcl.E08
import YuQ9.Exterior.HighRhoFourierExcl.E09
import YuQ9.Exterior.HighRhoFourierExcl.E10
import YuQ9.Exterior.HighRhoFourierExcl.E11
import YuQ9.Exterior.HighRhoFourierExcl.E12
import YuQ9.Exterior.HighRhoFourierExcl.E13

/-!
# `YuQ9.Exterior.HighRhoFourierExcl`: Unconditional Proof of `HighRhoFourierExclHyp` (`14/14` boxes)

Discharges EVERY SINGLE entry of `YuQ9.Exterior.Claim5aData.highRhoFourierExcls` (`14` unique
`fourier_w1d` excluded `(B, V)` boxes = `36` cover leaves of `exterior_high_rho_cover.json`)
via pure `decide +kernel` shards `E00..E13` and `YuQ9.Cert.FourierSound.checkFourierExcl_sound_section`.
-/

set_option autoImplicit false

namespace YuQ9.Exterior

open YuQ9.Cert.LeafPolyBridge
open YuQ9.Cert.FourierEval
open YuQ9.Cert.FourierSound

private lemma excl_of_cert (e : FourierExclEntry) (cert : FourierExclCert)
    (hbLo : e.bLo = cert.bLo) (hbHi : e.bHi = cert.bHi)
    (hvLo : e.vLo = cert.vLo) (hvHi : e.vHi = cert.vHi)
    (hchk : checkFourierExcl cert = true) :
    FourierExclValid e := by
  intro ι _ _ S hBlo hBhi hVlo hVhi
  rw [hbLo] at hBlo; rw [hbHi] at hBhi; rw [hvLo] at hVlo; rw [hvHi] at hVhi
  exact checkFourierExcl_sound_section S hBlo hBhi hVlo hVhi hchk

/-- **Unconditional `HighRhoFourierExclHyp` (`14/14` boxes, `36` leaves of `exterior_high_rho_cover.json`).** -/
theorem highRhoFourierExclHyp_uncond : HighRhoFourierExclHyp := by
  intro e he
  simp only [Claim5aData.highRhoFourierExcls, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact excl_of_cert _ HighRhoFourierExcl.E00.cert rfl rfl rfl rfl HighRhoFourierExcl.E00.cert_ok
  · exact excl_of_cert _ HighRhoFourierExcl.E01.cert rfl rfl rfl rfl HighRhoFourierExcl.E01.cert_ok
  · exact excl_of_cert _ HighRhoFourierExcl.E02.cert rfl rfl rfl rfl HighRhoFourierExcl.E02.cert_ok
  · exact excl_of_cert _ HighRhoFourierExcl.E03.cert rfl rfl rfl rfl HighRhoFourierExcl.E03.cert_ok
  · exact excl_of_cert _ HighRhoFourierExcl.E04.cert rfl rfl rfl rfl HighRhoFourierExcl.E04.cert_ok
  · exact excl_of_cert _ HighRhoFourierExcl.E05.cert rfl rfl rfl rfl HighRhoFourierExcl.E05.cert_ok
  · exact excl_of_cert _ HighRhoFourierExcl.E06.cert rfl rfl rfl rfl HighRhoFourierExcl.E06.cert_ok
  · exact excl_of_cert _ HighRhoFourierExcl.E07.cert rfl rfl rfl rfl HighRhoFourierExcl.E07.cert_ok
  · exact excl_of_cert _ HighRhoFourierExcl.E08.cert rfl rfl rfl rfl HighRhoFourierExcl.E08.cert_ok
  · exact excl_of_cert _ HighRhoFourierExcl.E09.cert rfl rfl rfl rfl HighRhoFourierExcl.E09.cert_ok
  · exact excl_of_cert _ HighRhoFourierExcl.E10.cert rfl rfl rfl rfl HighRhoFourierExcl.E10.cert_ok
  · exact excl_of_cert _ HighRhoFourierExcl.E11.cert rfl rfl rfl rfl HighRhoFourierExcl.E11.cert_ok
  · exact excl_of_cert _ HighRhoFourierExcl.E12.cert rfl rfl rfl rfl HighRhoFourierExcl.E12.cert_ok
  · exact excl_of_cert _ HighRhoFourierExcl.E13.cert rfl rfl rfl rfl HighRhoFourierExcl.E13.cert_ok

end YuQ9.Exterior
