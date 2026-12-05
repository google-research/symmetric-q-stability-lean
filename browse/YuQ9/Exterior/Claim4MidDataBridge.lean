/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/
import YuQ9.Exterior.Claim4MidData
import YuQ9.Exterior.MidPoly3D

/-!
# `YuQ9.Exterior.Claim4MidDataBridge`: Pure-`Init` `decide +kernel` Bridge Check for All 16 Mid Shards

Verifies `checkShardAgainstPoly3D` on all `193` certified leaves (`579` states) against the
already-compiled `YuQ9.Exterior.MidPoly3D.S00..S15.entries` without touching `Poly3DCert`.
ZERO Mathlib imports, ZERO `native_decide`, ZERO `sorry`.
-/

set_option autoImplicit false

namespace YuQ9.Exterior.Claim4MidDataBridge

open YuQ9.Cert.LeafPolyBridge
open YuQ9.Exterior.Claim4MidData

set_option maxHeartbeats 1000000 in
theorem bridge_S00_ok :
    checkShardAgainstPoly3D midFourierCuts false false shard_S00 MidPoly3D.S00.entries = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
theorem bridge_S01_ok :
    checkShardAgainstPoly3D midFourierCuts false false shard_S01 MidPoly3D.S01.entries = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
theorem bridge_S02_ok :
    checkShardAgainstPoly3D midFourierCuts false false shard_S02 MidPoly3D.S02.entries = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
theorem bridge_S03_ok :
    checkShardAgainstPoly3D midFourierCuts false false shard_S03 MidPoly3D.S03.entries = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
theorem bridge_S04_ok :
    checkShardAgainstPoly3D midFourierCuts false false shard_S04 MidPoly3D.S04.entries = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
theorem bridge_S05_ok :
    checkShardAgainstPoly3D midFourierCuts false false shard_S05 MidPoly3D.S05.entries = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
theorem bridge_S06_ok :
    checkShardAgainstPoly3D midFourierCuts false false shard_S06 MidPoly3D.S06.entries = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
theorem bridge_S07_ok :
    checkShardAgainstPoly3D midFourierCuts false false shard_S07 MidPoly3D.S07.entries = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
theorem bridge_S08_ok :
    checkShardAgainstPoly3D midFourierCuts false false shard_S08 MidPoly3D.S08.entries = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
theorem bridge_S09_ok :
    checkShardAgainstPoly3D midFourierCuts false false shard_S09 MidPoly3D.S09.entries = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
theorem bridge_S10_ok :
    checkShardAgainstPoly3D midFourierCuts false false shard_S10 MidPoly3D.S10.entries = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
theorem bridge_S11_ok :
    checkShardAgainstPoly3D midFourierCuts false false shard_S11 MidPoly3D.S11.entries = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
theorem bridge_S12_ok :
    checkShardAgainstPoly3D midFourierCuts false false shard_S12 MidPoly3D.S12.entries = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
theorem bridge_S13_ok :
    checkShardAgainstPoly3D midFourierCuts false false shard_S13 MidPoly3D.S13.entries = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
theorem bridge_S14_ok :
    checkShardAgainstPoly3D midFourierCuts false false shard_S14 MidPoly3D.S14.entries = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
theorem bridge_S15_ok :
    checkShardAgainstPoly3D midFourierCuts false false shard_S15 MidPoly3D.S15.entries = true := by
  decide +kernel

end YuQ9.Exterior.Claim4MidDataBridge
