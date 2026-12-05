/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/
-- Trust-gate driver for the middle interior slab 29 (YuQ9.Interior.slab29_strict_uncond).
-- Run: BUILD/run_gate.sh --component slab29 (feeds this file to `lean --stdin`, module=_stdin).
-- Archived run: final/receipts/gate_D2A_s25_31.log.
import YuQ9.Interior.Slab29SmoothBridge
import YuQ9.Interior.Slab29Bridge
import YuQ9.Interior.Slab29Uncond
import YuQ9.Gate

#check @YuQ9.Interior.slab29_strict_uncond
#yuq9_gate_check [YuQ9.Interior.slab29_strict_uncond]
#yuq9_gate_modules YuQ9 YuHalf QStab
#yuq9_gate_crosscheck [YuQ9.Interior.slab29_strict_uncond]
#print axioms YuQ9.Interior.slab29_strict_uncond
