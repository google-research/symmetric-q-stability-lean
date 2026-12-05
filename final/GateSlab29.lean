/-
Copyright 2026 Google LLC
SPDX-License-Identifier: Apache-2.0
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
