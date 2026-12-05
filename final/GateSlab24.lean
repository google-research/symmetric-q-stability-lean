/-
Copyright 2026 Google LLC
SPDX-License-Identifier: Apache-2.0
-/
-- Trust-gate driver for the middle interior slab 24 (YuQ9.Interior.slab24_strict_uncond).
-- Run: BUILD/run_gate.sh --component slab24 (feeds this file to `lean --stdin`, module=_stdin).
-- Archived run: final/receipts/gate_D14_s22_24.log.
import YuQ9.Interior.Slab24SmoothBridge
import YuQ9.Interior.Slab24Bridge
import YuQ9.Interior.Slab24Uncond
import YuQ9.Gate

#check @YuQ9.Interior.slab24_strict_uncond
#yuq9_gate_check [YuQ9.Interior.slab24_strict_uncond]
#yuq9_gate_modules YuQ9 YuHalf QStab
#yuq9_gate_crosscheck [YuQ9.Interior.slab24_strict_uncond]
#print axioms YuQ9.Interior.slab24_strict_uncond
