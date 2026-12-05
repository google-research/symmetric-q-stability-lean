/-
Copyright 2026 Google LLC
SPDX-License-Identifier: Apache-2.0
-/
-- Trust-gate driver for the middle interior slab 16 (YuQ9.Interior.slab16_strict_uncond).
-- Run: BUILD/run_gate.sh --component slab16 (feeds this file to `lean --stdin`, module=_stdin).
-- Archived run: final/receipts/gate_D_s16.log.
import YuQ9.Interior.Slab16SmoothBridge
import YuQ9.Interior.Slab16Bridge
import YuQ9.Interior.Slab16Uncond
import YuQ9.Gate

#check @YuQ9.Interior.slab16_strict_uncond
#yuq9_gate_check [YuQ9.Interior.slab16_strict_uncond]
#yuq9_gate_modules YuQ9 YuHalf QStab
#yuq9_gate_crosscheck [YuQ9.Interior.slab16_strict_uncond]
#print axioms YuQ9.Interior.slab16_strict_uncond
