/-
Copyright 2026 Google LLC
SPDX-License-Identifier: Apache-2.0
-/
-- Trust-gate driver for the middle interior slab 17 (YuQ9.Interior.slab17_strict_uncond).
-- Run: BUILD/run_gate.sh --component slab17 (feeds this file to `lean --stdin`, module=_stdin).
-- Archived run: final/receipts/gate_DB_s13_17.log.
import YuQ9.Interior.Slab17SmoothBridge
import YuQ9.Interior.Slab17Bridge
import YuQ9.Interior.Slab17Uncond
import YuQ9.Gate

#check @YuQ9.Interior.slab17_strict_uncond
#yuq9_gate_check [YuQ9.Interior.slab17_strict_uncond]
#yuq9_gate_modules YuQ9 YuHalf QStab
#yuq9_gate_crosscheck [YuQ9.Interior.slab17_strict_uncond]
#print axioms YuQ9.Interior.slab17_strict_uncond
