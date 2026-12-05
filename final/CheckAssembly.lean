/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/
-- Lean-level part of BUILD/check_assembly.py: prints the elaborated types of the 29 hypotheses h03 .. h31 of
-- YuQ9.all13Headlines_of_remaining_slabs with fully qualified names, one `ASSEMBLY_HYP hNN : <type>` line each.
-- Run: BUILD/check_assembly.py --lean-check --out OUT --packages PKGDIR (feeds this file to `lean --stdin`;
-- needs the backbone closure built in OUT).
import YuQ9.GateCheckBackbone

open Lean Meta Elab Command in
set_option pp.fullNames true in
#eval show CommandElabM Unit from do
  let some ci := (← getEnv).find? `YuQ9.all13Headlines_of_remaining_slabs
    | throwError "YuQ9.all13Headlines_of_remaining_slabs not found"
  liftTermElabM do
    forallTelescope ci.type fun xs _ => do
      for x in xs do
        let d ← x.fvarId!.getDecl
        logInfo m!"ASSEMBLY_HYP {d.userName} : {← ppExpr d.type}"
