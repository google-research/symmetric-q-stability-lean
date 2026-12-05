# final/: gate drivers, archived gate receipts, verification record

| file | what it is |
|---|---|
| `GateSlab03.lean` .. `GateSlab31.lean` | trust-gate drivers, one per middle interior slab. Each imports `YuQ9.Interior.SlabNNSmoothBridge`, `SlabNNBridge`, `SlabNNUncond` and `YuQ9.Gate`, then runs `#check`, `#yuq9_gate_check`, `#yuq9_gate_modules YuQ9 YuHalf QStab`, `#yuq9_gate_crosscheck` and `#print axioms` on `YuQ9.Interior.slabNN_strict_uncond`. This is the form of the archived single-slab runs. `BUILD/run_gate.sh --component slabNN` feeds the file to `lean --stdin`. |
| (backbone driver) | `YuQ9/GateCheckBackbone.lean` in the sources: it proves `YuQ9.all13Headlines_of_remaining_slabs` and runs the gate on it, on the six Stage H0 headlines, on the interior/exterior reductions and on all modules of its import closure. `BUILD/run_gate.sh --component backbone` re-elaborates it. |
| `CheckAssembly.lean` | Lean-level part of `BUILD/check_assembly.py --lean-check`: prints the elaborated types of the 29 hypotheses of `YuQ9.all13Headlines_of_remaining_slabs`. |
| `EXPECTED_GATE_LINES.tsv` | for the backbone and each slab, the two `YUQ9_GATE` summary lines (`decls` and `modules` scope) of its archived run; `exact=yes` where that run had the same roots as the driver here (the line must then be reproduced byte for byte), `exact=no` for the slabs checked in the two combined runs (13+17, 25..31). Used by `BUILD/run_gate.sh` and `BUILD/check_gate_log.py`. |
| `receipts/*.log` | the 15 archived gate logs (23 distinct runs), with host names replaced by neutral labels; every `YUQ9_GATE` line is byte-identical to the original. |
| `VERIFICATION_RECORD.md` | the 23 runs: component, roots, cone sizes, axioms, errors, warnings, and the list of edits made to the receipts. |

All receipts pass `BUILD/check_gate_log.py` (run `python3 BUILD/check_gate_log.py final/receipts/<file> --component
<slabNN|backbone> --expected final/EXPECTED_GATE_LINES.tsv`).
