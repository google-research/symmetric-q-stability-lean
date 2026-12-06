# final/: gate drivers, clean-rebuild gate receipts, verification record

| file | what it is |
|---|---|
| `GateSlab03.lean` .. `GateSlab31.lean` | trust-gate drivers, one per middle interior slab. Each imports `YuQ9.Interior.SlabNNSmoothBridge`, `SlabNNBridge`, `SlabNNUncond` and `YuQ9.Gate`, then runs `#check`, `#yuq9_gate_check`, `#yuq9_gate_modules YuQ9 YuHalf QStab`, `#yuq9_gate_crosscheck` and `#print axioms` on `YuQ9.Interior.slabNN_strict_uncond`. `BUILD/run_gate.sh --component slabNN` feeds the file to `lean --stdin`. |
| (backbone driver) | `YuQ9/GateCheckBackbone.lean` in the sources: it proves `YuQ9.all13Headlines_of_remaining_slabs` and runs the gate on it, on the six Stage H0 headlines, on the interior/exterior reductions and on all modules of its import closure. `BUILD/run_gate.sh --component backbone` re-elaborates it. |
| `CheckAssembly.lean` | Lean-level part of `BUILD/check_assembly.py --lean-check`: prints the elaborated types of the 29 hypotheses of `YuQ9.all13Headlines_of_remaining_slabs`. |
| `EXPECTED_GATE_LINES.tsv` | for the backbone and all 29 middle slabs (60 rows), the two `YUQ9_GATE` summary lines (`decls` and `modules` scope) from the 30 uniform clean-rebuild runs on the released v1.0.0 sources (`exact=yes` for every row). Used by `BUILD/run_gate.sh` and `BUILD/check_gate_log.py`. |
| `receipts/*.log` | the 30 unmodified clean-rebuild gate logs (`gate_backbone.log`, `gate_slab03.log` .. `gate_slab31.log`), zero edited lines and zero host names. |
| `VERIFICATION_RECORD.md` | the 30 uniform runs: component, roots, cone sizes, axioms, errors, warnings, wall time, peak RSS, all 29 `#check` theorem types, and receipt SHA-256 digests. |

All 30 receipts pass `BUILD/check_gate_log.py` byte-identically (run `python3 BUILD/check_gate_log.py final/receipts/gate_<C>.log --component <C> --expected final/EXPECTED_GATE_LINES.tsv`).
