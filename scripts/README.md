# scripts/

These are the static trust gates used during development. They complement the elaborated kernel gates in `final/`
and `BUILD/` (see `HOW_TO_VERIFY.md`).

| File | Purpose |
|---|---|
| `gate.sh` | Static gate for `YuQ9`. It checks the toolchain and Mathlib pins. It checks that `YuQ9/Spec.lean` imports only Mathlib and, if `SPEC_LOCK.sha256` exists, that the lock matches. It runs the forbidden-token scan over every `YuQ9/**/*.lean`. Optionally (`--elaborated`) it runs the kernel dependency-cone gate `YuQ9/GateCheck.lean`, and `--contracts` runs the statement-drift check. |
| `gate_yuhalf.sh` | The same gate for `YuHalf` and `QStab`. Here `SPEC_LOCK.sha256` is required. |
| `scan_forbidden.py` | Forbidden-token scan. It strips comments and string literals, then rejects `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `opaque`, `macro`, `syntax`, `elab`, `run_cmd`, `Lean.Elab`, `IO.` and the other listed tokens. It restricts notation-like commands and applies extra rules to `Spec.lean`. |
| `allowlist.txt` | Allowlist for restricted tokens (empty: nothing is allowlisted). |
| `contracts.py` | Statement-drift check of recorded theorem statements against `CONTRACTS.json`. It is used only with `gate.sh --contracts`, and `CONTRACTS.json` is not shipped. |

Run from the repository root, with Lean v4.33.1 installed through elan:

```bash
bash scripts/gate.sh          # YuQ9 static gate
bash scripts/gate_yuhalf.sh   # YuHalf + QStab static gate
```

## Differences from the development tree

* A two-line license header follows the shebang line, so line numbers shift by 2.
* The scan skips exactly one file, the trusted gate file (`YuQ9/Gate.lean` or `YuHalf/Gate.lean`), and identifies
  it by sha256 (`GATE_SHA256`). The released Lean files carry a license header, so `GATE_SHA256` is now the sha256
  of the released file: the header followed by the unchanged original bytes.
  * `YuQ9/Gate.lean`: `46c3e9e1e99db6c836a3b21411237a97db72799c2ffe54d85ec99c46f1c53360`
  * `YuHalf/Gate.lean`: `1459eb67380b94df70bb3863a10560d8ee4cde67d0192b88ea636c202bf1c87d`
* Not included: a development-only kit builder (`mk_kit.py`) and duplicate copies of the scripts from the q = 1/2
  development tree.
