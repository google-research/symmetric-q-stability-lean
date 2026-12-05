#!/usr/bin/env bash
# Copyright 2026 Google LLC
# Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
# G1 Trust & Anti-Cheating Gate for the YuQ9 campaign.
# Usage:
#   bash scripts/gate.sh                 # fast static + pin + spec-isolation gate
#   bash scripts/gate.sh --elaborated    # also runs kernel dependency-cone gate (YuQ9/GateCheck.lean)
#   bash scripts/gate.sh --contracts     # also checks blueprint contracts against CONTRACTS.json
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$ROOT"
export PATH="$HOME/.elan/bin:$PATH"

GATE_SHA256="46c3e9e1e99db6c836a3b21411237a97db72799c2ffe54d85ec99c46f1c53360"

echo "=== [1/5] Toolchain & Mathlib Pin Check ==="
TOOLCHAIN="$(tr -d '[:space:]' < lean-toolchain)"
if [[ "$TOOLCHAIN" != "leanprover/lean4:v4.33.1" ]]; then
  echo "FAIL: lean-toolchain is '$TOOLCHAIN', expected 'leanprover/lean4:v4.33.1'" >&2
  exit 1
fi
if ! grep -q '0df444a360eaa60ab8c11dca51a86af692955474' lakefile.toml; then
  echo "FAIL: Mathlib rev pin missing or altered in lakefile.toml" >&2
  exit 1
fi
echo "OK: lean-toolchain=$TOOLCHAIN, Mathlib=0df444a360eaa60ab8c11dca51a86af692955474"

echo "=== [2/5] YuQ9/Spec.lean Standalone Import & Lock Check ==="
if grep -E '^[[:space:]]*import[[:space:]]+' YuQ9/Spec.lean | grep -Ev '^[[:space:]]*import[[:space:]]+Mathlib(\.[A-Za-z0-9_]+)*([[:space:]]|$)' >/dev/null; then
  echo "FAIL: YuQ9/Spec.lean imports a non-Mathlib module:" >&2
  grep -nE '^[[:space:]]*import[[:space:]]+' YuQ9/Spec.lean >&2
  exit 1
fi
if [[ -f SPEC_LOCK.sha256 ]]; then
  sha256sum -c SPEC_LOCK.sha256
  echo "OK: SPEC_LOCK.sha256 verified"
else
  echo "WARN: SPEC_LOCK.sha256 not yet frozen (provisional Spec phase)"
fi

echo "=== [3/5] Static Forbidden-Token Scan (YuQ9) ==="
python3 scripts/scan_forbidden.py \
  --root "$ROOT" \
  --lib YuQ9 \
  --spec YuQ9/Spec.lean \
  --allow scripts/allowlist.txt \
  --allowlist-sha256 "$GATE_SHA256"

echo "=== [4/5] Optional Contract & Elaborated Cone Checks ==="
for arg in "$@"; do
  case "$arg" in
    --contracts)
      if [[ -f CONTRACTS.json ]]; then
        python3 scripts/contracts.py check
      else
        echo "FAIL: --contracts requested but CONTRACTS.json does not exist" >&2
        exit 1
      fi
      ;;
    --elaborated)
      if [[ ! -f YuQ9/GateCheck.lean ]]; then
        echo "FAIL: --elaborated requested but YuQ9/GateCheck.lean does not exist" >&2
        exit 1
      fi
      OUT="$(LEAN_NUM_THREADS=2 lake env lean YuQ9/GateCheck.lean 2>&1)"
      echo "$OUT"
      if ! echo "$OUT" | grep -q "YUQ9_GATE: OK"; then
        echo "FAIL: YuQ9/GateCheck.lean did not emit YUQ9_GATE: OK" >&2
        exit 1
      fi
      if echo "$OUT" | grep -qE "YUQ9_GATE: (FAIL|ERROR|WARN)"; then
        echo "FAIL: YuQ9/GateCheck.lean emitted errors or warnings" >&2
        exit 1
      fi
      ;;
    *)
      echo "Unknown option: $arg" >&2
      exit 2
      ;;
  esac
done

echo "=== GATE PASSED ==="
