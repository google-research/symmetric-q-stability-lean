#!/usr/bin/env bash
# Copyright 2026 Google LLC
# Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
#
# run_gate.sh - run the YuQ9 trust gate (YuQ9/Gate.lean) on a built tree and check the output.
#
#   BUILD/run_gate.sh --component backbone|slabNN|all --out OUT --packages PKGDIR [--sources SRC] [--lean LEAN]
#                     [--work DIR] [--threads T]
#
#   backbone  re-elaborates YuQ9/GateCheckBackbone.lean (the backbone gate driver, part of the sources) with the
#             same Lake-format --setup file as build_plain.py (module=YuQ9.GateCheckBackbone, as in the archived
#             receipt). Needs the backbone closure in OUT (build_plain.sh --target YuQ9.GateCheckBackbone).
#             Nothing is written to OUT.
#   slabNN    (NN = 03 .. 31) feeds final/GateSlabNN.lean to `lean --stdin` (module=_stdin, as in the receipts):
#             it imports YuQ9.Interior.SlabNNSmoothBridge, SlabNNBridge, SlabNNUncond and YuQ9.Gate and runs
#             #check, #yuq9_gate_check, #yuq9_gate_modules YuQ9 YuHalf QStab, #yuq9_gate_crosscheck and
#             #print axioms on YuQ9.Interior.slabNN_strict_uncond. Needs the closure of these imports in OUT
#             (build_plain.sh --target YuQ9.Interior.SlabNNUncond,YuQ9.Gate).
#   all       backbone, then slab03 .. slab31, one after the other.
#
#   SRC defaults to the repository root, LEAN to `lean` on PATH (must be 4.33.1, commit 819816b2...),
#   WORK to ./gate_work, T (lean -j) to 8 as in the archived runs.
# For each component C it writes WORK/gate_C.log (the plain Lean output), WORK/gate_C.time (/usr/bin/time -v,
# when available) and WORK/gate_C.check.json (BUILD/check_gate_log.py: rc 0, no error, every YUQ9_GATE summary
# OK with axioms in {propext, Classical.choice, Quot.sound} and errors=0 warnings=0, crosscheck PASS, and the
# summary lines byte-identical to final/EXPECTED_GATE_LINES.tsv wherever the archived run had the same roots).
# Exit status 0 iff every requested component passes. RAM: see BUILD/EXPECTED.md (the middle slabs need far
# more than the backbone).
set -uo pipefail
HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
KIT="$(cd "$HERE/.." && pwd)"
SRC="$KIT"; OUT=""; PKG=""; LEAN="lean"; WORK="$PWD/gate_work"; THREADS=8; COMP=""
while [ $# -gt 0 ]; do
  case "$1" in
    --component) COMP="$2"; shift 2;; --out) OUT="$2"; shift 2;; --packages) PKG="$2"; shift 2;;
    --sources) SRC="$2"; shift 2;; --lean) LEAN="$2"; shift 2;; --work) WORK="$2"; shift 2;;
    --threads) THREADS="$2"; shift 2;;
    -h|--help) sed -n '2,/^set -uo/p' "$0" | grep '^#' | sed 's/^# \{0,1\}//'; exit 0;;
    *) echo "unknown option $1 (see --help)"; exit 2;;
  esac
done
[ -n "$COMP" ] && [ -n "$OUT" ] && [ -n "$PKG" ] || { echo "--component, --out and --packages are required (see --help)"; exit 2; }
case "$COMP" in
  all) COMPS="backbone $(seq -f 'slab%02g' 3 31 | tr '\n' ' ')";;
  backbone|slab0[3-9]|slab[12][0-9]|slab3[01]) COMPS="$COMP";;
  *) echo "unknown component $COMP (backbone, slab03 .. slab31, all)"; exit 2;;
esac

command -v "$LEAN" > /dev/null || { echo "lean not found: $LEAN (give --lean LEAN)"; exit 2; }
VER="$("$LEAN" --version | tail -1)"
case "$VER" in
  *"version 4.33.1"*"819816b2e0a3bf405af45ae5c7af2491d8f5bee6"*) ;;
  *) echo "wrong Lean: $VER (need 4.33.1, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6)"; exit 1;;
esac
OUT="$(cd "$OUT" && pwd)"; SRC="$(cd "$SRC" && pwd)"
mkdir -p "$WORK"; WORK="$(cd "$WORK" && pwd)"
# LEAN_PATH = OUT : the Mathlib package olean roots (same resolution as build_plain.py)
LP="$(python3 -c 'import sys; sys.path.insert(0, sys.argv[1]); import build_plain as b; print(":".join(b.resolve_package_roots(sys.argv[2])))' "$HERE" "$PKG")" || exit 2
export LEAN_PATH="$OUT:$LP"
ulimit -n 131072 2>/dev/null || true
TIMEV=(); [ -x /usr/bin/time ] && TIMEV=(/usr/bin/time -v -o)

overall=0
for C in $COMPS; do
  LOG="$WORK/gate_$C.log"; T0=$(date +%s)
  echo "=== gate $C start $(date -u +%FT%TZ)"
  if [ "$C" = backbone ]; then
    [ -f "$OUT/YuQ9/Interior/Assembly.olean" ] || echo "warning: $OUT does not look like a built backbone closure"
    SETUP="$WORK/YuQ9.GateCheckBackbone.setup.json"   # the same Lake-format setup as build_plain.py uses
    python3 -c 'import sys; sys.path.insert(0, sys.argv[1]); import build_plain as b; open(sys.argv[2], "w").write(b.setup_json("YuQ9.GateCheckBackbone"))' "$HERE" "$SETUP" || exit 2
    ( cd "$SRC" && ${TIMEV[@]+"${TIMEV[@]}" "$WORK/gate_$C.time"} "$LEAN" YuQ9/GateCheckBackbone.lean \
        --setup "$SETUP" -j "$THREADS" ) > "$LOG" 2>&1
    rc=$?
  else
    DRV="$KIT/final/Gate${C^}.lean"     # slab14 -> final/GateSlab14.lean
    [ -f "$DRV" ] || { echo "missing driver $DRV"; overall=1; continue; }
    ( cd "$WORK" && ${TIMEV[@]+"${TIMEV[@]}" "$WORK/gate_$C.time"} "$LEAN" -j "$THREADS" --stdin < "$DRV" ) > "$LOG" 2>&1
    rc=$?
  fi
  echo "=== gate $C lean rc=$rc wall=$(( $(date +%s) - T0 ))s"
  if [ -f "$WORK/gate_$C.time" ]; then
    grep -E 'Maximum resident set size|Elapsed \(wall clock\)' "$WORK/gate_$C.time" | sed 's/^\s*/    /'
  fi
  python3 "$HERE/check_gate_log.py" "$LOG" --component "$C" --expected "$KIT/final/EXPECTED_GATE_LINES.tsv" \
    --rc "$rc" --json "$WORK/gate_$C.check.json" > /dev/null
  crc=$?
  python3 - "$WORK/gate_$C.check.json" <<'EOF'
import json, sys
r = json.load(open(sys.argv[1]))
for s in r["summaries"]:
    print("    YUQ9_GATE %s module=%s scope=%s roots=%s n=%s project=%s library=%s axioms=[%s] errors=%s warnings=%s"
          % tuple(s[k] for k in ("status", "module", "scope", "roots", "n", "project", "library", "axioms",
                                 "errors", "warnings")))
for c in r["comparisons"]:
    print("    vs %s (%s, exact=%s): %s" % (c["receipt"], c["scope"], c["exact"],
                                          "IDENTICAL" if c["identical"] else "different"))
print("    check: %s%s" % ("PASS" if r["ok"] else "FAIL", "" if r["ok"] else " - " + "; ".join(r["problems"][:5])))
EOF
  [ "$crc" -eq 0 ] || overall=1
done
exit $overall
