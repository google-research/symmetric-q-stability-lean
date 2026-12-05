#!/usr/bin/env bash
# Copyright 2026 Google LLC
# Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
#
# build_plain.sh - plain-`lean` rebuild of QStab / YuHalf / YuQ9 (no Lake): dependency order, fresh output root.
#
#   BUILD/build_plain.sh --packages PKGDIR --out OUT [--sources SRC] [--lean LEAN] [--jobs N] [--mem-gb M]
#                        [--min-free-gb F] [--target M1,M2 | --libs L1,L2] [--rss-from results.tsv]
#                        [--expect results.tsv] [--default-rss-gb G] [--dry-run]
#
#   SRC      source root holding QStab/ YuHalf/ YuQ9/ (and YuHalf.lean, YuQ9.lean); default: the repository root
#   PKGDIR   the Mathlib packages at the pinned revisions (LOCKS/lake-manifest.json): a .lake/packages directory
#            after `lake exe cache get` (Lake layout <pkg>/.lake/build/lib/lean), a flat directory of package
#            olean roots, or a colon-separated list of olean roots. See LOCKS/REBUILD_TRUSTED_BASE.md.
#   OUT      a fresh, empty output root; oleans/ileans land at OUT/<Mod/Path>.olean, logs in OUT/.build/
#   LEAN     Lean 4.33.1 (commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6), e.g. the output of `elan which lean`
#            run in the repository (default: `lean` on PATH)
#   --jobs / --mem-gb / --min-free-gb   parallel lean processes, a budget for the sum of the per-module RSS
#            estimates (default 80% of MemTotal), and the MemAvailable floor below which no new job starts.
#            The job limit can be changed during a run: echo N > OUT/.build/jobs
#   --target builds only the import closure of the given modules, e.g.
#              --target YuQ9.Spec,YuQ9.SpecSanity,YuQ9.Gate      (statements + gate)
#              --target YuQ9.GateCheckBackbone                    (backbone closure)
#   --libs   builds whole libraries (default QStab,YuHalf,YuQ9; the whole of YuQ9 is very large, see EXPECTED.md)
#   Each module is compiled exactly as Lake would (a Lake-format --setup file with package symmetric_q_stability
#   and the [leanOptions] of LOCKS/lakefile.toml), so the .olean/.ilean bytes equal those of `lake build`.
#   Restart-safe: rerun the same command after an interruption; finished modules are skipped.
# Then: BUILD/run_gate.sh --component backbone --out OUT --packages PKGDIR   (YuQ9 trust gate, see EXPECTED.md)
set -euo pipefail
HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
KIT="$(cd "$HERE/.." && pwd)"
SRC="$KIT"; PKG=""; OUT=""; LEAN="lean"; JOBS=8
MEM="$(awk '/^MemTotal:/ {printf "%d", $2 * 0.8 / 1048576}' /proc/meminfo 2>/dev/null || echo 64)"
EXTRA=()
while [ $# -gt 0 ]; do
  case "$1" in
    --sources) SRC="$2"; shift 2;; --packages) PKG="$2"; shift 2;; --out) OUT="$2"; shift 2;;
    --lean) LEAN="$2"; shift 2;; --jobs) JOBS="$2"; shift 2;; --mem-gb) MEM="$2"; shift 2;;
    --target|--libs|--rss-from|--expect|--min-free-gb|--default-rss-gb|--lean-threads) EXTRA+=("$1" "$2"); shift 2;;
    --dry-run) EXTRA+=("$1"); shift;;
    -h|--help) sed -n '2,/^set -euo/p' "$0" | grep '^#' | sed 's/^# \{0,1\}//'; exit 0;;
    *) echo "unknown option $1 (see --help)"; exit 2;;
  esac
done
[ -n "$PKG" ] && [ -n "$OUT" ] || { echo "--packages and --out are required (see --help)"; exit 2; }
for d in QStab YuHalf YuQ9; do
  [ -d "$SRC/$d" ] || { echo "sources not found: $SRC/$d (give --sources SRC)"; exit 2; }
done
command -v "$LEAN" > /dev/null || { echo "lean not found: $LEAN (give --lean LEAN)"; exit 2; }
VER="$("$LEAN" --version | tail -1)"
case "$VER" in
  *"version 4.33.1"*"819816b2e0a3bf405af45ae5c7af2491d8f5bee6"*) ;;
  *) echo "wrong Lean: $VER (need 4.33.1, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6; see LOCKS/)"; exit 1;;
esac
MAPS="$(cat /proc/sys/vm/max_map_count 2>/dev/null || echo 0)"
[ "$MAPS" -ge 262144 ] || echo "note: vm.max_map_count=$MAPS; consider 'sudo sysctl -w vm.max_map_count=262144' (see EXPECTED.md)"
mkdir -p "$OUT"
exec python3 "$HERE/build_plain.py" --src "$SRC" --packages "$PKG" --out "$OUT" --lean "$LEAN" \
  --jobs "$JOBS" --mem-gb "$MEM" ${EXTRA[@]+"${EXTRA[@]}"}
