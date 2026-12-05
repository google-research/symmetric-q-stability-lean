#!/usr/bin/env python3
# Copyright 2026 Google LLC
# Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
"""Statement-drift check for blueprint contracts (lead tool; workers must not edit).

Usage:
  contracts.py snapshot [--root R]   # record every `theorem`/`lemma` statement in QStab/**/*.lean (except Spec)
                                     # into scripts/contracts.json (only run by the lead when contracts change)
  contracts.py check [--root R]      # verify every recorded contract still exists, in the same file, with the
                                     # same whitespace-normalised statement text; exit 1 on drift
  contracts.py move <src> <dst> <name>...           # relocate recorded contracts (statement text must be unchanged)
  contracts.py add <dst> <name>=<statement>...      # record NEW contracts (names recorded in no file) whose current
                                                    # statement in <dst> equals the given text exactly

A statement is the text from `theorem NAME` up to the first top-level `:=` (binders and type), comments
stripped and whitespace normalised.
"""
import json
import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
SNAP = ROOT / "CONTRACTS.json"


def strip_comments(src: str) -> str:
    out, i, n, depth = [], 0, len(src), 0
    while i < n:
        if depth > 0:
            if src.startswith("/-", i):
                depth += 1; i += 2; continue
            if src.startswith("-/", i):
                depth -= 1; i += 2; continue
            out.append("\n" if src[i] == "\n" else " "); i += 1; continue
        if src.startswith("/-", i):
            depth = 1; i += 2; continue
        if src.startswith("--", i):
            j = src.find("\n", i); j = n if j < 0 else j
            i = j; continue
        out.append(src[i]); i += 1
    return "".join(out)


DECL = re.compile(r"(?m)^(?:private\s+|protected\s+)?(?:theorem|lemma)\s+([^\s(\[{:]+)")


def statements(path: pathlib.Path) -> dict:
    src = strip_comments(path.read_text())
    res = {}
    for m in DECL.finditer(src):
        name = m.group(1)
        j = m.end()
        depth = 0
        k = j
        while k < len(src):
            c = src[k]
            if c in "([{⟨":
                depth += 1
            elif c in ")]}⟩":
                depth -= 1
            elif depth == 0 and src.startswith(":=", k):
                break
            k += 1
        res[name] = " ".join(src[j:k].split())
    return res


def collect(root: pathlib.Path) -> dict:
    out = {}
    for lib in ("YuHalf", "QStab"):
        for p in sorted((root / lib).rglob("*.lean")):
            rel = str(p.relative_to(root))
            if rel in ("YuHalf/Spec.lean", "YuHalf/Gate.lean", "QStab/Spec.lean", "QStab/Gate.lean"):
                continue
            if rel.startswith("YuHalf/Cert/Data/") or rel.startswith("QStab/Cert/Pair/Data/"):
                continue
            st = statements(p)
            if st:
                out[rel] = st
    return out


def main() -> int:
    args = sys.argv[1:]
    root = ROOT
    if "--root" in args:
        root = pathlib.Path(args[args.index("--root") + 1]).resolve()
    snap_path = root / "CONTRACTS.json"
    if not args or args[0] not in ("snapshot", "check", "move", "add"):
        print(__doc__); return 2
    if args[0] == "move":
        src, dst, names = args[1], args[2], [a for a in args[3:] if a != "--root"]
        snap = json.loads(snap_path.read_text())
        cur = statements(root / dst)
        for name in names:
            rec = snap.get(src, {}).get(name)
            if rec is None:
                print(f"not recorded in {src}: {name}"); return 1
            if cur.get(name) != rec:
                print(f"REFUSED {name}: statement in {dst} differs\n  recorded: {rec}\n  now:      {cur.get(name)}"); return 1
        for name in names:
            snap.setdefault(dst, {})[name] = snap[src].pop(name)
            print(f"moved {name}: {src} -> {dst}")
        if not snap.get(src):
            snap.pop(src, None)
        snap_path.write_text(json.dumps(snap, indent=1, ensure_ascii=False) + "\n")
        return 0
    if args[0] == "add":
        rest = args[1:]
        if "--root" in rest:
            k = rest.index("--root"); del rest[k:k + 2]
        dst, specs = rest[0], rest[1:]
        snap = json.loads(snap_path.read_text())
        cur = statements(root / dst)
        todo = []
        for spec in specs:
            name, sep, expected = spec.partition("=")
            if not sep or not name:
                print(f"bad argument {spec!r} (want NAME=STATEMENT)"); return 1
            expected = " ".join(expected.split())
            if name in snap.get(dst, {}):
                if snap[dst][name] == expected:
                    print(f"already recorded: {name} in {dst}"); continue
                print(f"REFUSED {name}: recorded in {dst} with a different statement"); return 1
            others = [f for f, sts in snap.items() if name in sts]
            if others:
                print(f"REFUSED {name}: already recorded in {others} (use move)"); return 1
            if cur.get(name) != expected:
                print(f"REFUSED {name}: statement in {dst} differs\n  expected: {expected}\n  now:      {cur.get(name)}"); return 1
            todo.append((name, expected))
        for name, st in todo:
            snap.setdefault(dst, {})[name] = st
            print(f"added {name}: {dst}")
        snap_path.write_text(json.dumps(snap, indent=1, ensure_ascii=False) + "\n")
        return 0
    if args[0] == "snapshot":
        data = collect(root)
        snap_path.write_text(json.dumps(data, indent=1, ensure_ascii=False) + "\n")
        print(f"snapshot: {sum(len(v) for v in data.values())} statements in {len(data)} files")
        return 0
    snap = json.loads(snap_path.read_text())
    now = collect(root)
    bad = 0
    for f, sts in snap.items():
        for name, st in sts.items():
            cur = now.get(f, {}).get(name)
            if cur is None:
                print(f"MISSING {f}: {name}"); bad += 1
            elif cur != st:
                print(f"DRIFT   {f}: {name}\n  was: {st}\n  now: {cur}"); bad += 1
    total = sum(len(v) for v in snap.values())
    print(f"contracts checked: {total}, problems: {bad}")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
