#!/usr/bin/env python3
# Copyright 2026 Google LLC
# Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
"""verify_sources.py - check a source tree against SOURCES_MANIFEST.tsv (presence, size and sha256 of every file).

    verify_sources.py [--sources SRC] [--manifest SOURCES_MANIFEST.tsv] [--subset] [--modules FILE]
                      [--no-extras] [--jobs N] [--json OUT.json]
    verify_sources.py --write MANIFEST.tsv [--sources SRC] [--jobs N]

SRC defaults to the repository root and the manifest to SOURCES_MANIFEST.tsv there. The manifest is a TSV with a
`#`-prefixed header line; the path column may be called source_relpath, relpath, path or file, the hash column
source_sha256 or sha256, and an optional size column bytes or size. Paths are relative to SRC.

Checks (each failure is listed; exit status 0 iff there is none):
  * every manifest file is present under SRC with the recorded sha256 (and size, if recorded). With --subset,
    absent manifest files are allowed (e.g. a tree holding only the backbone closure), but every present one
    must match;
  * every *.lean file under SRC/QStab, SRC/YuHalf, SRC/YuQ9 (and SRC/QStab.lean, SRC/YuHalf.lean,
    SRC/YuQ9.lean) is listed in the manifest (skip with --no-extras);
  * the manifest has no duplicate paths;
  * with --modules FILE (one module per line, first column; e.g. OUT/.build/selection.txt), each of those
    modules is present and listed.

--write generates a manifest for SRC with the columns
  module, source_relpath, source_sha256, bytes, lines, project_imports
(the project imports are read from the file headers, as by BUILD/build_plain.py).
"""
import argparse
import concurrent.futures as cf
import hashlib
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
KIT = os.path.dirname(HERE)
sys.path.insert(0, HERE)
import build_plain  # noqa: E402

LIBS = build_plain.PROJECT_LIBS
PATH_COLS = ("source_relpath", "relpath", "path", "file")
SHA_COLS = ("source_sha256", "sha256")
SIZE_COLS = ("bytes", "size")


def digest(path):
    h, n, lines = hashlib.sha256(), 0, 0
    with open(path, "rb") as f:
        for b in iter(lambda: f.read(1 << 22), b""):
            h.update(b)
            n += len(b)
            lines += b.count(b"\n")
    return h.hexdigest(), n, lines


def project_files(src):
    out = []
    for lib in LIBS:
        if os.path.isfile(os.path.join(src, lib + ".lean")):
            out.append(lib + ".lean")
        for dp, dn, fn in os.walk(os.path.join(src, lib)):
            dn.sort()
            for f in sorted(fn):
                if f.endswith(".lean"):
                    out.append(os.path.relpath(os.path.join(dp, f), src).replace(os.sep, "/"))
    return out


def read_manifest(path):
    hdr, rows = None, []
    with open(path, encoding="utf-8") as f:
        for line in f:
            line = line.rstrip("\n")
            if not line:
                continue
            if line.startswith("#"):
                if hdr is None:
                    hdr = line[1:].split("\t")
                continue
            if hdr is None:
                sys.exit("manifest has no '#' header line: " + path)
            rows.append(dict(zip(hdr, line.split("\t"))))
    pc = next((c for c in PATH_COLS if c in hdr), None)
    sc = next((c for c in SHA_COLS if c in hdr), None)
    zc = next((c for c in SIZE_COLS if c in hdr), None)
    if not pc or not sc:
        sys.exit("manifest needs a path column (%s) and a sha256 column (%s); header: %s"
                 % ("/".join(PATH_COLS), "/".join(SHA_COLS), hdr))
    return rows, pc, sc, zc


def write_manifest(a, src):
    files = project_files(src)
    with cf.ThreadPoolExecutor(a.jobs) as ex:
        digs = list(ex.map(lambda r: digest(os.path.join(src, r)), files))
    with open(a.write, "w", encoding="utf-8") as f:
        f.write("#module\tsource_relpath\tsource_sha256\tbytes\tlines\tproject_imports\n")
        for rel, (sha, n, lines) in zip(files, digs):
            mod = rel[:-5].replace("/", ".")
            imps = [x for x in build_plain.parse_imports(os.path.join(src, rel)) if build_plain.is_project_module(x)]
            f.write("%s\t%s\t%s\t%d\t%d\t%s\n" % (mod, rel, sha, n, lines, ",".join(sorted(set(imps)))))
    print("wrote %s: %d files, %.1f MB" % (a.write, len(files), sum(d[1] for d in digs) / 1e6))


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--sources", default=KIT)
    ap.add_argument("--manifest", default=os.path.join(KIT, "SOURCES_MANIFEST.tsv"))
    ap.add_argument("--subset", action="store_true")
    ap.add_argument("--modules", default="")
    ap.add_argument("--no-extras", action="store_true")
    ap.add_argument("--jobs", type=int, default=16)
    ap.add_argument("--json", default="")
    ap.add_argument("--write", default="")
    a = ap.parse_args()
    src = os.path.realpath(a.sources)
    if a.write:
        write_manifest(a, src)
        return
    rows, pc, sc, zc = read_manifest(a.manifest)
    problems, counts = [], dict(manifest_rows=len(rows), checked=0, matched=0, absent=0, mismatched=0,
                                size_mismatched=0, extras=0, duplicates=0, modules_missing=0)
    seen = {}
    for r in rows:
        rel = r[pc]
        if rel in seen:
            counts["duplicates"] += 1
            problems.append("duplicate manifest path: " + rel)
        seen[rel] = r
    present = [rel for rel in seen if os.path.isfile(os.path.join(src, rel))]
    present_set = set(present)
    absent = [rel for rel in seen if rel not in present_set]
    counts["absent"] = len(absent)
    if absent and not a.subset:
        problems += ["missing: " + rel for rel in absent[:50]]
        if len(absent) > 50:
            problems.append("... and %d more missing files" % (len(absent) - 50))
    with cf.ThreadPoolExecutor(a.jobs) as ex:
        digs = dict(zip(present, ex.map(lambda rel: digest(os.path.join(src, rel)), present)))
    bad = []
    for rel in present:
        sha, n, _ = digs[rel]
        counts["checked"] += 1
        exp = seen[rel]
        ok = sha == exp[sc].strip().lower()
        if zc and exp.get(zc, "").strip():
            if int(exp[zc]) != n:
                counts["size_mismatched"] += 1
                ok = False
        if ok:
            counts["matched"] += 1
        else:
            counts["mismatched"] += 1
            bad.append(rel)
    problems += ["sha256/size mismatch: " + rel for rel in bad[:50]]
    if len(bad) > 50:
        problems.append("... and %d more mismatches" % (len(bad) - 50))
    if not a.no_extras:
        extras = [rel for rel in project_files(src) if rel not in seen]
        counts["extras"] = len(extras)
        problems += ["not in the manifest: " + rel for rel in extras[:50]]
        if len(extras) > 50:
            problems.append("... and %d more unlisted files" % (len(extras) - 50))
    if a.modules:
        mods = []
        for line in open(a.modules):
            if line.strip() and not line.startswith("#"):
                mods.append(line.split("\t")[0].strip())
        for m in mods:
            rel = build_plain.mod_to_rel(m)
            if rel not in seen or not os.path.isfile(os.path.join(src, rel)):
                counts["modules_missing"] += 1
                if counts["modules_missing"] <= 50:
                    problems.append("required module missing or unlisted: " + m)
        counts["modules_required"] = len(mods)
    res = dict(ok=not problems, sources=src, manifest=os.path.abspath(a.manifest), subset=a.subset,
               counts=counts, problems=problems)
    if a.json:
        with open(a.json, "w") as f:
            json.dump(res, f, indent=1)
    print(json.dumps(counts))
    for p in problems[:100]:
        print("PROBLEM: " + p)
    print("VERIFY_SOURCES: %s (%d of %d manifest files present and matching%s)" % (
        "OK" if not problems else "FAIL", counts["matched"], len(rows),
        ", subset mode" if a.subset else ""))
    sys.exit(0 if not problems else 1)


if __name__ == "__main__":
    main()
