#!/usr/bin/env python3
# Copyright 2026 Google LLC
# Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
"""build_plain.py - compile the QStab / YuHalf / YuQ9 sources with plain `lean` (no Lake).

Every selected module is compiled in dependency order into a FRESH output root, with N parallel
`lean` processes and a memory-aware scheduler. The per-module invocation is the canonical one of the
release (the same as Lake's, so the .olean/.ilean bytes equal those of `lake build`):

    cwd = SRC,  LEAN_PATH = OUT:<package roots>
    lean <Mod/Path>.lean -o OUT/<Mod/Path>.olean -i OUT/<Mod/Path>.ilean \\
         --setup OUT/.build/setup/<Mod>.setup.json --json -j 1

with one Lake-format setup file per module (it fixes the module name, the package name and the
[leanOptions] of LOCKS/lakefile.toml):

    {"plugins": [], "package": "symmetric_q_stability",
     "options": {"relaxedAutoImplicit": false, "autoImplicit": false},
     "name": "<Mod>", "isModule": false, "importArts": {}, "dynlibs": []}

Do not add command-line options (-D..., --root): they change the bytes or drop the package name.
Per-module exceptions are listed in BUILD/MODULE_OPTIONS.tsv (exact module name or fnmatch glob pattern,
TAB, JSON object of extra Lean options, e.g. {"Elab.async": false, "maxRecDepth": 1500000}); matching
entries are merged into the "options" of that module's setup file and into its build key (exact entries
override glob patterns). They record the non-default elaborator options used by the clean release rebuild
(Elab.async changes only auxiliary `_proof_*` declaration names/counts, never theorem statements or
axioms). --module-options FILE reads another table; --module-options '' uses none.
All project oleans live in the single root OUT: Lean resolves a library root directory (QStab, YuHalf,
YuQ9) to the first LEAN_PATH entry that contains it.

The import graph is read from the source headers (`import A.B.C` lines). Project modules are the files
SRC/QStab/**.lean, SRC/YuHalf/**.lean, SRC/YuQ9/**.lean and the root files SRC/QStab.lean,
SRC/YuHalf.lean, SRC/YuQ9.lean when present. Every other import must be found as an .olean in a
package root (Mathlib and its dependencies) or in the toolchain (Init, Std, Lean, Lake).

Selection
  --target M1,M2   the import closure of the given modules (they must be project modules)
  --libs L1,L2     all modules of the given libraries (default: QStab,YuHalf,YuQ9; 656,221 modules total,
                   655,388 in YuQ9, producing several TB of oleans; use --target for the backbone or a slab)

Restart safety
  A module counts as done only after rc 0 with no error message; a done-marker OUT/.build/done/<M>
  then records the olean sha256/size and a build key = sha256(module, source sha256, lean githash,
  setup options, build keys of its project imports). On a restart, modules whose marker, olean size
  and build key all match are skipped; everything else (including all dependents of a changed
  source) is rebuilt. Stale outputs of a module are deleted before it is recompiled.

Memory-aware scheduling
  A job starts only if (a) fewer than --jobs are running, (b) the RSS estimates of the running jobs
  plus its own fit into --mem-gb, and (c) MemAvailable (from /proc/meminfo) minus its estimate stays
  above --min-free-gb. One job always runs. Estimates come from --rss-from (a results.tsv of an
  earlier run, column maxrss_kb) or --default-rss-gb. Ready modules with the longest remaining
  dependency chain start first. The job limit can be changed during a run by writing a number to
  OUT/.build/jobs (delete the file to return to --jobs).

Outputs
  OUT/<Mod/Path>.olean / .ilean, OUT/.build/logs/<M>.jsonl (Lean messages) and .err,
  OUT/.build/results.tsv (module, rc, errors, warnings, sorry_warnings, wall_s, maxrss_kb, user_s,
  sys_s, olean_sha256, olean_bytes, expected_sha256, match) for the modules compiled by this
  invocation (results.partial.tsv accumulates across restarts), OUT/.build/summary.json,
  OUT/.build/selection.txt (module, source sha256, project imports; topological order).
  Exit status 0 iff every selected module compiled with rc 0 and no error message.

usage:
  build_plain.py --src SRC --packages PKGDIR --out OUT [--lean LEAN] [--jobs N] [--mem-gb M]
                 [--min-free-gb F] [--target M1,M2 | --libs L1,L2] [--default-rss-gb G]
                 [--rss-from results.tsv] [--lean-threads T] [--expect results.tsv] [--dry-run]
  PKGDIR is a directory holding the Mathlib package directories (aesop batteries importGraph
  LeanSearchClient mathlib plausible proofwidgets Qq), either in the Lake layout
  <pkg>/.lake/build/lib/lean (e.g. a .lake/packages directory after `lake exe cache get`) or flat
  (<pkg>/ holds the oleans), or a colon-separated list of olean roots.
"""
import argparse
import collections
import fnmatch
import hashlib
import heapq
import json
import os
import subprocess
import sys
import threading
import time

PKGS = ["aesop", "batteries", "importGraph", "LeanSearchClient", "mathlib", "plausible", "proofwidgets", "Qq"]
PROJECT_LIBS = ["QStab", "YuHalf", "YuQ9"]
PACKAGE = "symmetric_q_stability"                                      # name in LOCKS/lakefile.toml
LEAN_OPTIONS = {"relaxedAutoImplicit": False, "autoImplicit": False}   # [leanOptions] of LOCKS/lakefile.toml
HEADER_WORDS = {"module", "prelude", "public", "private", "meta"}


def load_module_options(path):
    """BUILD/MODULE_OPTIONS.tsv: lines `module_or_glob<TAB>{JSON object of extra Lean options}`; '#' starts a comment."""
    exact, globs = {}, []
    if path and os.path.isfile(path):
        with open(path) as f:
            for line in f:
                line = line.rstrip("\n")
                if not line.strip() or line.startswith("#"):
                    continue
                mod, js = line.split("\t", 1)
                extra = json.loads(js)
                if not isinstance(extra, dict):
                    raise ValueError("%s: options of %s must be a JSON object" % (path, mod))
                if any(ch in mod for ch in "*?["):
                    globs.append((mod, extra))
                else:
                    exact[mod] = extra
    return exact, globs


MODULE_OPTIONS = load_module_options(os.path.join(os.path.dirname(os.path.abspath(__file__)), "MODULE_OPTIONS.tsv"))


def module_lean_options(module):
    """[leanOptions] of LOCKS/lakefile.toml plus any matching glob/exact entries in MODULE_OPTIONS.tsv."""
    opts = dict(LEAN_OPTIONS)
    exact, globs = MODULE_OPTIONS
    for pat, extra in globs:
        if fnmatch.fnmatchcase(module, pat):
            opts.update(extra)
    if module in exact:
        opts.update(exact[module])
    return opts


def setup_json(module, options=None):
    """The Lake-format --setup document of one module (byte-for-byte what the release farm uses)."""
    doc = {"plugins": [], "package": PACKAGE,
           "options": options if options is not None else module_lean_options(module),
           "name": module, "isModule": False, "importArts": {}, "dynlibs": []}
    return json.dumps(doc)


def sha256_file(p):
    h = hashlib.sha256()
    with open(p, "rb") as f:
        for b in iter(lambda: f.read(1 << 22), b""):
            h.update(b)
    return h.hexdigest()


# ----------------------------------------------------------------------------------------------
# Lean header parsing
# ----------------------------------------------------------------------------------------------

def _skip_ws_comments(s, i):
    """Skip whitespace, `--` line comments and (nested) `/- -/` block comments.
    Returns (i, ok); ok is False if the text ended inside a block comment."""
    n = len(s)
    while i < n:
        c = s[i]
        if c in " \t\r\n\f\v":
            i += 1
        elif s.startswith("--", i):
            j = s.find("\n", i)
            if j < 0:
                return n, True
            i = j + 1
        elif s.startswith("/-", i):
            depth, i = 1, i + 2
            while depth and i < n:
                if s.startswith("/-", i):
                    depth, i = depth + 1, i + 2
                elif s.startswith("-/", i):
                    depth, i = depth - 1, i + 2
                else:
                    i += 1
            if depth:
                return n, False
        else:
            break
    return i, True


def _id_char(ch):
    return ch.isalnum() or ch in "_'!?" or (ord(ch) > 127 and ch not in "\u00ab\u00bb")


def _read_ident(s, i):
    """Read a (possibly dotted, possibly «escaped») identifier starting at s[i]."""
    n = len(s)
    parts = []
    while i < n:
        if s[i] == "\u00ab":
            j = s.find("\u00bb", i + 1)
            if j < 0:
                return None, n
            parts.append(s[i + 1:j])
            i = j + 1
        else:
            j = i
            while j < n and _id_char(s[j]):
                j += 1
            if j == i:
                return (".".join(parts) if parts else None), i
            parts.append(s[i:j])
            i = j
        if i + 1 < n and s[i] == "." and (_id_char(s[i + 1]) or s[i + 1] == "\u00ab"):
            i += 1
            continue
        break
    return ".".join(parts), i


def _parse_header(s, complete):
    """Parse the header of s. Returns the import list, or None if more text is needed."""
    i = 1 if s.startswith("\ufeff") else 0
    imports, expect_mod = [], False
    while True:
        i, ok = _skip_ws_comments(s, i)
        if not ok:
            return imports if complete else None
        if i >= len(s):
            return imports if complete else None
        name, j = _read_ident(s, i)
        if name is None:
            return imports              # the header ends at the first non-identifier token
        if j >= len(s) and not complete:
            return None                 # the identifier may continue in the next chunk
        i = j
        if expect_mod:
            if name == "all":
                continue
            imports.append(name)
            expect_mod = False
        elif name == "import":
            expect_mod = True
        elif name in HEADER_WORDS:
            continue
        else:
            return imports


def parse_imports(path):
    """The imported module names of a Lean 4 source file (header only; reads as little as needed)."""
    with open(path, "rb") as f:
        raw, step = b"", 1 << 16
        while True:
            more = f.read(step)
            raw += more
            eof = len(more) < step
            res = _parse_header(raw.decode("utf-8", errors="replace"), complete=eof)
            if res is not None:
                return res
            step *= 4


def mod_to_rel(m):
    return m.replace(".", "/") + ".lean"


def is_project_module(m):
    return m.split(".", 1)[0] in PROJECT_LIBS


# ----------------------------------------------------------------------------------------------
# helpers
# ----------------------------------------------------------------------------------------------

def mem_available_gb():
    try:
        with open("/proc/meminfo") as f:
            for line in f:
                if line.startswith("MemAvailable:"):
                    return int(line.split()[1]) / 1048576.0
    except OSError:
        pass
    return float("inf")


def resolve_package_roots(spec):
    roots = []
    if os.path.isdir(spec) and os.path.isdir(os.path.join(spec, "mathlib")):
        for p in PKGS:
            base = os.path.join(os.path.realpath(spec), p)
            lake = os.path.join(base, ".lake", "build", "lib", "lean")
            if os.path.isdir(lake):
                roots.append(lake)
            elif os.path.isdir(base):
                roots.append(base)
            else:
                sys.exit("package missing: %s (looked for %s)" % (base, lake))
    else:
        roots = [os.path.realpath(x) for x in spec.split(":") if x]
    for r in roots:
        if not os.path.isdir(r):
            sys.exit("package root missing: " + r)
    return roots


def read_tsv(path):
    hdr = None
    with open(path) as f:
        for line in f:
            line = line.rstrip("\n")
            if not line:
                continue
            if line.startswith("#"):
                if hdr is None:
                    hdr = line[1:].split("\t")
                continue
            if hdr:
                yield dict(zip(hdr, line.split("\t")))


# ----------------------------------------------------------------------------------------------
# main
# ----------------------------------------------------------------------------------------------

def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--src", required=True, help="source root holding QStab/ YuHalf/ YuQ9/")
    ap.add_argument("--packages", required=True)
    ap.add_argument("--out", required=True)
    ap.add_argument("--lean", default="lean")
    ap.add_argument("--jobs", type=int, default=8)
    ap.add_argument("--mem-gb", type=float, default=64.0)
    ap.add_argument("--min-free-gb", type=float, default=6.0)
    ap.add_argument("--target", default="")
    ap.add_argument("--libs", default=",".join(PROJECT_LIBS))
    ap.add_argument("--default-rss-gb", type=float, default=4.0)
    ap.add_argument("--rss-from", default="")
    ap.add_argument("--lean-threads", type=int, default=1, help="lean -j (output-neutral; the canonical value is 1)")
    ap.add_argument("--expect", default="", help="results.tsv of an earlier run: compare olean sha256")
    ap.add_argument("--dry-run", action="store_true", help="only resolve the selection and print it")
    ap.add_argument("--module-options", default=None,
                    help="per-module extra Lean options (default: BUILD/MODULE_OPTIONS.tsv; an empty value: none)")
    a = ap.parse_args()
    global MODULE_OPTIONS
    if a.module_options is not None:
        MODULE_OPTIONS = load_module_options(a.module_options)

    src = os.path.realpath(a.src)
    out = os.path.realpath(a.out)
    lakefile = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "LOCKS", "lakefile.toml")
    try:
        import tomllib
        with open(lakefile, "rb") as f:
            cfg = tomllib.load(f)
        if cfg.get("name") != PACKAGE or cfg.get("leanOptions", {}) != LEAN_OPTIONS:
            print("warning: %s (name=%r, leanOptions=%r) differs from the setup used here (%r, %r)"
                  % (lakefile, cfg.get("name"), cfg.get("leanOptions"), PACKAGE, LEAN_OPTIONS), flush=True)
    except (ImportError, OSError, ValueError):
        pass
    pkg_roots = resolve_package_roots(a.packages)
    lean_path = ":".join([out] + pkg_roots)
    try:
        run_lean = lambda *x: subprocess.run([a.lean] + list(x), capture_output=True, text=True, check=True).stdout.strip()
        githash, version, libdir = run_lean("--githash"), run_lean("--version"), run_lean("--print-libdir")
    except (OSError, subprocess.CalledProcessError) as e:
        sys.exit("cannot run lean (%s): %s" % (a.lean, e))
    search_roots = [libdir] + pkg_roots

    # ---- selection and import graph
    t_scan = time.time()
    deps, ext_deps = {}, {}

    def scan(m):
        p = os.path.join(src, mod_to_rel(m))
        if not os.path.isfile(p):
            return False
        imps = parse_imports(p)
        deps[m] = sorted({x for x in imps if is_project_module(x)})
        ext_deps[m] = sorted({x for x in imps if not is_project_module(x)})
        return True

    def close_over(stack):
        while stack:
            m = stack.pop()
            if m in deps:
                continue
            if not is_project_module(m):
                sys.exit("%s is not a project module (%s)" % (m, ",".join(PROJECT_LIBS)))
            if not scan(m):
                sys.exit("missing source for %s: %s" % (m, os.path.join(src, mod_to_rel(m))))
            stack.extend(deps[m])

    if a.target:
        close_over([t.strip() for t in a.target.split(",") if t.strip()])
    else:
        for lib in [l for l in a.libs.split(",") if l]:
            if lib not in PROJECT_LIBS:
                sys.exit("unknown library " + lib)
            if os.path.isfile(os.path.join(src, lib + ".lean")):
                scan(lib)
            for dp, dn, fn in os.walk(os.path.join(src, lib)):
                dn.sort()
                for f in sorted(fn):
                    if f.endswith(".lean"):
                        rel = os.path.relpath(os.path.join(dp, f), src)[:-5]
                        scan(rel.replace(os.sep, "."))
        close_over(sorted({d for m in list(deps) for d in deps[m] if d not in deps}))
    sel = set(deps)
    ext_all = sorted({x for m in sel for x in ext_deps[m]})
    unresolved = [x for x in ext_all
                  if not any(os.path.isfile(os.path.join(r, x.replace(".", "/") + ".olean")) for r in search_roots)]
    if unresolved:
        sys.exit("unresolved non-project imports (in no package root and not in the toolchain): "
                 + ", ".join(unresolved[:20]))

    # topological order (Kahn) with a cycle check; height = longest chain of dependents
    indeg = {m: len(deps[m]) for m in sel}
    rdeps = collections.defaultdict(list)
    for m in sel:
        for d in deps[m]:
            rdeps[d].append(m)
    order, q = [], collections.deque(sorted(m for m in sel if indeg[m] == 0))
    while q:
        m = q.popleft()
        order.append(m)
        for r in sorted(rdeps[m]):
            indeg[r] -= 1
            if indeg[r] == 0:
                q.append(r)
    if len(order) != len(sel):
        sys.exit("import cycle among: " + ", ".join(sorted(m for m in sel if indeg[m] > 0)[:20]))
    height = {}
    for m in reversed(order):
        height[m] = 1 + max((height[r] for r in rdeps[m]), default=0)
    depth = max(height.values(), default=0)

    if a.dry_run:
        print("# selected %d modules, %d distinct non-project imports (all resolved), critical path %d, scan %.1fs"
              % (len(sel), len(ext_all), depth, time.time() - t_scan))
        for m in order:
            print(m)
        return
    for m in order:
        p = os.path.join(src, mod_to_rel(m))
        if not os.path.realpath(p).startswith(src + os.sep):
            # lean resolves the input path and names the module relative to the root (= cwd)
            sys.exit("%s resolves outside the source root %s; use a real copy, not symlinks" % (p, src))

    # source hashes and build keys (a Merkle hash over the import graph)
    src_sha, key = {}, {}
    for m in order:
        src_sha[m] = sha256_file(os.path.join(src, mod_to_rel(m)))
        # setup options without the name: unchanged keys for modules without a MODULE_OPTIONS entry
        opts_key = setup_json("", module_lean_options(m)) + " -j %d" % a.lean_threads
        h = hashlib.sha256(("%s\n%s\n%s\n%s\n" % (m, src_sha[m], githash, opts_key)).encode())
        for d in deps[m]:
            h.update(("%s %s\n" % (d, key[d])).encode())
        key[m] = h.hexdigest()
    scan_s = time.time() - t_scan

    bd = os.path.join(out, ".build")
    for d in ("logs", "done", "setup"):
        os.makedirs(os.path.join(bd, d), exist_ok=True)
    with open(os.path.join(bd, "selection.txt"), "w") as f:
        f.write("#module\tsource_sha256\tproject_imports\n")
        for m in order:
            f.write("%s\t%s\t%s\n" % (m, src_sha[m], ",".join(deps[m])))

    est_rss, expect = {}, {}
    if a.rss_from:
        for r in read_tsv(a.rss_from):
            try:
                if int(r["maxrss_kb"]) > 0:
                    est_rss[r["module"]] = int(r["maxrss_kb"]) / 1048576.0
            except (KeyError, ValueError):
                pass
    if a.expect:
        for r in read_tsv(a.expect):
            if r.get("olean_sha256"):
                expect[r["module"]] = r["olean_sha256"]

    def olean_path(m):
        return os.path.join(out, m.replace(".", "/") + ".olean")

    def is_done(m):
        try:
            with open(os.path.join(bd, "done", m)) as f:
                sha, size, k = f.read().split()[:3]
            return k == key[m] and os.path.getsize(olean_path(m)) == int(size)
        except (OSError, ValueError):
            return False

    cv = threading.Condition()
    done = {m for m in sel if is_done(m)}
    skipped_done = len(done)
    failed, running, results = set(), {}, []
    waiting = {m: sum(1 for d in deps[m] if d not in done) for m in sel if m not in done}
    ready = [(-height[m], m) for m, w in waiting.items() if w == 0]
    heapq.heapify(ready)
    partial_path = os.path.join(bd, "results.partial.tsv")
    cols = ["module", "rc", "errors", "warnings", "sorry_warnings", "wall_s", "maxrss_kb", "user_s", "sys_s",
            "olean_sha256", "olean_bytes", "expected_sha256", "match"]
    partial = open(partial_path, "a")
    if partial.tell() == 0:
        partial.write("#" + "\t".join(cols) + "\n")

    def record(row):            # caller holds cv
        results.append(row)
        partial.write("\t".join(str(x) for x in row) + "\n")
        partial.flush()

    def skip_dependents(m):     # caller holds cv
        stack = list(rdeps[m])
        while stack:
            r = stack.pop()
            if r in failed or r in done:
                continue
            failed.add(r)
            waiting.pop(r, None)
            record((r, -1, 0, 0, 0, 0, 0, 0, 0, "", 0, expect.get(r, ""), "SKIPPED_DEP_FAILED"))
            stack.extend(rdeps[r])

    def run(m):
        rel = m.replace(".", "/")
        o, il = olean_path(m), os.path.join(out, rel + ".ilean")
        os.makedirs(os.path.dirname(o), exist_ok=True)
        for p in (o, il, os.path.join(bd, "done", m)):
            try:
                os.unlink(p)
            except FileNotFoundError:
                pass
        sp = os.path.join(bd, "setup", m + ".setup.json")
        with open(sp, "w") as f:
            f.write(setup_json(m))
        cmd = [a.lean, rel + ".lean", "-o", o, "-i", il, "--setup", sp, "--json", "-j", str(a.lean_threads)]
        logb = os.path.join(bd, "logs", m)
        t0 = time.time()
        rc, ru = -1, None
        try:
            with open(logb + ".jsonl", "wb") as fo, open(logb + ".err", "wb") as fe:
                p = subprocess.Popen(cmd, cwd=src, env=dict(os.environ, LEAN_PATH=lean_path),
                                     stdout=fo, stderr=fe, stdin=subprocess.DEVNULL)
                _, status, ru = os.wait4(p.pid, 0)
                p.returncode = rc = os.waitstatus_to_exitcode(status)
        except OSError as e:
            with open(logb + ".err", "a") as fe:
                fe.write("build_plain: %s\n" % e)
        wall = time.time() - t0
        errs = warns = sorry = 0
        with open(logb + ".jsonl", errors="replace") as f:
            for line in f:
                try:
                    msg = json.loads(line)
                except ValueError:
                    continue
                sev = msg.get("severity")
                if sev == "error":
                    errs += 1
                elif sev == "warning":
                    warns += 1
                    if "declaration uses 'sorry'" in str(msg.get("data", "")):
                        sorry += 1
        osha = sha256_file(o) if rc == 0 and os.path.exists(o) else ""
        ok = rc == 0 and errs == 0 and bool(osha)
        osize = os.path.getsize(o) if osha else 0
        if ok:
            with open(os.path.join(bd, "done", m), "w") as f:
                f.write("%s %d %s\n" % (osha, osize, key[m]))
        exp = expect.get(m, "")
        match = ("IDENTICAL" if osha == exp else "DIFFERENT") if (exp and osha) else ""
        rss = ru.ru_maxrss if ru else 0
        row = (m, rc, errs, warns, sorry, round(wall, 1), rss, round(ru.ru_utime, 1) if ru else 0,
               round(ru.ru_stime, 1) if ru else 0, osha, osize, exp, match)
        with cv:
            record(row)
            running.pop(m, None)
            if ok:
                done.add(m)
                for r in rdeps[m]:
                    if r in waiting:
                        waiting[r] -= 1
                        if waiting[r] == 0:
                            heapq.heappush(ready, (-height[r], r))
            else:
                failed.add(m)
                skip_dependents(m)
            nd, nf = len(done), len(failed)
            cv.notify_all()
        why = ""
        if not ok:
            try:
                with open(logb + ".err", errors="replace") as f:
                    why = " | " + f.read(300).strip().replace("\n", " ")
            except OSError:
                pass
        print("%s %s rc=%d errors=%d warnings=%d %.1fs rss_kb=%d [done %d/%d, failed %d] %s%s" % (
            "OK  " if ok else "FAIL", m, rc, errs, warns, wall, rss, nd, len(sel), nf, match, why), flush=True)

    t_start = time.time()
    jobs_file = os.path.join(bd, "jobs")

    def jobs_now():             # the job limit can be changed while running: echo N > OUT/.build/jobs
        try:
            with open(jobs_file) as f:
                return max(1, int(f.read().strip()))
        except (OSError, ValueError):
            return a.jobs

    print("build_plain: %d selected (%d already done), critical path %d, jobs=%d mem_gb=%.0f min_free_gb=%.0f\n"
          "  lean=%s\n  LEAN_PATH=%s" % (len(sel), skipped_done, depth, a.jobs, a.mem_gb, a.min_free_gb,
                                          version, lean_path), flush=True)
    with cv:
        while True:
            while ready and ready[0][1] not in waiting:      # skipped meanwhile
                heapq.heappop(ready)
            if not ready and not running:
                break
            started = False
            if ready and len(running) < jobs_now():
                m = ready[0][1]
                need = est_rss.get(m, a.default_rss_gb)
                used = sum(est_rss.get(x, a.default_rss_gb) for x in running)
                if not running or (used + need <= a.mem_gb and mem_available_gb() - need >= a.min_free_gb):
                    heapq.heappop(ready)
                    waiting.pop(m, None)
                    running[m] = time.time()
                    threading.Thread(target=run, args=(m,), daemon=True).start()
                    started = True
            if not started:
                cv.wait(timeout=2.0)
    partial.close()
    wall_total = time.time() - t_start
    never = sorted(m for m in sel if m not in done and m not in failed)   # cannot happen unless a bug
    for m in never:
        failed.add(m)

    with open(os.path.join(bd, "results.tsv"), "w") as f:
        f.write("#" + "\t".join(cols) + "\n")
        for r in sorted(results):
            f.write("\t".join(str(x) for x in r) + "\n")
    built = [r for r in results if r[1] == 0 and r[2] == 0 and r[9]]
    top = max(results, key=lambda r: r[6], default=None)
    cnt = collections.Counter(r[12] for r in results if r[12])
    summ = dict(
        selected=len(sel), built=len(built), skipped_already_done=skipped_done, n_failed=len(failed),
        failed=sorted(failed)[:50], never_started=never[:50],
        errors=sum(r[2] for r in results), warnings=sum(r[3] for r in results),
        sorry_warnings=sum(r[4] for r in results), matches=dict(cnt),
        wall_s=round(wall_total, 1), scan_s=round(scan_s, 1),
        sum_lean_wall_s=round(sum(r[5] for r in results), 1),
        sum_cpu_s=round(sum(r[7] + r[8] for r in results), 1),
        max_rss_kb=top[6] if top else 0, max_rss_module=top[0] if top else "",
        critical_path=depth, jobs=a.jobs, mem_gb=a.mem_gb, min_free_gb=a.min_free_gb,
        lean=version, lean_githash=githash, setup_example=setup_json("<Module>"), lean_path=lean_path, src=src,
        target=a.target, libs="" if a.target else a.libs,
        finished_utc=time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()))
    with open(os.path.join(bd, "summary.json"), "w") as f:
        json.dump(summ, f, indent=1)
    print(json.dumps(summ, indent=1))
    sys.exit(0 if not failed else 1)


if __name__ == "__main__":
    main()
