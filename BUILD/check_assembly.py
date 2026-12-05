#!/usr/bin/env python3
# Copyright 2026 Google LLC
# Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
"""check_assembly.py - check that the backbone's 29 slab hypotheses are exactly the 29 middle-slab theorems.

YuQ9.all13Headlines_of_remaining_slabs (YuQ9/GateCheckBackbone.lean) derives all 13 headline theorems from 29
hypotheses h03 .. h31 : SlabStrict a_k b_k. Each is discharged by YuQ9.Interior.slabNN_strict_uncond
(YuQ9/Interior/SlabNNUncond.lean). This script checks, by parsing the sources, that

  1. the hypotheses are named h03 .. h31, in order, and slabNN_strict_uncond exists for NN = 03 .. 31;
  2. for every NN, the type of hNN and the statement of slabNN_strict_uncond are the same text
     (`SlabStrict (p / q) (r / s)`, compared after normalising whitespace);
  3. the intervals chain: b_k = a_{k+1}, from a_03 = 2/5 to b_31 = 389/500 (the middle part of the interior
     range; the outer slabs are proved inside the backbone);
  4. `SlabStrict` names the same constant in both files: GateCheckBackbone.lean is in `namespace YuQ9` with
     `open YuQ9.Spec YuQ9.Interior`, the slab files are in `namespace YuQ9.Interior`, and the only declaration
     called SlabStrict in the backbone closure (the sources it imports) is YuQ9.Interior.SlabStrict.

Optional Lean-level check (--lean-check): compiles final/CheckAssembly.lean against a built backbone closure
(OUT) and compares the elaborated hypothesis types it prints (pp.fullNames) with the fully qualified statements
from step 2 and with the `#check @YuQ9.Interior.slabNN_strict_uncond : ...` lines of the archived receipts
(final/receipts/*.log; recorded for 26 of the 29 slabs).

usage:
  check_assembly.py [--sources SRC] [--json OUT.json]
                    [--lean-check --out OUT --packages PKGDIR [--lean LEAN]]
Exit status 0 iff every check passes.
"""
import argparse
import glob
import json
import os
import re
import subprocess
import sys
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
KIT = os.path.dirname(HERE)
sys.path.insert(0, HERE)
import build_plain  # noqa: E402  (header parser and package-root resolution)

SLABS = ["%02d" % k for k in range(3, 32)]
TYPE_RE = re.compile(r"^SlabStrict \((\d+) / (\d+)\) \((\d+) / (\d+)\)$")


def strip_comments(s):
    """Remove -- line comments and nested /- -/ block comments (keeps string-free Lean text intact)."""
    out, i, n = [], 0, len(s)
    while i < n:
        if s.startswith("--", i):
            j = s.find("\n", i)
            i = n if j < 0 else j
        elif s.startswith("/-", i):
            depth, i = 1, i + 2
            while depth and i < n:
                if s.startswith("/-", i):
                    depth, i = depth + 1, i + 2
                elif s.startswith("-/", i):
                    depth, i = depth - 1, i + 2
                else:
                    i += 1
            out.append(" ")
        else:
            out.append(s[i])
            i += 1
    return "".join(out)


def norm(t):
    return " ".join(t.split())


def parse_binders(text, start):
    """Parse explicit binders `(x y : T)` after position start; stop at the top-level ':' of the conclusion.
    Returns ([(name, type)], position after the conclusion colon)."""
    i, n, res = start, len(text), []
    while i < n:
        while i < n and text[i].isspace():
            i += 1
        if i < n and text[i] in "({[\u2983":
            close = {"(": ")", "{": "}", "[": "]", "\u2983": "\u2984"}[text[i]]
            depth, j = 0, i
            while j < n:
                if text[j] in "({[\u2983":
                    depth += 1
                elif text[j] in ")}]\u2984":
                    depth -= 1
                    if depth == 0:
                        break
                j += 1
            inner = text[i + 1:j]
            d, k = 0, 0
            while k < len(inner):                       # first top-level ':'
                if inner[k] in "({[":
                    d += 1
                elif inner[k] in ")}]":
                    d -= 1
                elif inner[k] == ":" and d == 0 and not inner.startswith(":=", k):
                    break
                k += 1
            names, typ = inner[:k].split(), inner[k + 1:]
            if text[i] == "(":
                for nm in names:
                    res.append((nm, norm(typ)))
            i = j + 1
        elif i < n and text[i] == ":":
            return res, i + 1
        else:
            raise ValueError("unexpected text in binder list: %r" % text[i:i + 40])
    raise ValueError("no conclusion found")


def source_checks(src):
    problems, info = [], {}
    gcb = os.path.join(src, "YuQ9", "GateCheckBackbone.lean")
    text = strip_comments(open(gcb, encoding="utf-8").read())
    m = re.search(r"\btheorem\s+all13Headlines_of_remaining_slabs\b", text)
    if not m:
        return ["theorem all13Headlines_of_remaining_slabs not found in " + gcb], info
    binders, _ = parse_binders(text, m.end())
    names = [b[0] for b in binders]
    want = ["h" + k for k in SLABS]
    if names != want:
        problems.append("hypothesis names %s != h03..h31" % names)
    hyp = dict(binders)
    # namespace / open context of the backbone theorem
    pre = text[:m.start()]
    ns = re.findall(r"^\s*namespace\s+(\S+)", pre, re.M)
    ends = re.findall(r"^\s*end\s+(\S+)", pre, re.M)
    opens = re.findall(r"^\s*open\s+([^\n]+)", pre, re.M)
    info["backbone_context"] = dict(namespaces=ns, ends=ends, opens=[o.strip() for o in opens])
    slab_types, rows = {}, []
    for k in SLABS:
        p = os.path.join(src, "YuQ9", "Interior", "Slab%sUncond.lean" % k)
        if not os.path.isfile(p):
            problems.append("missing " + p)
            continue
        t = strip_comments(open(p, encoding="utf-8").read())
        mm = re.search(r"\btheorem\s+slab%s_strict_uncond\s*:(.*?):=" % k, t, re.S)
        if not mm:
            problems.append("theorem slab%s_strict_uncond not found in %s" % (k, p))
            continue
        slab_types[k] = norm(mm.group(1))
        sns = re.findall(r"^\s*namespace\s+(\S+)", t[:mm.start()], re.M)
        if sns != ["YuQ9.Interior"]:
            problems.append("Slab%sUncond.lean: theorem not (only) in namespace YuQ9.Interior: %s" % (k, sns))
        h = hyp.get("h" + k)
        same = h == slab_types[k]
        if not same:
            problems.append("h%s : %s  !=  slab%s_strict_uncond : %s" % (k, h, k, slab_types[k]))
        rows.append(dict(slab=k, hypothesis=h, theorem=slab_types[k], identical=same))
    # interval chain
    iv = []
    for r in rows:
        mt = TYPE_RE.match(r["theorem"] or "")
        if not mt:
            problems.append("slab%s statement is not of the form SlabStrict (p / q) (r / s): %s" % (r["slab"], r["theorem"]))
            continue
        a = Fraction(int(mt.group(1)), int(mt.group(2)))
        b = Fraction(int(mt.group(3)), int(mt.group(4)))
        r["a"], r["b"] = str(a), str(b)
        if not a < b:
            problems.append("slab%s: empty interval [%s, %s]" % (r["slab"], a, b))
        iv.append((r["slab"], a, b))
    for (k1, a1, b1), (k2, a2, b2) in zip(iv, iv[1:]):
        if b1 != a2:
            problems.append("gap/overlap between slab%s (b=%s) and slab%s (a=%s)" % (k1, b1, k2, a2))
    if iv and (iv[0][1] != Fraction(2, 5) or iv[-1][2] != Fraction(389, 500)):
        problems.append("chain does not run from 2/5 to 389/500: [%s, %s]" % (iv[0][1], iv[-1][2]))
    # which declarations called SlabStrict exist in the backbone closure?
    deps, stack, seen = {}, ["YuQ9.GateCheckBackbone"], set()
    while stack:
        mod = stack.pop()
        if mod in seen or not build_plain.is_project_module(mod):
            continue
        seen.add(mod)
        pth = os.path.join(src, build_plain.mod_to_rel(mod))
        if os.path.isfile(pth):
            stack.extend(build_plain.parse_imports(pth))
    decl_re = re.compile(r"^\s*(?:@\[[^\]]*\]\s*)?(?:noncomputable\s+|private\s+|protected\s+)*"
                         r"(?:def|abbrev|structure|inductive|class|theorem|lemma|opaque|axiom|instance)\s+"
                         r"(\S*SlabStrict)\b", re.M)
    found = []
    for mod in sorted(seen):
        pth = os.path.join(src, build_plain.mod_to_rel(mod))
        if not os.path.isfile(pth):
            continue
        with open(pth, encoding="utf-8", errors="replace") as f:
            body = f.read()
        if "SlabStrict" not in body:
            continue
        body = strip_comments(body)
        for md in decl_re.finditer(body):
            nss = []
            for mn in re.finditer(r"^\s*(namespace|end)\s+(\S+)", body[:md.start()], re.M):
                if mn.group(1) == "namespace":
                    nss.append(mn.group(2))
                elif nss and nss[-1] == mn.group(2):
                    nss.pop()
            full = ".".join(nss + [md.group(1)]) if not md.group(1).startswith("_root_.") else md.group(1)[7:]
            found.append(dict(module=mod, decl=full))
    info["slabstrict_declarations"] = found
    info["backbone_closure_modules"] = len(seen)
    if [d["decl"] for d in found] != ["YuQ9.Interior.SlabStrict"]:
        problems.append("expected exactly one declaration YuQ9.Interior.SlabStrict in the backbone closure, found %s"
                        % [d["decl"] for d in found])
    if "YuQ9" not in ns or not any("YuQ9.Interior" in o.split() for o in opens):
        problems.append("unexpected context of the backbone theorem: %s" % info["backbone_context"])
    info["slabs"] = rows
    return problems, info


def receipt_check_lines():
    out = {}
    for p in sorted(glob.glob(os.path.join(KIT, "final", "receipts", "*.log"))):
        for ln in open(p, encoding="utf-8", errors="replace"):
            ln = ln.rstrip("\r\n")
            m = re.match(r"^@YuQ9\.Interior\.slab(\d\d)_strict_uncond : (.*)$", ln)
            if m:
                out.setdefault(m.group(1), set()).add(m.group(2))
    return out


def lean_check(a, rows):
    problems, info = [], {}
    drv = os.path.join(KIT, "final", "CheckAssembly.lean")
    roots = build_plain.resolve_package_roots(a.packages)
    env = dict(os.environ, LEAN_PATH=":".join([os.path.realpath(a.out)] + roots))
    with open(drv, "rb") as f:
        p = subprocess.run([a.lean, "-j", "4", "--stdin"], stdin=f, capture_output=True, env=env, cwd=KIT)
    outtxt = p.stdout.decode("utf-8", "replace") + p.stderr.decode("utf-8", "replace")
    info["lean_rc"] = p.returncode
    info["lean_output"] = outtxt.splitlines()[:80]
    if p.returncode != 0:
        problems.append("lean exited with %d" % p.returncode)
    hyps = {}
    for ln in outtxt.splitlines():
        m = re.match(r"^ASSEMBLY_HYP h(\d\d) : (.*)$", ln)
        if m:
            hyps[m.group(1)] = norm(m.group(2))
    info["elaborated"] = hyps
    if sorted(hyps) != SLABS:
        problems.append("Lean printed hypotheses %s, expected h03..h31" % sorted(hyps))
    rec = receipt_check_lines()
    cmp_rows = []
    for r in rows:
        k = r["slab"]
        qual = "YuQ9.Interior." + r["theorem"] if r["theorem"] else None
        got = hyps.get(k)
        rc = sorted(rec.get(k, []))
        ok_src = got == qual
        ok_rec = (not rc) or (rc == [got])
        if not ok_src:
            problems.append("h%s elaborates to %r, source statement of slab%s_strict_uncond is %r" % (k, got, k, qual))
        if not ok_rec:
            problems.append("h%s elaborates to %r, archived #check of slab%s_strict_uncond printed %r" % (k, got, k, rc))
        cmp_rows.append(dict(slab=k, elaborated=got, source=qual, receipt=rc[0] if rc else None,
                             matches_source=ok_src, matches_receipt=(rc == [got]) if rc else None))
    info["comparison"] = cmp_rows
    info["receipt_slabs"] = sorted(rec)
    return problems, info


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--sources", default=KIT)
    ap.add_argument("--json", default="")
    ap.add_argument("--lean-check", action="store_true")
    ap.add_argument("--out", default="")
    ap.add_argument("--packages", default="")
    ap.add_argument("--lean", default="lean")
    a = ap.parse_args()
    problems, info = source_checks(os.path.realpath(a.sources))
    res = dict(source_check=dict(ok=not problems, problems=list(problems), **info))
    if a.lean_check:
        if not (a.out and a.packages):
            sys.exit("--lean-check needs --out and --packages")
        lp, linfo = lean_check(a, info.get("slabs", []))
        res["lean_check"] = dict(ok=not lp, problems=lp, **linfo)
        problems += lp
    res["ok"] = not problems
    txt = json.dumps(res, indent=1)
    if a.json:
        with open(a.json, "w") as f:
            f.write(txt + "\n")
    n_ident = sum(1 for r in info.get("slabs", []) if r["identical"])
    print("source check: %d/29 hypotheses identical to the slab statements; chain %s; SlabStrict declarations: %s"
          % (n_ident, "ok" if not any("gap" in p or "chain" in p for p in problems) else "BROKEN",
             [d["decl"] for d in info.get("slabstrict_declarations", [])]))
    if a.lean_check:
        c = res["lean_check"].get("comparison", [])
        print("lean check: %d/29 elaborated hypothesis types equal the source statements; %d/%d equal the archived "
              "#check lines" % (sum(1 for r in c if r["matches_source"]), sum(1 for r in c if r["matches_receipt"]),
                                sum(1 for r in c if r["receipt"])))
    for p in problems:
        print("PROBLEM: " + p)
    print("ASSEMBLY_CHECK: %s" % ("OK" if not problems else "FAIL"))
    sys.exit(0 if not problems else 1)


if __name__ == "__main__":
    main()
