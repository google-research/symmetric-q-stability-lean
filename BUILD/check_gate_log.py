#!/usr/bin/env python3
# Copyright 2026 Google LLC
# Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
"""check_gate_log.py - check the plain-text Lean output of a YuQ9 trust-gate run.

Works on fresh runs of BUILD/run_gate.sh and on the archived receipts in final/receipts/.

    check_gate_log.py LOG [--component NAME] [--expected final/EXPECTED_GATE_LINES.tsv] [--rc RC]
                          [--json OUT.json]

A log passes iff
  1. the Lean exit code (--rc, when given) is 0;
  2. it has no Lean error message (`<file>:<line>:<col>: error`), no `YUQ9_GATE: FAIL`, no `YUQ9_GATE: ERROR`
     finding and no `YUQ9_GATE_TEST: FAIL`;
  3. it has at least one `YUQ9_GATE:` summary line of scope `decls:` and one of scope `modules:`, and every summary
     line says OK with axioms a subset of [Classical.choice,Quot.sound,propext], errors=0 and warnings=0;
  4. every `#print axioms` line names only propext / Classical.choice / Quot.sound, and every crosscheck line
     (`YUQ9_GATE_TEST: ... crosscheck`) says PASS;
  5. --expected requires --component and exactly one decls and one modules row for that component.
     For each expected line of the component with exact=yes, the log has a
     byte-identical summary line of the same scope kind (exact=no lines, from archived runs with different roots,
     are reported side by side but only items 2-4 are required).
Prints a JSON summary; exit status 0 iff the log passes.
"""
import argparse
import json
import re
import sys

ALLOWED = {"Classical.choice", "Quot.sound", "propext"}
SUMMARY = re.compile(r"^YUQ9_GATE: (?P<status>\S+) module=(?P<module>\S+) scope=(?P<scope>\S+) roots=(?P<roots>\d+) "
                     r"n=(?P<n>\d+) project=(?P<project>\d+) library=(?P<library>\d+) axioms=\[(?P<axioms>[^\]]*)\] "
                     r"errors=(?P<errors>\d+) warnings=(?P<warnings>\d+)$")
AXIOMS = re.compile(r"^'(?P<decl>[^']+)' depends on axioms: \[(?P<axioms>[^\]]*)\]$")
NOAXIOMS = re.compile(r"^'(?P<decl>[^']+)' does not depend on any axioms$")
LEAN_ERROR = re.compile(r"^(\S+:\d+:\d+: error|error:)")


def read_lines(path):
    with open(path, "rb") as f:
        data = f.read()
    return [ln.decode("utf-8", errors="replace").rstrip("\r") for ln in data.split(b"\n")]


def read_expected(path, component):
    if not component:
        raise ValueError("--expected requires --component")
    rows = []
    hdr = None
    with open(path, encoding="utf-8") as f:
        for line in f:
            line = line.rstrip("\n")
            if not line:
                continue
            if line.startswith("#"):
                if hdr is None:
                    hdr = line[1:].split("\t")
                continue
            if not hdr or "component" not in hdr:
                raise ValueError("missing expected table header")
            r = dict(zip(hdr, line.split("\t", len(hdr) - 1)))
            if r["component"] == component:
                if (not r.get("line") or not r.get("receipt") or
                        r.get("exact") not in ("yes", "no") or not r.get("scope")):
                    raise ValueError("invalid expected row for component %s" % component)
                rows.append(r)
    if sorted(r["scope"] for r in rows) != ["decls", "modules"]:
        raise ValueError("expected one decls and one modules row for component %s" % component)
    return rows


def check(lines, rc=None, expected=()):
    problems = []
    summaries, findings, tests, axioms_lines, checks, lean_errors = [], [], [], [], [], []
    for ln in lines:
        if ln.startswith("YUQ9_GATE: "):
            m = SUMMARY.match(ln)
            if m:
                d = m.groupdict()
                d["line"] = ln
                d["scope_kind"] = d["scope"].split(":", 1)[0]
                summaries.append(d)
            elif ln.startswith("YUQ9_GATE: ERROR") or ln.startswith("YUQ9_GATE: WARN"):
                findings.append(ln)
            elif ln.startswith("YUQ9_GATE: FAIL"):
                problems.append("gate failure: " + ln[:300])
            else:
                problems.append("unparsed YUQ9_GATE line: " + ln[:300])
        elif ln.startswith("YUQ9_GATE_TEST: "):
            tests.append(ln)
        elif AXIOMS.match(ln) or NOAXIOMS.match(ln):
            axioms_lines.append(ln)
        elif ln.startswith("@"):
            checks.append(ln)
        if LEAN_ERROR.match(ln):
            lean_errors.append(ln[:300])
    if rc is not None and rc != 0:
        problems.append("lean exit code %d" % rc)
    if lean_errors:
        problems.append("%d Lean error message(s), first: %s" % (len(lean_errors), lean_errors[0]))
    for f in findings:
        if f.startswith("YUQ9_GATE: ERROR"):
            problems.append("gate finding: " + f[:300])
    kinds = {s["scope_kind"] for s in summaries}
    for k in ("decls", "modules"):
        if k not in kinds:
            problems.append("no YUQ9_GATE summary line of scope %s:" % k)
    for s in summaries:
        ax = {x for x in s["axioms"].split(",") if x}
        if s["status"] != "OK" or not ax <= ALLOWED or s["errors"] != "0" or s["warnings"] != "0":
            problems.append("summary not clean: " + s["line"][:300])
    for t in tests:
        if not t.startswith("YUQ9_GATE_TEST: PASS"):
            problems.append("test failed: " + t[:300])
    for a in axioms_lines:
        m = AXIOMS.match(a)
        if m:
            ax = {x.strip() for x in m.group("axioms").split(",") if x.strip()}
            if not ax <= ALLOWED:
                problems.append("forbidden axioms: " + a[:300])
    comparisons = []
    for e in expected:
        got = [s["line"] for s in summaries if s["scope_kind"] == e["scope"]]
        same = e["line"] in got
        comparisons.append(dict(scope=e["scope"], exact=e["exact"], receipt=e["receipt"], identical=same,
                                expected=e["line"], got=got))
        if e["exact"] == "yes" and not same:
            problems.append("summary line (%s) differs from the archived receipt %s" % (e["scope"], e["receipt"]))
    return dict(
        ok=not problems, problems=problems,
        summaries=[{k: s[k] for k in ("status", "module", "scope", "roots", "n", "project", "library", "axioms",
                                      "errors", "warnings")} for s in summaries],
        crosscheck=[t for t in tests if "crosscheck" in t], n_print_axioms=len(axioms_lines),
        print_axioms=axioms_lines, check_lines=checks, findings=findings[:50], lean_errors=lean_errors[:20],
        comparisons=comparisons)


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("log")
    ap.add_argument("--component", default="")
    ap.add_argument("--expected", default="")
    ap.add_argument("--rc", type=int, default=None)
    ap.add_argument("--json", default="")
    a = ap.parse_args()
    lines = read_lines(a.log)
    try:
        expected = read_expected(a.expected, a.component) if a.expected else []
    except ValueError as exc:
        res = check(lines, a.rc)
        res["problems"].append(str(exc))
        res["ok"] = False
    else:
        res = check(lines, a.rc, expected)
    res = dict(log=a.log, component=a.component, rc=a.rc, **res)
    txt = json.dumps(res, indent=1)
    if a.json:
        with open(a.json, "w") as f:
            f.write(txt + "\n")
    print(txt)
    sys.exit(0 if res["ok"] else 1)


if __name__ == "__main__":
    main()
