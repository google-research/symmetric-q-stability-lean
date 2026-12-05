#!/usr/bin/env python3
# Copyright 2026 Google LLC
# Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
"""Convert raw exported C2/C4 preorder strings (in scratch/raw_certs/) into
chunked algebraic tree certificates (C2Tree/C2Cover and C4Tree/C4Cover) with
at most MAX_CHUNK_LEAVES leaves per `decide +kernel` theorem and at most
MAX_FILE_LEAVES leaves per `.lean` shard file, eliminating deep recursion and
enabling full multi-core compilation."""

import glob
import os
import re
import shutil
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from ball96_sim import B, ZERO, ONE, TWO, HALF, ofRat, ofInt, b_sub, b_midPt
import eval_sim as es

RAW_DIR = "scratch/raw_certs"
DATA_DIR = "YuHalf/Cert/Data"

C2_MAX_CHUNK = 128
C2_MAX_FILE_LEAVES = 1500

C4_MAX_CHUNK = 96
C4_MAX_FILE_LEAVES = 900


def b_lean(b: B) -> str:
    ok_s = "true" if b.ok else "false"
    return f"⟨{b.M}, {b.R}, {ok_s}⟩"


def write_if_changed(path: str, text: str) -> None:
    if os.path.exists(path) and open(path).read() == text:
        return
    open(path, "w").write(text)


# ===========================================================================
# C2 Parser & Chunker
# ===========================================================================
class C2Node:
    __slots__ = ("kind", "tag", "l", "r", "leaves")
    def __init__(self, kind: str, tag: int = 0, l=None, r=None):
        self.kind = kind
        self.tag = tag
        self.l = l
        self.r = r
        self.leaves = 1 if kind == "lf" else (l.leaves + r.leaves)


def parse_c2(s: str) -> C2Node:
    idx = 0
    n = len(s)
    sys.setrecursionlimit(max(50000, n * 2 + 1000))
    def rec() -> C2Node:
        nonlocal idx
        ch = s[idx]
        idx += 1
        if ch in ("X", "Y", "Z"):
            l = rec()
            r = rec()
            return C2Node(ch, 0, l, r)
        return C2Node("lf", int(ch))
    root = rec()
    assert idx == n, f"Unconsumed C2 chars: {idx} != {n}"
    return root


def emit_c2_tree_expr(node: C2Node) -> str:
    if node.kind == "lf":
        return f"(.lf {node.tag})"
    fn = {"X": ".spX", "Y": ".spY", "Z": ".spZ"}[node.kind]
    return f"({fn} {emit_c2_tree_expr(node.l)} {emit_c2_tree_expr(node.r)})"


def chunk_c2(node: C2Node, fn_name: str, box: tuple, chunks: list, pfx: str) -> str:
    a0, b0, a1, b1, a2, b2 = box
    if node.leaves <= C2_MAX_CHUNK:
        cid = len(chunks)
        th_name = f"{pfx}_{cid}"
        tree_s = emit_c2_tree_expr(node)
        box_s = " ".join(b_lean(x) for x in box)
        decl = (
            f"theorem {th_name} :\n"
            f"    evalC2Tree {fn_name} {box_s}\n"
            f"      {tree_s} = true := by\n"
            f"  decide +kernel\n"
        )
        chunks.append((node.leaves, fn_name, decl))
        return f"(C2Cover.tree _ {th_name})"
    if node.kind == "X":
        m0 = b_midPt(a0, b0)
        pL = chunk_c2(node.l, fn_name, (a0, m0, a1, b1, a2, b2), chunks, pfx)
        pR = chunk_c2(node.r, fn_name, (m0, b0, a1, b1, a2, b2), chunks, pfx)
        return f"(C2Cover.spX {pL} {pR})"
    if node.kind == "Y":
        m1 = b_midPt(a1, b1)
        pL = chunk_c2(node.l, fn_name, (a0, b0, a1, m1, a2, b2), chunks, pfx)
        pR = chunk_c2(node.r, fn_name, (a0, b0, m1, b1, a2, b2), chunks, pfx)
        return f"(C2Cover.spY {pL} {pR})"
    assert node.kind == "Z"
    m2 = b_midPt(a2, b2)
    pL = chunk_c2(node.l, fn_name, (a0, b0, a1, b1, a2, m2), chunks, pfx)
    pR = chunk_c2(node.r, fn_name, (a0, b0, a1, b1, m2, b2), chunks, pfx)
    return f"(C2Cover.spZ {pL} {pR})"


# ===========================================================================
# C4 Parser & Chunker
# ===========================================================================
class C4Node:
    __slots__ = ("kind", "u1", "u2", "l", "r", "leaves")
    def __init__(self, kind: str, u1: int = 0, u2: int = 0, l=None, r=None):
        self.kind = kind
        self.u1 = u1
        self.u2 = u2
        self.l = l
        self.r = r
        self.leaves = 1 if kind == "lf" else (l.leaves + r.leaves)


def parse_c4(s: str) -> C4Node:
    idx = 0
    n = len(s)
    sys.setrecursionlimit(max(50000, n // 4 + 1000))
    def rec() -> C4Node:
        nonlocal idx
        ch = s[idx]
        idx += 1
        if ch in ("C", "T"):
            l = rec()
            r = rec()
            return C4Node(ch, 0, 0, l, r)
        assert ch == "L", f"Unexpected C4 char {ch} at {idx}"
        u1 = int(s[idx:idx+8], 16)
        u2 = int(s[idx+8:idx+16], 16)
        idx += 16
        return C4Node("lf", u1, u2)
    root = rec()
    assert idx == n, f"Unconsumed C4 chars: {idx} != {n}"
    return root


def emit_c4_tree_expr(node: C4Node) -> str:
    if node.kind == "lf":
        return f"(.lf {node.u1} {node.u2})"
    fn = ".spC" if node.kind == "C" else ".spT"
    return f"({fn} {emit_c4_tree_expr(node.l)} {emit_c4_tree_expr(node.r)})"


def chunk_c4(node: C4Node, fn_name: str, box: tuple, chunks: list, pfx: str) -> str:
    cA, cB, thA, thB = box
    if node.leaves <= C4_MAX_CHUNK:
        cid = len(chunks)
        th_name = f"{pfx}_{cid}"
        tree_s = emit_c4_tree_expr(node)
        box_s = " ".join(b_lean(x) for x in box)
        decl = (
            f"theorem {th_name} :\n"
            f"    evalC4Tree {fn_name} {box_s}\n"
            f"      {tree_s} = true := by\n"
            f"  decide +kernel\n"
        )
        chunks.append((node.leaves, fn_name, decl))
        return f"(C4Cover.tree _ {th_name})"
    if node.kind == "C":
        cM = b_midPt(cA, cB)
        pL = chunk_c4(node.l, fn_name, (cA, cM, thA, thB), chunks, pfx)
        pR = chunk_c4(node.r, fn_name, (cM, cB, thA, thB), chunks, pfx)
        return f"(C4Cover.spC {pL} {pR})"
    assert node.kind == "T"
    thM = b_midPt(thA, thB)
    pL = chunk_c4(node.l, fn_name, (cA, cB, thA, thM), chunks, pfx)
    pR = chunk_c4(node.r, fn_name, (cA, cB, thM, thB), chunks, pfx)
    return f"(C4Cover.spT {pL} {pR})"


# ===========================================================================
# Band Metadata Extractor & Rewriter
# ===========================================================================
BAND_ORDER = [
    "B0a", "B0b", "B0c", "B0d", "B1a", "B1b", "B2a", "B2b",
    "B3", "B4", "B5", "B6", "B7", "B8", "B9", "B10", "B11", "B12", "B13"
]


def parse_band_spec(txt: str):
    def get_pair(field):
        m = re.search(rf"{field}\s*:=\s*⟨(\d+),\s*(\d+)⟩", txt)
        return int(m.group(1)), int(m.group(2))
    name = re.search(r'name\s*:=\s*"([^"]+)"', txt).group(1)
    return {
        "name": name,
        "dLo": get_pair("dLo"),
        "dHi": get_pair("dHi"),
        "al": get_pair("al"),
        "mu": get_pair("mu"),
        "lam": get_pair("lam"),
    }


def band_spec_lean(var_name: str, bs: dict) -> str:
    return (
        f"def {var_name} : BandSpec :=\n"
        f'  {{ name := "{bs["name"]}"\n'
        f'    dLo  := ⟨{bs["dLo"][0]}, {bs["dLo"][1]}⟩\n'
        f'    dHi  := ⟨{bs["dHi"][0]}, {bs["dHi"][1]}⟩\n'
        f'    al   := ⟨{bs["al"][0]}, {bs["al"][1]}⟩\n'
        f'    mu   := ⟨{bs["mu"][0]}, {bs["mu"][1]}⟩\n'
        f'    lam  := ⟨{bs["lam"][0]}, {bs["lam"][1]}⟩ }}\n'
    )


def process_c2_band(bname: str):
    raw_path = os.path.join(RAW_DIR, f"C2_{bname}.lean")
    txt = open(raw_path).read()
    bs = parse_band_spec(txt)
    fields = {}
    for m in re.finditer(r'(\w+)\s*:=\s*"([XYZ0123]*)"', txt):
        fields[m.group(1)] = m.group(2)

    dLo0 = ofRat(*bs["dLo"]).lowerBall()
    dHi0 = ofRat(*bs["dHi"]).upperBall()
    is_smooth = (bs["dLo"][0] * 1000 >= 5 * bs["dLo"][1])

    delta0 = ofRat(1, 256)
    t1Corner = ofRat(1, 16)
    delta1 = ofRat(1, 256)
    pQuad = ofRat(63, 64)
    tQuad = ofRat(1, 8)
    pMid = HALF
    pTop = b_sub(ONE, delta1)

    bvar = f"bandC2_{bname}"
    fn_defs_str = (
        f"abbrev fn2_{bname} := checkReg2Leaf {bvar}.al.toB {bvar}.mu.toB {bvar}.lam.toB\n"
        f"  (B.add B.one (B.mul B.two (B.sqrt (B.mul {bvar}.al.toB (B.sub B.one {bvar}.al.toB)))))\n"
        + (
            f"abbrev fn3a_{bname} := checkReg3aSmoothLeaf {bvar}.al.toB {bvar}.mu.toB {bvar}.lam.toB\n"
            if is_smooth else
            f"abbrev fn3a_{bname} := checkReg3aQuadLeaf {bvar}.al.toB {bvar}.mu.toB {bvar}.lam.toB\n"
            f"abbrev fn3b_{bname} := fun p0a p0b va vb (_ _ : B) tag =>\n"
            f"  checkReg3bQuadLeaf {bvar}.al.toB {bvar}.mu.toB p0a p0b va vb {bvar}.dLo.toB.lowerBall {bvar}.dHi.toB.upperBall tag\n"
        )
        + f"abbrev fn3c_{bname} := checkReg3cLeaf {bvar}.al.toB {bvar}.mu.toB {bvar}.lam.toB\n"
        + f"abbrev fn4a_{bname} := checkReg4aLeaf {bvar}.al.toB {bvar}.mu.toB\n"
        + f"abbrev fn4b_{bname} := checkReg4bLeaf {bvar}.al.toB {bvar}.mu.toB {bvar}.lam.toB\n"
    )

    chunks = []
    pfx = f"c2_{bname}_sub"
    pr_reg2 = chunk_c2(parse_c2(fields["reg2"]), f"fn2_{bname}", (ZERO, ONE, ZERO, tQuad, dLo0, dHi0), chunks, pfx)
    if is_smooth:
        pr_reg3ab = chunk_c2(parse_c2(fields["reg3a"]), f"fn3a_{bname}", (ZERO, ofRat(3, 4), ZERO, t1Corner, dLo0, dHi0), chunks, pfx)
    else:
        pr_3a = chunk_c2(parse_c2(fields["reg3a"]), f"fn3a_{bname}", (ZERO, pMid, ZERO, ofInt(1024), dLo0, dHi0), chunks, pfx)
        pr_3b = chunk_c2(parse_c2(fields["reg3b"]), f"fn3b_{bname}", (ZERO, pMid, ZERO, delta1, dLo0, dHi0), chunks, pfx)
        pr_reg3ab = f"⟨{pr_3a}, {pr_3b}⟩"
    pr_reg3c = chunk_c2(parse_c2(fields["reg3c"]), f"fn3c_{bname}", (pMid, pQuad, pTop, ONE, dLo0, dHi0), chunks, pfx)
    pr_4a0 = chunk_c2(parse_c2(fields["reg4a0"]), f"fn4a_{bname}", (ofRat(3, 1024), ofRat(1, 32), ZERO, ofRat(1, 512), dLo0, dHi0), chunks, pfx)
    pr_4a1 = chunk_c2(parse_c2(fields["reg4a1"]), f"fn4a_{bname}", (ofRat(1, 32), ofRat(1, 8), ZERO, ofRat(1, 128), dLo0, dHi0), chunks, pfx)
    pr_4a2 = chunk_c2(parse_c2(fields["reg4a2"]), f"fn4a_{bname}", (ofRat(1, 8), ofRat(7, 8), ZERO, ofRat(1, 16), dLo0, dHi0), chunks, pfx)
    pr_4a3 = chunk_c2(parse_c2(fields["reg4a3"]), f"fn4a_{bname}", (ofRat(7, 8), ofRat(31, 32), ZERO, ofRat(1, 128), dLo0, dHi0), chunks, pfx)
    pr_4a4 = chunk_c2(parse_c2(fields["reg4a4"]), f"fn4a_{bname}", (ofRat(31, 32), ofRat(1009, 1024), ZERO, ofRat(1, 512), dLo0, dHi0), chunks, pfx)
    pr_4b0 = chunk_c2(parse_c2(fields["reg4b0"]), f"fn4b_{bname}", (ZERO, delta0, delta0, pTop, dLo0, dHi0), chunks, pfx)
    pr_4b1 = chunk_c2(parse_c2(fields["reg4b1"]), f"fn4b_{bname}", (delta0, pQuad, pQuad, pTop, dLo0, dHi0), chunks, pfx)
    pr_4b2 = chunk_c2(parse_c2(fields["reg4b2"]), f"fn4b_{bname}", (delta0, pQuad, delta0, pQuad, dLo0, dHi0), chunks, pfx)

    tot_leaves = sum(c[0] for c in chunks)
    # Partition chunks into sub-files of <= C2_MAX_FILE_LEAVES
    sub_groups = []
    cur_grp, cur_cnt = [], 0
    for lv, _, decl in chunks:
        if cur_grp and cur_cnt + lv > C2_MAX_FILE_LEAVES:
            sub_groups.append(cur_grp)
            cur_grp, cur_cnt = [], 0
        cur_grp.append(decl)
        cur_cnt += lv
    if cur_grp:
        sub_groups.append(cur_grp)

    base_mod = f"C2_{bname}_Base"
    if len(sub_groups) == 1:
        for stale in glob.glob(os.path.join(DATA_DIR, f"C2_{bname}_P*.lean")) + glob.glob(os.path.join(DATA_DIR, f"{base_mod}.lean")):
            os.remove(stale)
        out = (
            "import YuHalf.Cert.Check2Eval\n\n"
            "namespace YuHalf.Cert.Data\n\n"
            "open YuHalf.Cert\nopen YuHalf.Cert.KernelEval\nopen YuHalf.Cert.Check2Eval\n\n"
            + band_spec_lean(bvar, bs) + "\n"
            + fn_defs_str + "\n"
            + "\n".join(sub_groups[0]) + "\n"
            + f"theorem checkC2_{bname}_holds : C2BandHolds {bvar} where\n"
            + f"  ok1    := by decide +kernel\n"
            + f"  reg2   := {pr_reg2}\n"
            + f"  reg3ab := {pr_reg3ab}\n"
            + f"  reg3c  := {pr_reg3c}\n"
            + f"  reg4a0 := {pr_4a0}\n"
            + f"  reg4a1 := {pr_4a1}\n"
            + f"  reg4a2 := {pr_4a2}\n"
            + f"  reg4a3 := {pr_4a3}\n"
            + f"  reg4a4 := {pr_4a4}\n"
            + f"  reg4b0 := {pr_4b0}\n"
            + f"  reg4b1 := {pr_4b1}\n"
            + f"  reg4b2 := {pr_4b2}\n\n"
            + "end YuHalf.Cert.Data\n"
        )
        write_if_changed(os.path.join(DATA_DIR, f"C2_{bname}.lean"), out)
    else:
        for stale in glob.glob(os.path.join(DATA_DIR, f"C2_{bname}_P*.lean")):
            m_st = re.search(r"_P(\d+)\.lean$", stale)
            if m_st and int(m_st.group(1)) >= len(sub_groups):
                os.remove(stale)
        write_if_changed(os.path.join(DATA_DIR, f"{base_mod}.lean"),
            "import YuHalf.Cert.Check2Eval\n\n"
            "namespace YuHalf.Cert.Data\n\n"
            "open YuHalf.Cert\nopen YuHalf.Cert.KernelEval\nopen YuHalf.Cert.Check2Eval\n\n"
            + band_spec_lean(bvar, bs) + "\n"
            + fn_defs_str + "\nend YuHalf.Cert.Data\n"
        )
        part_imports = []
        for gi, grp in enumerate(sub_groups):
            pmod = f"C2_{bname}_P{gi:02d}"
            part_imports.append(f"import YuHalf.Cert.Data.{pmod}")
            write_if_changed(os.path.join(DATA_DIR, f"{pmod}.lean"),
                f"import YuHalf.Cert.Data.{base_mod}\n\n"
                "namespace YuHalf.Cert.Data\n\n"
                "open YuHalf.Cert\nopen YuHalf.Cert.KernelEval\nopen YuHalf.Cert.Check2Eval\n\n"
                + "\n".join(grp) + "\nend YuHalf.Cert.Data\n"
            )
        write_if_changed(os.path.join(DATA_DIR, f"C2_{bname}.lean"),
            "\n".join(part_imports) + "\n\n"
            "namespace YuHalf.Cert.Data\n\n"
            "open YuHalf.Cert\nopen YuHalf.Cert.KernelEval\nopen YuHalf.Cert.Check2Eval\n\n"
            + f"theorem checkC2_{bname}_holds : C2BandHolds {bvar} where\n"
            + f"  ok1    := by decide +kernel\n"
            + f"  reg2   := {pr_reg2}\n"
            + f"  reg3ab := {pr_reg3ab}\n"
            + f"  reg3c  := {pr_reg3c}\n"
            + f"  reg4a0 := {pr_4a0}\n"
            + f"  reg4a1 := {pr_4a1}\n"
            + f"  reg4a2 := {pr_4a2}\n"
            + f"  reg4a3 := {pr_4a3}\n"
            + f"  reg4a4 := {pr_4a4}\n"
            + f"  reg4b0 := {pr_4b0}\n"
            + f"  reg4b1 := {pr_4b1}\n"
            + f"  reg4b2 := {pr_4b2}\n\n"
            + "end YuHalf.Cert.Data\n"
        )
    return tot_leaves, len(sub_groups)


def process_c4_band(bname: str):
    raw_path = os.path.join(RAW_DIR, f"C4_{bname}.lean")
    txt = open(raw_path).read()
    bs = parse_band_spec(txt)
    segs = {}
    for sidx in (0, 1, 2):
        m = re.search(rf"seg{sidx}\s*:=\s*\[(.*?)\]", txt, re.S)
        segs[sidx] = re.findall(r'"([CTL0-9a-f]*)"', m.group(1))

    bvar = f"bandC4_{bname}"
    seg_specs = {
        0: ("B.two", "B.zero", [(1, 512, 1, 256), (1, 256, 1, 128), (1, 128, 1, 64), (1, 64, 1, 32), (1, 32, 1, 16)]),
        1: ("B.one", "B.ofRat 1 16", [(1, 16, 1, 8), (1, 8, 3, 16), (3, 16, 1, 4), (1, 4, 5, 16)]),
        2: ("B.zero", "B.ofRat 3 8", [(5, 16, 3, 8), (3, 8, 1, 2)]),
    }

    fn_lines = []
    chunks = []
    pfx = f"c4_{bname}_sub"
    seg_proofs = {}

    for sidx in (0, 1, 2):
        at_s, bt_s, strip_rats = seg_specs[sidx]
        strip_prs = []
        for k, (n0, d0, n1, d1) in enumerate(strip_rats):
            cLo = ofRat(n0, d0)
            cHi = ofRat(n1, d1)
            fn_nm = f"fn4_{bname}_s{sidx}_{k}"
            cLo_s = f"(B.ofRat {n0} {d0})"
            fn_lines.append(
                f"abbrev {fn_nm} := checkC4Leaf (sArb {bvar}.dLo.toB) (sArb {bvar}.dHi.toB)\n"
                f"  {bvar}.al.toB {bvar}.mu.toB {bvar}.lam.toB ({at_s}) ({bt_s})\n"
                f"  (B.mul (SValPt {cLo_s}).lowerBall xSmallRatio).lowerBall\n"
            )
            bot_th = f"c4_{bname}_bot_s{sidx}_{k}"
            chunks.append((1, fn_nm, (
                f"theorem {bot_th} :\n"
                f"    (let xBot := (B.mul (SValPt {cLo_s}).lowerBall xSmallRatio).lowerBall\n"
                f"     band (B.pos xBot) (B.lt xBot (B.add (B.mul ({at_s}) {cLo_s}) ({bt_s})))) = true := by\n"
                f"  decide +kernel\n"
            )))
            cov_pr = chunk_c4(parse_c4(segs[sidx][k]), fn_nm, (cLo, cHi, ZERO, ONE), chunks, pfx)
            strip_prs.append(f"⟨{bot_th}, {cov_pr}⟩")
        expr = "trivial"
        for sp in reversed(strip_prs):
            expr = f"⟨{sp}, {expr}⟩"
        seg_proofs[sidx] = expr

    tot_leaves = sum(c[0] for c in chunks)
    sub_groups = []
    cur_grp, cur_cnt = [], 0
    for lv, _, decl in chunks:
        if cur_grp and cur_cnt + lv > C4_MAX_FILE_LEAVES:
            sub_groups.append(cur_grp)
            cur_grp, cur_cnt = [], 0
        cur_grp.append(decl)
        cur_cnt += lv
    if cur_grp:
        sub_groups.append(cur_grp)

    base_mod = f"C4_{bname}_Base"
    fn_defs_str = "\n".join(fn_lines)
    if len(sub_groups) == 1:
        for stale in glob.glob(os.path.join(DATA_DIR, f"C4_{bname}_P*.lean")) + glob.glob(os.path.join(DATA_DIR, f"{base_mod}.lean")):
            os.remove(stale)
        write_if_changed(os.path.join(DATA_DIR, f"C4_{bname}.lean"),
            "import YuHalf.Cert.Check4Eval\n\n"
            "namespace YuHalf.Cert.Data\n\n"
            "open YuHalf.Cert\nopen YuHalf.Cert.KernelEval\nopen YuHalf.Cert.ProfileEval\nopen YuHalf.Cert.Check4Eval\n\n"
            + band_spec_lean(bvar, bs) + "\n"
            + fn_defs_str + "\n"
            + "\n".join(sub_groups[0]) + "\n"
            + f"theorem checkC4_{bname}_holds : C4BandHolds {bvar} where\n"
            + f"  seg0 := {seg_proofs[0]}\n"
            + f"  seg1 := {seg_proofs[1]}\n"
            + f"  seg2 := {seg_proofs[2]}\n\n"
            + "end YuHalf.Cert.Data\n"
        )
    else:
        for stale in glob.glob(os.path.join(DATA_DIR, f"C4_{bname}_P*.lean")):
            m_st = re.search(r"_P(\d+)\.lean$", stale)
            if m_st and int(m_st.group(1)) >= len(sub_groups):
                os.remove(stale)
        write_if_changed(os.path.join(DATA_DIR, f"{base_mod}.lean"),
            "import YuHalf.Cert.Check4Eval\n\n"
            "namespace YuHalf.Cert.Data\n\n"
            "open YuHalf.Cert\nopen YuHalf.Cert.KernelEval\nopen YuHalf.Cert.ProfileEval\nopen YuHalf.Cert.Check4Eval\n\n"
            + band_spec_lean(bvar, bs) + "\n"
            + fn_defs_str + "\nend YuHalf.Cert.Data\n"
        )
        part_imports = []
        for gi, grp in enumerate(sub_groups):
            pmod = f"C4_{bname}_P{gi:02d}"
            part_imports.append(f"import YuHalf.Cert.Data.{pmod}")
            write_if_changed(os.path.join(DATA_DIR, f"{pmod}.lean"),
                f"import YuHalf.Cert.Data.{base_mod}\n\n"
                "namespace YuHalf.Cert.Data\n\n"
                "open YuHalf.Cert\nopen YuHalf.Cert.KernelEval\nopen YuHalf.Cert.ProfileEval\nopen YuHalf.Cert.Check4Eval\n\n"
                + "\n".join(grp) + "\nend YuHalf.Cert.Data\n"
            )
        write_if_changed(os.path.join(DATA_DIR, f"C4_{bname}.lean"),
            "\n".join(part_imports) + "\n\n"
            "namespace YuHalf.Cert.Data\n\n"
            "open YuHalf.Cert\nopen YuHalf.Cert.KernelEval\nopen YuHalf.Cert.ProfileEval\nopen YuHalf.Cert.Check4Eval\n\n"
            + f"theorem checkC4_{bname}_holds : C4BandHolds {bvar} where\n"
            + f"  seg0 := {seg_proofs[0]}\n"
            + f"  seg1 := {seg_proofs[1]}\n"
            + f"  seg2 := {seg_proofs[2]}\n\n"
            + "end YuHalf.Cert.Data\n"
        )
    return tot_leaves, len(sub_groups)


def write_aggregators():
    c2_imps = "\n".join(f"import YuHalf.Cert.Data.C2_{b}" for b in BAND_ORDER)
    c2_list = ", ".join(f"Data.bandC2_{b}" for b in BAND_ORDER)
    c2_arms = "\n".join(f"  | {i} => exact Data.checkC2_{b}_holds" for i, b in enumerate(BAND_ORDER))
    write_if_changed("YuHalf/Cert/Check2All.lean",
        f"import YuHalf.Cert.Check2Eval\n{c2_imps}\n\n"
        "namespace YuHalf.Cert\n\n"
        "open YuHalf.Cert.KernelEval\nopen YuHalf.Cert.Check2Eval\n\n"
        f"def allC2Bands : List BandSpec := [{c2_list}]\n\n"
        "theorem allC2Bands_eq : allC2Bands = allBands := rfl\n\n"
        "theorem check2_band_idx (i : Fin 19) :\n"
        "    C2BandHolds (allBands.get (i.cast rfl)) := by\n"
        "  rcases i with ⟨i, hi⟩\n"
        "  match i with\n"
        f"{c2_arms}\n"
        "  | n + 19 => omega\n\n"
        "end YuHalf.Cert\n"
    )

    c4_imps = "\n".join(f"import YuHalf.Cert.Data.C4_{b}" for b in BAND_ORDER)
    c4_list = ", ".join(f"Data.bandC4_{b}" for b in BAND_ORDER)
    c4_arms = "\n".join(f"  | {i} => exact Data.checkC4_{b}_holds" for i, b in enumerate(BAND_ORDER))
    write_if_changed("YuHalf/Cert/Check4All.lean",
        f"import YuHalf.Cert.Check4Eval\n{c4_imps}\n\n"
        "namespace YuHalf.Cert\n\n"
        "open YuHalf.Cert.KernelEval\nopen YuHalf.Cert.Check4Eval\n\n"
        f"def allC4Bands : List BandSpec := [{c4_list}]\n\n"
        "theorem allC4Bands_eq : allC4Bands = allBands := rfl\n\n"
        "theorem check4_band_idx (i : Fin 19) :\n"
        "    C4BandHolds (allBands.get (i.cast rfl)) := by\n"
        "  rcases i with ⟨i, hi⟩\n"
        "  match i with\n"
        f"{c4_arms}\n"
        "  | n + 19 => omega\n\n"
        "end YuHalf.Cert\n"
    )


def main():
    os.makedirs(RAW_DIR, exist_ok=True)
    os.makedirs(DATA_DIR, exist_ok=True)

    c2_tot, c2_files = 0, 0
    for b in BAND_ORDER:
        lv, nf = process_c2_band(b)
        c2_tot += lv
        c2_files += nf
    c4_tot, c4_files = 0, 0
    for b in BAND_ORDER:
        lv, nf = process_c4_band(b)
        c4_tot += lv
        c4_files += nf
    write_aggregators()
    print(f"Reformatted C2: {c2_tot} leaves across {c2_files} shard files")
    print(f"Reformatted C4: {c4_tot} leaves across {c4_files} shard files")


if __name__ == "__main__":
    main()
