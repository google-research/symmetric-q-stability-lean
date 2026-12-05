#!/usr/bin/env python3
# Copyright 2026 Google LLC
# Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
"""Interior Fourier witness extractor, inventory auditor & Lean shard compiler (Track D4).

Strictly read-only w.r.t. `generators/extract_fourier_witnesses.py` and all
exterior/cert/bridge modules. All generated Lean modules live strictly under
`YuQ9/Interior/Fourier/`.

Direct compilation ALWAYS invokes:
  lean -j 1 -DElab.async=false --root=. <src> -o .lake/build/lib/lean/<mod>.olean
with bounded concurrency (`<= 4` workers) and a `MemAvailable >= 16 GiB` throttle.
"""
from __future__ import annotations

import argparse
import gzip
import json
import math
import os
import re
import subprocess
import sys
import time
from collections import Counter, defaultdict
from concurrent.futures import ThreadPoolExecutor, as_completed
from fractions import Fraction as Q
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parent.parent
BUNDLE_DIR = ROOT / "refs" / "q9_audit_bundle"
OUT_ROOT = ROOT / "YuQ9" / "Interior" / "Fourier"
OLEAN_ROOT = ROOT / ".lake" / "build" / "lib" / "lean"

sys.path.insert(0, str(ROOT / "generators"))
sys.path.insert(0, str(BUNDLE_DIR))
import extract_fourier_witnesses as E  # type: ignore  # noqa: E402
import exact_fourier_w1d as W1D  # type: ignore  # noqa: E402
from flint import arb  # type: ignore  # noqa: E402

DEFAULT_LEAN_PATH = ":".join(
    [str(ROOT / ".lake" / "packages" / pkg / ".lake" / "build" / "lib" / "lean")
     for pkg in ("Cli", "batteries", "Qq", "aesop", "proofwidgets", "importGraph", "LeanSearchClient",
                 "plausible", "mathlib")]
    + [str(OLEAN_ROOT),
       os.path.expanduser("~/.elan/toolchains/leanprover--lean4---v4.33.1/lib/lean")]
)
LEAN_BIN = os.path.expanduser("~/.elan/bin/lean")


def mem_available_gb() -> float:
    with open("/proc/meminfo") as f:
        for line in f:
            if line.startswith("MemAvailable:"):
                return int(line.split()[1]) / (1024 * 1024)
    return 0.0


def q_lean(q: Q) -> str:
    return E.q_str_lean(q)


def mod_to_src(mod: str) -> Path:
    return ROOT / (mod.replace(".", "/") + ".lean")


def mod_to_olean(mod: str) -> Path:
    return OLEAN_ROOT / (mod.replace(".", "/") + ".olean")


def compile_lean_module(
    mod: str, force: bool = False, min_mem_gb: float = 18.0,
) -> tuple[str, int, float, str]:
    src = mod_to_src(mod)
    out = mod_to_olean(mod)
    if not force and out.exists() and out.stat().st_mtime >= src.stat().st_mtime:
        return (mod, 0, 0.0, "cached")
    waited = 0
    while mem_available_gb() < min_mem_gb:
        time.sleep(5)
        waited += 5
        if waited > 600:
            return (mod, 99, 0.0, f"LOW_MEM ({mem_available_gb():.1f} GiB)")
    out.parent.mkdir(parents=True, exist_ok=True)
    env = os.environ.copy()
    env["LEAN_PATH"] = DEFAULT_LEAN_PATH
    env["PATH"] = os.path.expanduser("~/.elan/bin") + ":" + env.get("PATH", "")
    t0 = time.time()
    p = subprocess.run(
        [LEAN_BIN, "-j", "1", "-DElab.async=false", "--root=.", str(src), "-o", str(out)],
        cwd=str(ROOT),
        env=env,
        capture_output=True,
        text=True,
    )
    dt = time.time() - t0
    msg = (p.stdout + p.stderr).strip()
    return (mod, p.returncode, dt, msg)


def compile_batch(mods: list[str], jobs: int = 4, force: bool = False) -> bool:
    jobs = max(1, min(jobs, 4))
    ok = True
    done = 0
    total = len(mods)
    with ThreadPoolExecutor(max_workers=jobs) as ex:
        futs = {ex.submit(compile_lean_module, m, force): m for m in mods}
        for fu in as_completed(futs):
            mod, rc, dt, msg = fu.result()
            done += 1
            if rc == 0:
                tag = "cached" if msg == "cached" else f"{dt:.1f}s"
                warn = f" [note: {msg[:120]}]" if msg and msg != "cached" else ""
                print(f"  [{done}/{total}] OK   {mod} ({tag}){warn}", flush=True)
            else:
                ok = False
                print(f"  [{done}/{total}] FAIL {mod} rc={rc} ({dt:.1f}s):\n{msg[:600]}", flush=True)
    return ok


# ---------------------------------------------------------------------------
# 1. Deduplicated inventory across all 37 slabs of `q9_cover.json.gz`
# ---------------------------------------------------------------------------

def scan_cover_inventory(cover_path: Path | None = None) -> dict[str, Any]:
    path = cover_path or (BUNDLE_DIR / "q9_cover.json.gz")
    with gzip.open(path, "rt") as f:
        data = json.load(f)
    slabs = data["slabs"]
    f_idxs = [98, 115, 116, 117] + list(range(118, 133))
    cut_groups: dict[tuple[str, str, str, str, int], set[int]] = defaultdict(set)
    cut_group_slabs: dict[tuple[str, str, str, str, int], set[int]] = defaultdict(set)
    excl_box_slabs: dict[tuple[str, str, str, str], set[int]] = defaultdict(set)
    excl_wt_seen: dict[tuple[str, str, str, str], set[int]] = defaultdict(set)
    s_excl_uniq: dict[int, set[tuple[str, str, str, str]]] = defaultdict(set)
    s_f_slots: dict[int, set[tuple[str, str, str, str, int, str]]] = defaultdict(set)
    s_excl_leaves: Counter[int] = Counter()
    s_f_leaves: Counter[int] = Counter()

    def walk(node: dict[str, Any], sidx: int) -> None:
        st = node.get("status")
        if st == "split":
            for ch in node["children"]:
                walk(ch, sidx)
            return
        B, V = tuple(node["B"]), tuple(node["V"])
        cert = node["cert"]
        if st == "excluded":
            if cert.get("excluded") == "fourier_w1d":
                key = (B[0], B[1], V[0], V[1])
                excl_box_slabs[key].add(sidx)
                excl_wt_seen[key].add(int(cert.get("w1d_tilt", 0)))
                s_excl_uniq[sidx].add(key)
                s_excl_leaves[sidx] += 1
            return
        lam = cert["lam"]
        active = [i for i in f_idxs if i < len(lam) and lam[i] != "0" and lam[i] != 0]
        if active:
            wt = int(cert.get("w1d_tilt", 0))
            key = (B[0], B[1], V[0], V[1], wt)
            cut_groups[key].update(active)
            cut_group_slabs[key].add(sidx)
            s_f_leaves[sidx] += 1
            for i in active:
                if i in (98, 115, 116):
                    s_f_slots[sidx].add((B[0], B[1], V[0], V[1], wt, "w1d"))
                elif i == 117:
                    s_f_slots[sidx].add((B[0], B[1], V[0], V[1], wt, "d0"))
                else:
                    s_f_slots[sidx].add((B[0], B[1], V[0], V[1], wt, f"k{(i - 118) // 3}"))

    for sidx, sl in enumerate(slabs):
        for r in sl["roots"]:
            walk(r["tree"] if isinstance(r, dict) and "tree" in r else r, sidx)

    return {
        "num_slabs": len(slabs),
        "excl_boxes": [
            {"B": [k[0], k[1]], "V": [k[2], k[3]],
             "slabs": sorted(excl_box_slabs[k]), "wts": sorted(excl_wt_seen[k])}
            for k in sorted(excl_box_slabs)
        ],
        "cut_groups": [
            {"B": [k[0], k[1]], "V": [k[2], k[3]], "wt": k[4],
             "rows": sorted(cut_groups[k]), "slabs": sorted(cut_group_slabs[k])}
            for k in sorted(cut_groups)
        ],
        "per_slab_slots": {str(i): sorted(list(s_f_slots[i])) for i in range(len(slabs))},
        "per_slab_excls": {str(i): sorted(list(s_excl_uniq[i])) for i in range(len(slabs))},
        "total_excl_leaves": sum(s_excl_leaves.values()),
        "total_cut_leaves": sum(s_f_leaves.values()),
    }


# ---------------------------------------------------------------------------
# 2. Fast `ExtExclCell` (`freeBox` / `cos2pi` / `directC` / `parseval`)
# ---------------------------------------------------------------------------

def try_free_box_cell(bl: Q, bh: Q, vl: Q, vh: Q) -> tuple[str, str] | None:
    if bl + vl > Q(1) or bl * bl + vl > Q(1):
        return ("parseval", ".std .parseval")
    bl_a, bh_a, vl_a, vh_a = W1D.q_to_arb(bl), W1D.q_to_arb(bh), W1D.q_to_arb(vl), W1D.q_to_arb(vh)
    w0_lo_a = bl_a * bl_a + vl_a
    if not bool(w0_lo_a > W1D.A0_A * W1D.A0_A):
        return None
    _, sq = W1D._hint_free(float(bl * bl + vl), float(bh))
    need = W1D.verify_free_need_arb(w0_lo_a, bh_a, sq)
    w0_hi = bh_a * bh_a + vh_a
    s4_ub = bh_a * bh_a * (w0_hi if bool(w0_hi <= 1) else arb(1))
    if bool(need > arb(s4_ub.upper())):
        nk = 3 if float(bh) / (float(bl * bl + vl) ** 0.5) < 0.7 else 5
        return ("freeBox", f".freeBox {q_lean(sq)} {nk}")
    return None


def try_fast_excl_cell(bl: Q, bh: Q, vl: Q, vh: Q) -> tuple[str, str] | None:
    fb = try_free_box_cell(bl, bh, vl, vh)
    if fb is not None:
        return fb
    _, excl_cos, k_certs = E.extract_cos2pi(bl, bh, vl, vh)
    if excl_cos and k_certs is not None:
        return ("cos2pi", ".std (" + E.emit_cell_excl({"kind": "cos2pi", "kCerts": k_certs}) + ")")
    _, _, _, excl_c, dc_cert = E.extract_direct_c(bl, bh, vl, vh)
    if excl_c and dc_cert is not None:
        return ("directC", ".std (" + E.emit_cell_excl({"kind": "directC", "c": dc_cert}) + ")")
    return None


def generate_all_excl_shards(inv: dict[str, Any]) -> list[str]:
    """Emit all `93/93` `YuQ9/Interior/Fourier/Excl/E{i:02d}.lean` pure-`Init` shards."""
    out_dir = OUT_ROOT / "Excl"
    out_dir.mkdir(parents=True, exist_ok=True)
    mods: list[str] = []
    for idx, ex in enumerate(inv["excl_boxes"]):
        bl, bh = Q(ex["B"][0]), Q(ex["B"][1])
        vl, vh = Q(ex["V"][0]), Q(ex["V"][1])
        found = None
        for nb, nv in [(1, 1), (2, 1), (1, 2), (2, 2), (4, 2), (2, 4), (4, 4)]:
            bc = [bl + (bh - bl) * Q(i + 1, nb) for i in range(nb)]
            vc = [vl + (vh - vl) * Q(j + 1, nv) for j in range(nv)]
            grid = []
            good = True
            bp = bl
            for bi1 in bc:
                row = []
                vp = vl
                for vj1 in vc:
                    c = try_fast_excl_cell(bp, bi1, vp, vj1)
                    if c is None:
                        good = False
                        break
                    row.append(c)
                    vp = vj1
                if not good:
                    break
                grid.append(row)
                bp = bi1
            if good:
                found = (nb, nv, bc, vc, grid)
                break
        assert found is not None, f"Excl extraction failed at E{idx:02d}: B={ex['B']} V={ex['V']}"
        nb, nv, bc, vc, grid = found
        bc_s = "[" + ", ".join(q_lean(x) for x in bc) + "]"
        vc_s = "[" + ", ".join(q_lean(x) for x in vc) + "]"
        rows_s = ",\n    ".join("[" + ", ".join(expr for _, expr in row) + "]" for row in grid)
        mname = f"YuQ9.Interior.Fourier.Excl.E{idx:02d}"
        lines = [
            "import YuQ9.Interior.Fourier.FreeBoxExclEval",
            "",
            "set_option autoImplicit false",
            "",
            f"namespace {mname}",
            "open YuQ9.Cert.FourierEval YuQ9.Interior.Fourier.FreeBoxExcl",
            "",
            f"-- B = [{bl}, {bh}], V = [{vl}, {vh}]  grid = {nb}x{nv}, slabs = {ex['slabs'][:8]} (total {len(ex['slabs'])} slabs)",
            "def cert : ExtExclCert := {",
            f"  bLo := {q_lean(bl)}, bHi := {q_lean(bh)},",
            f"  vLo := {q_lean(vl)}, vHi := {q_lean(vh)},",
            f"  bCuts := {bc_s},",
            f"  vCuts := {vc_s},",
            f"  grid := [\n    {rows_s}\n  ]",
            "}",
            "",
            "set_option maxHeartbeats 4000000 in",
            "theorem cert_ok : checkExtExcl cert = true := by decide +kernel",
            "",
            f"end {mname}",
        ]
        (out_dir / f"E{idx:02d}.lean").write_text("\n".join(lines) + "\n")
        mods.append(mname)
    return mods


# ---------------------------------------------------------------------------
# 3. Sharded pure-`Init` `Mbig0Fast` `checkXtildeCap` emitter (all `m = 0`!)
# ---------------------------------------------------------------------------

def emit_mbig0_tail_shards(
    mod_prefix: str, bl: Q, bh: Q, vl: Q, vh: Q, u_t: Q, tail: list[dict[str, Any]],
) -> list[str]:
    """Write standalone pure-`Init` shards using `Mbig0Fast` for every `m = 0` `mbigSlices` panel."""
    out_dir = ROOT / mod_prefix.replace(".", "/")
    out_dir.mkdir(parents=True, exist_ok=True)
    bLo_s, bHi_s, vLo_s, vHi_s = q_lean(bl), q_lean(bh), q_lean(vl), q_lean(vh)
    shard_mods: list[str] = []
    panel_meta = []
    xa = u_t
    for xi, pan in enumerate(tail):
        xb = pan["xHi"]
        dps = pan["dPanels"]
        d_prev = Q(0)
        d_names: list[str] = []
        for di, dp in enumerate(dps):
            d_hi = dp["dHi"]
            w = dp["wit"]
            sname = f"X{xi}_D{di}"
            mname = f"{mod_prefix}.{sname}"
            lines = [
                "import YuQ9.Exterior.HighRhoFourierCut.Mbig0Fast",
                "set_option autoImplicit false",
                f"namespace {mname}",
                "open YuHalf.Cert YuQ9.Cert.FourierEval YuQ9.Exterior.HighRhoFourierCut.Mbig0Fast",
                f"abbrev bLoQ : QPair := {bLo_s}",
                f"abbrev bHiQ : QPair := {bHi_s}",
                f"abbrev vLoQ : QPair := {vLo_s}",
                f"abbrev vHiQ : QPair := {vHi_s}",
                f"abbrev xaQ  : QPair := {q_lean(xa)}",
                f"abbrev xbQ  : QPair := {q_lean(xb)}",
                "abbrev bHiB : B := qToB bHiQ",
                "abbrev w0LoB : B := B.add (B.sq (qToB bLoQ)) (qToB vLoQ)",
                "abbrev wLoB : B := B.add w0LoB (qToB xaQ)",
                "abbrev wHiB : B := B.add w0LoB (qToB xbQ)",
                "abbrev xaB : B := qToB xaQ",
                "abbrev xbB : B := qToB xbQ",
                "abbrev c14B : B := (B.mul (B.ofInt 14) (B.sq bHiB)).upperBall",
                "abbrev s4BaseB : B := (B.scalePow2 (B.add (B.sq (B.sq bHiB)) (B.mul (B.sq bHiB) (qToB vHiQ))) 1).upperBall",
                "abbrev mRawB : B := (B.min (B.scalePow2 bHiB 1) (B.add bHiB (B.sqrtNonneg xbB))).upperBall",
                f"def dp : FtildeDeltaPanel := ⟨{q_lean(d_hi)}, {E.emit_ftilde_dwit(w)}⟩",
            ]
            d0_s, d1_s = q_lean(d_prev), q_lean(d_hi)
            if w["kind"] == "mbigSlices" and all(
                sl["pos"]["kind"] == "mbig" and sl["pos"]["m"] == 0 and
                sl["neg"]["kind"] == "mbig" and sl["neg"]["m"] == 0
                for sl in w["slices"]
            ):
                t_prev = Q(0)
                proof_terms = []
                for si, sl in enumerate(w["slices"]):
                    t_hi, ds_q = sl["tHi"], sl["ds"]
                    sP, sM = sl["pos"]["s"], sl["neg"]["s"]
                    nkP, nkM = sl["pos"].get("nK", 3), sl["neg"].get("nK", 3)
                    lines.append("set_option maxHeartbeats 8000000 in")
                    lines.append(
                        f"private theorem s{si}_ok : checkMbig0Slice wLoB bHiB xaB xbB c14B s4BaseB "
                        f"(qToB {d0_s}) (qToB {d1_s}) xbQ {q_lean(t_prev)} {q_lean(t_hi)} "
                        f"{q_lean(ds_q)} {q_lean(sP)} {q_lean(sM)} {nkP} {nkM} = true := by decide +kernel"
                    )
                    proof_terms.append(f"s{si}_ok")
                    t_prev = t_hi
                lines.append(f"private theorem ord_ok : band (qNonneg {d0_s}) (qLe {d0_s} {d1_s}) = true := by decide +kernel")
                lines.append(f"private theorem tail_ok : qLe xbQ {q_lean(t_prev)} = true := by decide +kernel")
                expr = "(checkMbigSlicesExcl_nil tail_ok)"
                for pt in reversed(proof_terms):
                    expr = f"(checkMbigSlicesExcl_cons_mbig0 {pt} {expr})"
                lines.append(f"theorem ok : checkFtildeDeltaExcl bHiB wLoB wHiB mRawB xaB xbB c14B s4BaseB xbQ {d0_s} {d1_s} dp.wit = true :=")
                lines.append(f"  checkFtildeDeltaExcl_mbigSlices ord_ok {expr}")
            else:
                lines.append("set_option maxHeartbeats 8000000 in")
                lines.append(f"theorem ok : checkFtildeDeltaExcl bHiB wLoB wHiB mRawB xaB xbB c14B s4BaseB xbQ {d0_s} {d1_s} dp.wit = true := by decide +kernel")
            lines.append(f"end {mname}")
            (out_dir / f"{sname}.lean").write_text("\n".join(lines) + "\n")
            shard_mods.append(mname)
            d_names.append(mname)
            d_prev = d_hi
        panel_meta.append((xi, xa, xb, d_names, d_prev))
        xa = xb
    hub = [
        "import YuQ9.Interior.Fourier.EvalHelper",
        *[f"import {m}" for m in shard_mods],
        "set_option autoImplicit false",
        f"namespace {mod_prefix}",
        "open YuHalf.Cert YuQ9.Cert.FourierEval YuQ9.Exterior.HighRhoFourierCut.Mbig0Fast YuQ9.Interior.Fourier.EvalHelper",
        f"def bLoQ : QPair := {bLo_s}",
        f"def bHiQ : QPair := {bHi_s}",
        f"def vLoQ : QPair := {vLo_s}",
        f"def vHiQ : QPair := {vHi_s}",
        f"def uT : QPair := {q_lean(u_t)}",
    ]
    xp_defs = []
    for xi, xa_k, xb_k, d_names, d_end in panel_meta:
        hub.append(f"private def x{xi}_dps : List FtildeDeltaPanel := [{', '.join(m + '.dp' for m in d_names)}]")
        hub.append(f"private theorem x{xi}_ord : band (qNonneg {q_lean(xa_k)}) (qLe {q_lean(xa_k)} {q_lean(xb_k)}) = true := by decide +kernel")
        hub.append(f"private theorem x{xi}_dend : B.le (dMaxFtildeUb (qToB {vHi_s}) (B.add (B.add (B.sq (qToB {bLo_s})) (qToB {vLo_s})) (qToB {q_lean(xa_k)})) (qToB {q_lean(xb_k)})) (qToB {q_lean(d_end)}) = true := by decide +kernel")
        cov = f"x{xi}_dend"
        for m in reversed(d_names):
            cov = f"(checkFtildeDeltaCoverExcl_cons {m}.ok {cov})"
        hub.append(f"private theorem x{xi}_ok : checkXtildePanelExcl {bLo_s} {bHi_s} {vLo_s} {vHi_s} {q_lean(xa_k)} {q_lean(xb_k)} x{xi}_dps = true :=")
        hub.append(f"  checkXtildePanelExcl_of_cover x{xi}_ord {cov}")
        hub.append(f"private theorem x{xi}_le : qLe {q_lean(xa_k)} {q_lean(xb_k)} = true := by decide +kernel")
        xp_defs.append(f"⟨{q_lean(xb_k)}, x{xi}_dps⟩")
    hub.append(f"def tail : List XtildeExclPanel := [{', '.join(xp_defs)}]")
    hub.append(f"private theorem tail_end : qLe (trivXtildeMaxQ {bLo_s} {bHi_s} {vLo_s} {vHi_s}) {q_lean(xa)} = true := by decide +kernel")
    loop = "(checkXtildeExclLoop_nil tail_end)"
    for xi, *_ in reversed(panel_meta):
        loop = f"(checkXtildeExclLoop_cons x{xi}_le x{xi}_ok {loop})"
    hub.append("theorem cap_ok : checkXtildeCap bLoQ bHiQ vLoQ vHiQ uT tail = true := checkXtildeCap_of_loop " + loop)
    hub.append(f"end {mod_prefix}")
    mod_to_src(mod_prefix).write_text("\n".join(hub) + "\n")
    return shard_mods


# ---------------------------------------------------------------------------
# 4. Deduplicated global `Cuts/` identifiers & `SlabXXDataTables.lean` parser
# ---------------------------------------------------------------------------

_SLAB_CUT_RE = re.compile(
    r"⟨\s*\(\(?(-?\d+)\)?,\s*(\d+)\),\s*\(\(?(-?\d+)\)?,\s*(\d+)\),"
    r"\s*\(\(?(-?\d+)\)?,\s*(\d+)\),\s*\(\(?(-?\d+)\)?,\s*(\d+)\),"
    r"\s*(\.w1d|\.coupled\s*\(\(?(-?\d+)\)?,\s*(\d+)\)),"
    r"\s*\(\(?(-?\d+)\)?,\s*(\d+)\),\s*\(\(?(-?\d+)\)?,\s*(\d+)\),\s*\(\(?(-?\d+)\)?,\s*(\d+)\)\s*⟩"
)

_SLAB_EXCL_RE = re.compile(
    r"⟨\s*\(\(?(-?\d+)\)?,\s*(\d+)\),\s*\(\(?(-?\d+)\)?,\s*(\d+)\),"
    r"\s*\(\(?(-?\d+)\)?,\s*(\d+)\),\s*\(\(?(-?\d+)\)?,\s*(\d+)\)\s*⟩"
)


def q_slug(q: Q) -> str:
    """Deterministic Lean-identifier slug for a reduced rational `p / q`."""
    p, d = q.numerator, q.denominator
    return f"{p}d{d}" if p >= 0 else f"m{-p}d{d}"


def box_slug(bl: Q, bh: Q, vl: Q, vh: Q) -> str:
    return f"B{q_slug(bl)}_{q_slug(bh)}_V{q_slug(vl)}_{q_slug(vh)}"


def parse_slab_cuts(slab_num: int) -> list[dict[str, Any]]:
    """Parse `Slab{slab_num:02d}DataTables.lean` `fourierCuts` (handles negative `((-n), d)`)."""
    path = ROOT / "YuQ9" / "Interior" / f"Slab{slab_num:02d}DataTables.lean"
    txt = path.read_text()
    m = re.search(r"def fourierCuts\s*:\s*List FourierCutEntry\s*:=\s*\[(.*?)\n\]", txt, re.S)
    if not m:
        return []
    out: list[dict[str, Any]] = []
    for i, g in enumerate(_SLAB_CUT_RE.finditer(m.group(1))):
        is_w1d = g.group(9).startswith(".w1d")
        out.append({
            "idx": i,
            "bl": Q(int(g.group(1)), int(g.group(2))),
            "bh": Q(int(g.group(3)), int(g.group(4))),
            "vl": Q(int(g.group(5)), int(g.group(6))),
            "vh": Q(int(g.group(7)), int(g.group(8))),
            "kind": "w1d" if is_w1d else "coupled",
            "slope": None if is_w1d else Q(int(g.group(10)), int(g.group(11))),
            "u": Q(int(g.group(12)), int(g.group(13))),
            "gB": Q(int(g.group(14)), int(g.group(15))),
            "gV": Q(int(g.group(16)), int(g.group(17))),
        })
    return out


def parse_slab_excls(slab_num: int) -> list[tuple[Q, Q, Q, Q]]:
    path = ROOT / "YuQ9" / "Interior" / f"Slab{slab_num:02d}DataTables.lean"
    txt = path.read_text()
    m = re.search(r"def fourierExcls\s*:\s*List FourierExclEntry\s*:=\s*\[(.*?)\n\]", txt, re.S)
    if not m:
        return []
    return [
        (Q(int(g.group(1)), int(g.group(2))), Q(int(g.group(3)), int(g.group(4))),
         Q(int(g.group(5)), int(g.group(6))), Q(int(g.group(7)), int(g.group(8))))
        for g in _SLAB_EXCL_RE.finditer(m.group(1))
    ]


def floor_dyad(val_a: arb, bits: int = 16, slack: int = 2) -> Q:
    scale = 1 << bits
    v = float(val_a.lower())
    n = math.floor(v * scale) - slack
    while not bool(W1D.q_to_arb(Q(n, scale)) <= val_a):
        n -= 1
    return Q(n, scale)


def ceil_dyad(val_a: arb, bits: int = 16, slack: int = 2) -> Q:
    scale = 1 << bits
    v = float(val_a.upper())
    n = math.ceil(v * scale) + slack
    while not bool(W1D.q_to_arb(Q(n, scale)) >= val_a):
        n += 1
    return Q(n, scale)


def poly5_max_q(xa: Q, xb: Q, dw_max: Q, c0: Q, cx: Q, cy: Q) -> Q:
    pts = [(xa, Q(0)), (xa, min(xa, dw_max)), (xb, Q(0)), (xb, min(xb, dw_max))]
    if xa < dw_max < xb:
        pts.append((dw_max, dw_max))
    return max(c0 + cx * (x - xa) + cy * y for x, y in pts)


def xtilde_poly5_val(xa: Q, xb: Q, dw_max: Q, m_q: Q, g_loc: Q, l0: Q, sw: Q, cw: Q) -> Q:
    mc = m_q + cw
    return poly5_max_q(xa, xb, dw_max, mc * xa - l0, mc - sw, g_loc - mc)


def xtilde_retilt_pen(bl: Q, bh: Q, vl: Q, vh: Q, g_b: Q, g_v: Q, g_loc: Q) -> Q:
    """Exact rational max of `gB*(β - bLo) + gV*(v - vLo) - g_loc*((β² - bLo²) + (v - vLo))` on box."""
    pb = max(Q(0), (g_b - g_loc * (bl + bh)) * (bh - bl))
    if g_loc > 0:
        b_star = g_b / (2 * g_loc)
        if bl <= b_star <= bh:
            pb = max(pb, g_b * (b_star - bl) - g_loc * (b_star * b_star - bl * bl))
    pv = max(Q(0), (g_v - g_loc) * (vh - vl))
    return pb + pv


def xtilde_flat_max_x(d0_flat: Q, m_q: Q, g_loc: Q, dw_max: Q, u_need: Q) -> Q:
    """Largest `xb >= 0` where `m*(x - dw) - d0_flat + g_loc*dw <= u_need` for all `x <= xb`."""
    rhs = u_need + d0_flat
    if rhs <= 0:
        return Q(0)
    if g_loc >= m_q and g_loc > 0:
        x1 = rhs / g_loc
        if x1 <= dw_max:
            return x1
        return (rhs - (g_loc - m_q) * dw_max) / m_q if m_q > 0 else Q(1)
    return rhs / m_q if m_q > 0 else Q(1)


# ---------------------------------------------------------------------------
# 5. Reusable `Cuts/DC` (`directC`) & `Cuts/EX` (`freeBox`) shard emitters
# ---------------------------------------------------------------------------

def emit_dc_shard(bl: Q, bh: Q, vl: Q, vh: Q, overwrite: bool = False) -> tuple[str, Q, Q, Q] | None:
    """Emit pure-`Init` `YuQ9.Interior.Fourier.Cuts.DC.{slug}.lean` (`checkDirectCLb`)."""
    nm = box_slug(bl, bh, vl, vh)
    mod = f"YuQ9.Interior.Fourier.Cuts.DC.{nm}"
    out_p = mod_to_src(mod)
    out_p.parent.mkdir(parents=True, exist_ok=True)
    if out_p.exists() and not overwrite:
        t = out_p.read_text()
        def _pq(label: str) -> Q:
            m = re.search(rf"def {label} : QPair := \(\(?(-?\d+)\)?,\s*(\d+)\)", t)
            assert m, f"bad DC file {out_p} ({label})"
            return Q(int(m.group(1)), int(m.group(2)))
        return mod, _pq("d0Q"), _pq("gBQ"), _pq("gVQ")
    d0, g_b, g_v, _excl, cert = E.extract_direct_c(bl, bh, vl, vh)
    if cert is None:
        return None
    uc = "true" if cert.get("useCubic", False) else "false"
    lines = [
        "import YuQ9.Interior.Fourier.EvalHelper",
        "set_option autoImplicit false",
        f"namespace {mod}",
        "open YuQ9.Cert.FourierEval YuQ9.Interior.Fourier.EvalHelper",
        f"def bLoQ : QPair := {q_lean(bl)}",
        f"def bHiQ : QPair := {q_lean(bh)}",
        f"def vLoQ : QPair := {q_lean(vl)}",
        f"def cert : DirectCCert := {{ a := {q_lean(cert['a'])}, b := {q_lean(cert['b'])}, "
        f"s := {q_lean(cert['s'])}, nPanels := {cert['nPanels']}, nK := {cert['nK']}, useCubic := {uc} }}",
        f"def d0Q : QPair := {q_lean(d0)}",
        f"def gBQ : QPair := {q_lean(g_b)}",
        f"def gVQ : QPair := {q_lean(g_v)}",
        "set_option maxHeartbeats 4000000 in",
        "theorem ok : checkDirectCLb bLoQ bHiQ vLoQ cert d0Q gBQ gVQ = true := by decide +kernel",
        f"end {mod}",
    ]
    out_p.write_text("\n".join(lines) + "\n")
    return mod, d0, g_b, g_v


# ---------------------------------------------------------------------------
# 6. Fast pure-`Init` slope-free `Cuts/FX` (`FastCoupledEval`) extractor
# ---------------------------------------------------------------------------

def _eval_free_pair_exact(
    bl: Q, bh: Q, vl: Q, xa: Q, xb: Q, d0: Q, d1: Q, s_q: Q, kind: str = "sym",
    s_neg_q: Q | None = None, ds_q: Q | None = None, bits: int = 14,
) -> tuple[Q, Q, Q] | None:
    """Compute conservative `Ball96`-matching `(l0Q, swQ, cwQ)` for a pure `.free` side pair."""
    bl_a, bh_a, vl_a = map(W1D.q_to_arb, (bl, bh, vl))
    xa_a, xb_a, d0_a, d1_a = map(W1D.q_to_arb, (xa, xb, d0, d1))
    w_lo = bl_a * bl_a + vl_a + xa_a
    two_b4 = 2 * (bh_a ** 4)
    min_bx = xb_a if bool(xb_a <= bh_a * bh_a) else bh_a * bh_a
    c_oth = 12 * bh_a * bh_a + 2 * min_bx
    m_raw = bh_a + xb_a.sqrt()
    if float(m_raw.upper()) > float((2 * bh_a).upper()):
        m_raw = 2 * bh_a
    # Safety buffer against Ball96 `nK=3` quadrature tail vs exact arb (`~1e-4` upward on mUb/cA!)
    if kind == "sym":
        u_lo = w_lo - d1_a
        if float(u_lo.lower()) <= 0.03:
            return None
        d_hi = arb((m_raw / u_lo.sqrt()).upper())
        if float(d_hi.upper()) >= 0.99:
            return None
        s_a = W1D.q_to_arb(s_q)
        c_a = W1D.A0_A + W1D.A_free_arb(d_hi, s_a)
        m_u = W1D.M_free_arb(d_hi, s_a)
        up, um = w_lo + d0_a, w_lo - d0_a
        if float(um.lower()) <= 0.02:
            return None
        c_a_hi = arb(c_a.upper())
        m_u_hi = arb(m_u.upper())
        # Strict convexity check matching `fPow52ConvexOk` (`15 * sqrt(u) > 8 * cA`)
        if float((arb(15) * um.sqrt() - arb(8) * c_a_hi).lower()) <= 1e-4:
            return None
        lp = up * up * (up.sqrt() - c_a_hi) / m_u_hi
        lm = um * um * (um.sqrt() - c_a_hi) / m_u_hi
        fp = up * (arb(5) / 2 * up.sqrt() - 2 * c_a_hi) / m_u_hi
        fm = um * (arb(5) / 2 * um.sqrt() - 2 * c_a_hi) / m_u_hi
        if float((fp + fm).lower()) < 0:
            return None
        l0_q = floor_dyad(lp + lm - two_b4, bits=bits, slack=6)
        sw_q = floor_dyad(fp + fm, bits=bits, slack=6)
        cw_q = ceil_dyad(c_oth, bits=bits, slack=3)
        return l0_q, sw_q, cw_q
    if kind == "rect":
        wp = w_lo + d0_a
        wm = w_lo - d1_a
        if float(wm.lower()) <= 0.005:
            return None
        d_hi_p = arb((m_raw / wp.sqrt()).upper())
        if float(d_hi_p.upper()) >= 0.99:
            return None
        s_a = W1D.q_to_arb(s_q)
        c_ap = arb((W1D.A0_A + W1D.A_free_arb(d_hi_p, s_a)).upper())
        m_up = arb(W1D.M_free_arb(d_hi_p, s_a).upper())
        lp, fpp = arb(0), arb(0)
        if float((arb(15) * wp.sqrt() - arb(8) * c_ap).lower()) > 1e-4:
            slope_p = wp * (arb(5) / 2 * wp.sqrt() - 2 * c_ap) / m_up
            if float(slope_p.lower()) > 1e-4:
                lp = wp * wp * (wp.sqrt() - c_ap) / m_up
                fpp = slope_p
        lm, fpm = arb(0), arb(0)
        if s_neg_q is not None and float(wm.lower()) > 0.05:
            d_hi_m = arb((m_raw / wm.sqrt()).upper())
            if float(d_hi_m.upper()) < 0.99:
                sm_a = W1D.q_to_arb(s_neg_q)
                c_am = arb((W1D.A0_A + W1D.A_free_arb(d_hi_m, sm_a)).upper())
                m_um = arb(W1D.M_free_arb(d_hi_m, sm_a).upper())
                if float((arb(15) * wm.sqrt() - arb(8) * c_am).lower()) > 1e-4:
                    slope_m = wm * (arb(5) / 2 * wm.sqrt() - 2 * c_am) / m_um
                    if float(slope_m.lower()) > 1e-4:
                        lm = wm * wm * (wm.sqrt() - c_am) / m_um
                        fpm = slope_m
        l0_q = floor_dyad(lp + lm - two_b4, bits=bits, slack=8)
        sw_q = floor_dyad(fpp + fpm, bits=bits, slack=8)
        cw_q = ceil_dyad(c_oth, bits=bits, slack=3)
        return l0_q, sw_q, cw_q
    if kind == "mbig0":
        assert s_neg_q is not None and ds_q is not None
        return None
    return None


def compute_dmax_q(bl: Q, vl: Q, vh: Q, xa: Q, xb: Q, bits: int = 10) -> Q:
    w_lo = W1D.q_to_arb(bl) ** 2 + W1D.q_to_arb(vl) + W1D.q_to_arb(xa)
    d1 = 2 * (W1D.q_to_arb(vh) * W1D.q_to_arb(xb)).sqrt()
    d2 = arb(1) - w_lo
    dm = d1 if float(d1.upper()) <= float(d2.upper()) else d2
    if float(dm.upper()) <= 0:
        return Q(0)
    return ceil_dyad(dm, bits=bits, slack=1)


def extract_fx_free_dpanels(
    bl: Q, bh: Q, vl: Q, vh: Q, xa: Q, xb: Q,
    m_q: Q, g_loc: Q, u_need: Q, d0_flat: Q = Q(0),
) -> list[dict[str, Any]] | None:
    """Decompose `[0, d_max]` on `x̃ ∈ [xa, xb]` into a MINIMAL list of pure-`.free` `sym`/`rect` panels."""
    dw_max = (bh * bh - bl * bl) + (vh - vl)
    if float(bl * bl + vl + xa) >= 1.0:
        return [{"kind": "overOne", "d0": Q(0), "d1": Q(0)}]
    d_max = compute_dmax_q(bl, vl, vh, xa, xb, bits=10)
    # Note `rect` needs `wm = wLo - d1 > 0`, so clip to `< wLo` (which always holds when `d_max <= 1 - wLo` & `wLo > 0.5`).
    if float(bl * bl + vl + xa - d_max) <= 0.01:
        return None
    # Check flat trivial bound
    flat_v = poly5_max_q(xa, xb, dw_max, m_q * xa - d0_flat, m_q, g_loc - m_q)
    if flat_v <= u_need:
        return [{"kind": "flat", "d0": Q(0), "d1": d_max}]

    s_cands = [Q(k, 1000) for k in (25, 35, 45, 55, 70, 90, 115, 145, 180, 220)]
    def best_rect_at(d0_q: Q, d1_q: Q) -> dict[str, Any] | None:
        best = None
        for sq in s_cands:
            r = _eval_free_pair_exact(bl, bh, vl, xa, xb, d0_q, d1_q, sq, kind="rect", s_neg_q=None)
            if r is None:
                continue
            v = xtilde_poly5_val(xa, xb, dw_max, m_q, g_loc, r[0], r[1], r[2])
            if v <= u_need and (best is None or v < best[0]):
                best = (v, r, sq)
        if best is None:
            return None
        _, (l0, sw, cw), sq = best
        return {"kind": "rect", "d0": d0_q, "d1": d1_q, "sP": sq, "nkP": 3, "sM": Q(2, 1), "nkM": 1,
                "l0": l0, "sw": sw, "cw": cw}

    def best_sym_at(d0_q: Q, d1_q: Q) -> dict[str, Any] | None:
        best = None
        for sq in s_cands:
            r = _eval_free_pair_exact(bl, bh, vl, xa, xb, d0_q, d1_q, sq, kind="sym")
            if r is None:
                continue
            v = xtilde_poly5_val(xa, xb, dw_max, m_q, g_loc, r[0], r[1], r[2])
            if v <= u_need and (best is None or v < best[0]):
                best = (v, r, sq)
        if best is None:
            return None
        _, (l0, sw, cw), sq = best
        return {"kind": "sym", "d0": d0_q, "d1": d1_q, "s": sq, "nK": 3, "l0": l0, "sw": sw, "cw": cw}

    # 1. Peel the entire upper `rect` tail `[d_cut, d_max]` using binary search on `d_cut`!
    tail_dp = best_rect_at(Q(0), d_max)
    if tail_dp is not None:
        return [tail_dp]
    top_dp = best_rect_at(d_max, d_max)
    d_cut = d_max
    if top_dp is not None:
        lo, hi = Q(0), d_max
        best_tail = None
        for _ in range(9):
            mid = Q(math.ceil(float((lo + hi) / 2) * 512), 512)
            mid = min(max(mid, Q(1, 512)), d_max)
            dp = best_rect_at(mid, d_max)
            if dp is not None:
                best_tail = dp
                hi = mid
                d_cut = mid
            else:
                lo = mid
        tail_list = [best_tail] if best_tail is not None else []
    else:
        tail_list = []

    # 2. Greedily tile `[0, d_cut]` with the widest possible pure-`.free` `sym` panels!
    head_list: list[dict[str, Any]] = []
    cur = Q(0)
    guard = 0
    while cur < d_cut:
        guard += 1
        if guard > 14:
            return None
        dp_all = best_sym_at(cur, d_cut)
        if dp_all is not None:
            head_list.append(dp_all)
            cur = d_cut
            break
        # Greedy binary search for largest step `[cur, nxt]`
        lo_f, hi_f = float(cur), float(d_cut)
        best_dp = None
        for _ in range(8):
            mid_q = Q(math.floor(0.5 * (lo_f + hi_f) * 512), 512)
            if mid_q <= cur:
                break
            dp = best_sym_at(cur, mid_q)
            if dp is not None:
                best_dp = dp
                lo_f = float(mid_q)
            else:
                hi_f = float(mid_q)
        if best_dp is None:
            return None
        head_list.append(best_dp)
        cur = best_dp["d1"]
    return head_list + tail_list


def emit_fx_dpanel_shard(
    mod_name: str, bl: Q, bh: Q, vl: Q, xa: Q, xb: Q, dp: dict[str, Any],
) -> str:
    """Write a standalone pure-`Init` `FastCoupledEval` witness shard `<mod_name>.lean`."""
    p = mod_to_src(mod_name)
    p.parent.mkdir(parents=True, exist_ok=True)
    kind = dp["kind"]
    bLo_s, bHi_s, vLo_s = q_lean(bl), q_lean(bh), q_lean(vl)
    xa_s, xb_s = q_lean(xa), q_lean(xb)
    d0_s, d1_s = q_lean(dp["d0"]), q_lean(dp["d1"])
    l0_s, sw_s, cw_s = q_lean(dp["l0"]), q_lean(dp["sw"]), q_lean(dp["cw"])
    if kind == "sym":
        expr = (f"checkFtildeSymBounds {bLo_s} {bHi_s} {vLo_s} {xa_s} {xb_s} {d0_s} {d1_s} "
                f"(.free {q_lean(dp['s'])} {dp['nK']}) {l0_s} {sw_s} {cw_s}")
    elif kind == "rect":
        expr = (f"checkFtildeRectBounds {bLo_s} {bHi_s} {vLo_s} {xa_s} {xb_s} {d0_s} {d1_s} "
                f"(.free {q_lean(dp['sP'])} {dp['nkP']}) (.free {q_lean(dp['sM'])} {dp['nkM']}) "
                f"{l0_s} {sw_s} {cw_s}")
    elif kind == "mbig0":
        expr = (f"checkFtildeMbig0SliceBounds {bLo_s} {bHi_s} {vLo_s} {xa_s} {xb_s} {d0_s} {d1_s} "
                f"{q_lean(dp['tLo'])} {q_lean(dp['tHi'])} {q_lean(dp['ds'])} "
                f"{q_lean(dp['sP'])} {q_lean(dp['sM'])} {dp['nkP']} {dp['nkM']} "
                f"{l0_s} {sw_s} {cw_s}")
    else:
        raise ValueError(f"Unsupported FX dPanel kind: {kind}")
    lines = [
        "import YuQ9.Interior.Fourier.FastCoupledEval",
        "set_option autoImplicit false",
        f"namespace {mod_name}",
        "open YuQ9.Cert.FourierEval YuQ9.Interior.Fourier.FastCoupled",
        f"def l0Q : QPair := {l0_s}",
        f"def swQ : QPair := {sw_s}",
        f"def cwQ : QPair := {cw_s}",
        "set_option maxHeartbeats 8000000 in",
        f"theorem ok : {expr} = true := by decide +kernel",
        f"end {mod_name}",
    ]
    p.write_text("\n".join(lines) + "\n")
    return mod_name


def emit_s4_side_shard(
    bl: Q, bh: Q, v_min: Q, v_max: Q, amax: Q, excl: bool = False,
    overwrite: bool = False,
) -> tuple[str, dict[str, Any]] | None:
    """Emit a deduplicated cached single-side `S4Lagrange` shard `YuQ9.Interior.Fourier.Cuts.S4S.*`."""
    tag = "EX" if excl else "SC"
    if excl:
        nm = f"{tag}_B{q_slug(bl)}_V{q_slug(v_min)}_A{q_slug(amax)}"
    else:
        nm = f"{tag}_B{q_slug(bl)}_{q_slug(bh)}_V{q_slug(v_min)}_{q_slug(v_max)}_A{q_slug(amax)}"
    mod = f"YuQ9.Interior.Fourier.Cuts.S4S.{nm}"
    out_p = mod_to_src(mod)
    out_p.parent.mkdir(parents=True, exist_ok=True)
    if out_p.exists() and not overwrite:
        return mod, {"cached": True}
    bl_a, bh_a = W1D.q_to_arb(bl), W1D.q_to_arb(bh)
    vm_a, vx_a, am_a = W1D.q_to_arb(v_min), W1D.q_to_arb(v_max), W1D.q_to_arb(amax)
    sp_v, wit = W1D._hint_s4_lagrange_cached(float(bl), float(v_min), float(amax), lam_cap=65)
    if wit is None:
        return None
    res = E.extract_s4_side_witness(bl_a, bh_a, vm_a, vx_a, am_a, wit)
    if res is None:
        return None
    status, spec, s0_q, s1_q, use_cap, vals = res
    spec_str = E.emit_s4_spec(spec)
    if status == "excluded" or excl:
        if status != "excluded":
            return None
        lines = [
            "import YuQ9.Interior.Fourier.FastCoupledEval",
            "set_option autoImplicit false",
            f"namespace {mod}",
            "open YuQ9.Cert.FourierEval YuQ9.Interior.Fourier.FastCoupled",
            f"def spec : S4ModelSpec := {spec_str}",
            "set_option maxHeartbeats 16000000 in",
            f"theorem ok : checkS4SideExclBox {q_lean(bl)} {q_lean(v_min)} {q_lean(amax)} spec = true := by decide +kernel",
            f"end {mod}",
        ]
        out_p.write_text("\n".join(lines) + "\n")
        return mod, {"excl": True, "spec": spec}
    # Lower-bound cached witness: `(s0_lb, k0_ub, c_sec_ub)` with `mu_tilt_lb = v_min^2 * mu / c_sec_ub`
    s0_lb, k0_ub, c_sec_ub = vals
    mu_q = wit[0]
    mu_tilt_lb = vm_a * vm_a * W1D.q_to_arb(mu_q) / c_sec_ub if float(c_sec_ub.upper()) > 0 else arb(0)
    flat_lb_q = floor_dyad(vm_a * vm_a * s0_lb, bits=16, slack=8)
    k0_ub_q = ceil_dyad(k0_ub, bits=16, slack=8)
    csec_ub_q = ceil_dyad(c_sec_ub, bits=16, slack=8)
    mu_lb_q = floor_dyad(mu_tilt_lb, bits=16, slack=8)
    uc = "true" if use_cap else "false"
    lines = [
        "import YuQ9.Interior.Fourier.FastCoupledEval",
        "set_option autoImplicit false",
        f"namespace {mod}",
        "open YuQ9.Cert.FourierEval YuQ9.Interior.Fourier.FastCoupled",
        f"def spec : S4ModelSpec := {spec_str}",
        f"def s0Q : QPair := {q_lean(s0_q)}",
        f"def s1Q : QPair := {q_lean(s1_q)}",
        f"def useCapS1 : Bool := {uc}",
        f"def flatLbQ : QPair := {q_lean(flat_lb_q)}",
        f"def k0UbQ : QPair := {q_lean(k0_ub_q)}",
        f"def cSecUbQ : QPair := {q_lean(csec_ub_q)}",
        f"def muTiltLbQ : QPair := {q_lean(mu_lb_q)}",
        "set_option maxHeartbeats 16000000 in",
        f"theorem ok : checkS4SideCache {q_lean(bl)} {q_lean(bh)} {q_lean(v_min)} {q_lean(v_max)} {q_lean(amax)} "
        "spec s0Q s1Q useCapS1 flatLbQ k0UbQ cSecUbQ muTiltLbQ = true := by decide +kernel",
        f"end {mod}",
    ]
    out_p.write_text("\n".join(lines) + "\n")
    return mod, {"excl": False, "flatLb": flat_lb_q, "k0Ub": k0_ub_q, "cSecUb": csec_ub_q, "muTiltLb": mu_lb_q}


def emit_batch_manifest(
    inv: dict[str, Any], kind: str, slabs: list[int] | None,
    manifest_out: Path, num_workers: int = 1, worker_id: int = 0,
    emit_files: bool = False,
) -> dict[str, Any]:
    """Emit deterministic deduplicated cloudtop shard manifest for `d0` (`4,095`) / `w1d` (`583`) / `all`."""
    uniq_boxes: dict[tuple[str, str, str, str, str], set[int]] = defaultdict(set)
    for s_str, slots in inv["per_slab_slots"].items():
        si = int(s_str)
        if slabs is not None and si not in slabs:
            continue
        for item in slots:
            bl_s, bh_s, vl_s, vh_s, wt, tag = item
            if kind == "d0" and tag != "d0":
                continue
            if kind == "w1d" and tag != "w1d":
                continue
            if kind == "coupled" and tag in ("d0", "w1d"):
                continue
            uniq_boxes[(bl_s, bh_s, vl_s, vh_s, tag)].add(si)
    keys = sorted(uniq_boxes.keys())
    assigned = [k for idx, k in enumerate(keys) if idx % num_workers == worker_id]
    entries = []
    emitted_mods: list[str] = []
    for bl_s, bh_s, vl_s, vh_s, tag in assigned:
        bl, bh, vl, vh = Q(bl_s), Q(bh_s), Q(vl_s), Q(vh_s)
        sl = box_slug(bl, bh, vl, vh)
        rec = {
            "slug": sl, "tag": tag,
            "B": [bl_s, bh_s], "V": [vl_s, vh_s],
            "slabs": sorted(uniq_boxes[(bl_s, bh_s, vl_s, vh_s, tag)]),
        }
        if emit_files and tag == "d0":
            res = emit_dc_shard(bl, bh, vl, vh)
            if res is not None:
                rec["mod"] = res[0]
                rec["d0"] = str(res[1])
                emitted_mods.append(res[0])
        entries.append(rec)
    out = {
        "kind": kind, "slabs": slabs,
        "total_unique": len(keys),
        "worker_id": worker_id, "num_workers": num_workers,
        "assigned_count": len(assigned),
        "emitted_count": len(emitted_mods),
        "entries": entries,
    }
    manifest_out.parent.mkdir(parents=True, exist_ok=True)
    manifest_out.write_text(json.dumps(out, indent=1))
    return out


def main() -> int:
    ap = argparse.ArgumentParser(description="Interior Fourier witness extractor (Track D4).")
    ap.add_argument("--inventory", action="store_true", help="Scan q9_cover.json.gz & print deduplicated inventory.")
    ap.add_argument("--out-json", type=str, default="", help="Write inventory JSON to this path.")
    ap.add_argument("--audit-excls", action="store_true", help="Extract & verify all 93/93 unique fourier_w1d excl boxes.")
    ap.add_argument("--gen-excls", action="store_true", help="Regenerate YuQ9/Interior/Fourier/Excl/E00..E92.lean.")
    ap.add_argument("--emit-batch", type=str, default="",
                    help="Emit deduplicated worker-ready manifest (`d0`, `w1d`, `coupled`, or `all`).")
    ap.add_argument("--slabs", type=str, default="", help="Comma-separated slab IDs (default: all 37 slabs).")
    ap.add_argument("--inv-cache", type=str, default="", help="Optional cached inventory JSON path.")
    ap.add_argument("--num-workers", type=int, default=1, help="Cloudtop worker pool size for shard partitioning.")
    ap.add_argument("--worker-id", type=int, default=0, help="0-based worker index inside pool.")
    ap.add_argument("--emit-lean", action="store_true", help="Also emit pure-Init `.lean` shards during --emit-batch.")
    ap.add_argument("--compile-existing", action="store_true", help="Incrementally compile any stale .olean under YuQ9/Interior/Fourier.")
    ap.add_argument("--jobs", type=int, default=4, help="Max concurrent lean jobs (capped at 4).")
    args = ap.parse_args()

    inv = None
    if args.inventory or args.audit_excls or args.gen_excls or args.emit_batch:
        if args.inv_cache and Path(args.inv_cache).exists():
            inv = json.loads(Path(args.inv_cache).read_text())
        else:
            inv = scan_cover_inventory()
        print(
            f"q9_cover.json.gz ({inv.get('num_slabs', len(inv.get('per_slab_slots', {})))} slabs): "
            f"excl_boxes={len(inv['excl_boxes'])} ({inv.get('total_excl_leaves', '?')} leaves), "
            f"cut_groups={len(inv['cut_groups'])} ({inv.get('total_cut_leaves', '?')} leaves)"
        )
        if args.out_json and not args.emit_batch:
            Path(args.out_json).write_text(json.dumps(inv))
            print(f"Wrote {args.out_json}")
    if args.emit_batch:
        assert inv is not None
        slabs = [int(x) for x in args.slabs.split(",") if x.strip()] if args.slabs else None
        out_p = Path(args.out_json or f"/tmp/fourier_batch_{args.emit_batch}_w{args.worker_id}of{args.num_workers}.json")
        res = emit_batch_manifest(inv, args.emit_batch, slabs, out_p,
                                  args.num_workers, args.worker_id, emit_files=args.emit_lean)
        print(f"Batch `{args.emit_batch}`: total_unique={res['total_unique']} "
              f"worker {args.worker_id}/{args.num_workers} assigned={res['assigned_count']} "
              f"emitted={res['emitted_count']} -> {out_p}")
    if args.audit_excls:
        assert inv is not None
        ok = 0
        for ex in inv["excl_boxes"]:
            bl, bh, vl, vh = Q(ex["B"][0]), Q(ex["B"][1]), Q(ex["V"][0]), Q(ex["V"][1])
            hit = False
            for nb, nv in [(1, 1), (2, 1), (1, 2), (2, 2), (4, 2), (2, 4), (4, 4)]:
                bc = [bl + (bh - bl) * Q(i + 1, nb) for i in range(nb)]
                vc = [vl + (vh - vl) * Q(j + 1, nv) for j in range(nv)]
                if all(
                    try_fast_excl_cell(
                        bl if i == 0 else bc[i - 1], bc[i],
                        vl if j == 0 else vc[j - 1], vc[j],
                    ) is not None
                    for i in range(nb) for j in range(nv)
                ):
                    hit = True
                    break
            assert hit, f"Failed excl check: {ex}"
            ok += 1
        print(f"AUDIT EXCL OK: {ok}/{len(inv['excl_boxes'])} unique boxes verified!")
    if args.gen_excls:
        assert inv is not None
        mods = generate_all_excl_shards(inv)
        print(f"Emitted {len(mods)} excl shards under YuQ9/Interior/Fourier/Excl/")
    if args.compile_existing:
        base = [
            "YuQ9.Interior.Fourier.EvalHelper",
            "YuQ9.Interior.Fourier.FreeBoxExclEval",
            "YuQ9.Interior.Fourier.Helper",
            "YuQ9.Interior.Fourier.FreeBoxExclSound",
        ]
        compile_batch(base, jobs=2)
        leaf_mods = sorted(
            "YuQ9.Interior.Fourier." + ".".join(p.relative_to(OUT_ROOT).with_suffix("").parts)
            for p in OUT_ROOT.rglob("*.lean")
            if p.parent != OUT_ROOT and p.stem not in ("C0", "R0W", "C01W", "C00W", "C10W", "R1W")
        )
        compile_batch(leaf_mods, jobs=args.jobs)
        hubs = [
            "YuQ9.Interior.Fourier.S35.C0",
            "YuQ9.Interior.Fourier.S01.R0W",
            "YuQ9.Interior.Fourier.S01.C01W",
            "YuQ9.Interior.Fourier.S01.C00W",
            "YuQ9.Interior.Fourier.S01.C10W",
            "YuQ9.Interior.Fourier.S01.R1W",
        ]
        compile_batch([m for m in hubs if mod_to_src(m).exists()], jobs=args.jobs)
        tops = [
            "YuQ9.Interior.Fourier.Excl",
            "YuQ9.Interior.Fourier.Slab00",
            "YuQ9.Interior.Fourier.Slab01",
            "YuQ9.Interior.Fourier.Slab35",
            "YuQ9.Interior.Fourier.Slab34Excl",
            "YuQ9.Interior.Fourier.Slab34D0",
            "YuQ9.Interior.Fourier.Slab34W1dFast",
        ]
        compile_batch([m for m in tops if mod_to_src(m).exists()], jobs=2)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
