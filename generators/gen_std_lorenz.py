#!/usr/bin/env python3
# Copyright 2026 Google LLC
# Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
"""Generate Pure-Init Sharded Standard-Leaf Lorenz Discharge (`Slab{K}StdLorenzC*.lean` + `Slab{K}StdLorenz.lean`).

Reuses ALREADY-COMPILED `Slab{K}EllSummaries.olean` + `Slab{K}EllLorenz.olean` (`0.0` slack, ZERO rebuilds
of any `EllU1D*` / `EllUb1*` shard!) and `Slab{K}DataL*.olean` + `Slab{K}DataGrid.olean` to discharge
`Slab{K}StdLorenzHyp` strictly parameterized on `EllAnchorTwoPtHyp` (`[propext, Classical.choice, Quot.sound]`).

Three-level `isSubseq` filtering (`shard (~65) ⊆ group (~400) ⊆ file (~1050) ⊆ global`) keeps every
pure-`Init` check shard `Slab{K}StdLorenzC{fi:02d}.lean` fast (`~1-2 min`, `< 2.5 GiB` RAM) even on
`14,804`-leaf slabs.
"""
from __future__ import annotations

import argparse
import os
import re
import subprocess
import tempfile
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
INT_DIR = Path(os.environ.get("GEN_STD_LORENZ_INT_DIR", str(ROOT / "YuQ9" / "Interior")))
LEAN_BIN = os.path.expanduser("~/.elan/toolchains/leanprover--lean4---v4.33.1/bin/lean")
LP_INIT = ":".join([
    str(ROOT / ".lake" / "build" / "lib" / "lean"),
    os.path.expanduser("~/.elan/toolchains/leanprover--lean4---v4.33.1/lib/lean"),
])

SUBSEQ_HELPERS = """private def eqQVal (a b : YuQ9.Ell.SOSChannelEval.QVal) : Bool :=
  decide (a.num = b.num) && decide (a.den = b.den)

private theorem eqQVal_eq {a b : YuQ9.Ell.SOSChannelEval.QVal} (h : eqQVal a b = true) : a = b := by
  cases a; cases b
  simp only [eqQVal, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨rfl, rfl⟩; rfl

def eqU1D (a b : U1DSummary) : Bool :=
  eqQVal a.rAnc b.rAnc && eqQVal a.mu b.mu && eqQVal a.tau b.tau && eqQVal a.uBound b.uBound

theorem eqU1D_eq {a b : U1DSummary} (h : eqU1D a b = true) : a = b := by
  cases a; cases b
  simp only [eqU1D, Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
  rw [eqQVal_eq h1, eqQVal_eq h2, eqQVal_eq h3, eqQVal_eq h4]

def eqUb1 (a b : Ub1Summary) : Bool :=
  eqQVal a.rAnc b.rAnc && eqQVal a.bLo b.bLo && eqQVal a.bHi b.bHi &&
  eqQVal a.tau b.tau && eqQVal a.uBound b.uBound

theorem eqUb1_eq {a b : Ub1Summary} (h : eqUb1 a b = true) : a = b := by
  cases a; cases b
  simp only [eqUb1, Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
  rw [eqQVal_eq h1, eqQVal_eq h2, eqQVal_eq h3, eqQVal_eq h4, eqQVal_eq h5]

def isSubseq {α : Type} (eq : α → α → Bool) : List α → List α → Bool
  | [], _ => true
  | _ :: _, [] => false
  | x :: xs, y :: ys =>
    if eq x y then isSubseq eq xs ys else isSubseq eq (x :: xs) ys

theorem mem_of_isSubseq {α : Type} {eq : α → α → Bool}
    (heq : ∀ {a b}, eq a b = true → a = b) :
    ∀ {xs ys : List α}, isSubseq eq xs ys = true → ∀ {z : α}, z ∈ xs → z ∈ ys
  | [], _, _, _, hz => by cases hz
  | _ :: _, [], h, _, _ => by cases h
  | x :: xs, y :: ys, h, z, hz => by
    unfold isSubseq at h
    cases hxy : eq x y with
    | true =>
      rw [hxy] at h; simp only [↓reduceIte] at h
      have hxe : x = y := heq hxy
      cases hz with
      | head => rw [hxe]; exact List.Mem.head _
      | tail _ hz' => exact List.Mem.tail _ (mem_of_isSubseq heq h hz')
    | false =>
      rw [hxy] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
      exact List.Mem.tail _ (mem_of_isSubseq heq h hz)
"""


def parse_datal_groups(tag: str) -> list[tuple[int, list[str]]]:
    grid_txt = (INT_DIR / f"{tag}DataGrid.lean").read_text()
    g_idxs = [int(m) for m in re.findall(rf"^import YuQ9\.Interior\.{tag}DataL(\d+)$", grid_txt, re.M)]
    assert g_idxs, f"No DataL* imports found in {tag}DataGrid.lean"
    groups: list[tuple[int, list[str]]] = []
    all_from_l: list[str] = []
    for g in g_idxs:
        ltxt = (INT_DIR / f"{tag}DataL{g:02d}.lean").read_text()
        snames = re.findall(r"^def (shard_S\d+) : List CertLeafData :=", ltxt, re.M)
        assert snames, f"No shard_S* defs in {tag}DataL{g:02d}.lean"
        groups.append((g, snames))
        all_from_l.extend(snames)
    m_ls = re.search(r"def leafShards\s*:\s*List \(List CertLeafData\)\s*:=\s*\[(.*?)\]", grid_txt, re.S)
    assert m_ls, f"Missing leafShards in {tag}DataGrid.lean"
    grid_snames = [x.strip() for x in m_ls.group(1).split(",") if x.strip()]
    assert all_from_l == grid_snames, f"Shard mismatch between DataL* ({len(all_from_l)}) and DataGrid ({len(grid_snames)})"
    return groups


def extract_std_shard_summaries(
    slab_k: int, groups: list[tuple[int, list[str]]], groups_per_file: int
) -> tuple[list[str], list[str], list[list[int]], list[list[int]]]:
    """Run one ultra-fast Lean `#eval` returning the global `u1d` / `ub1` literals AND exact sorted
    index sets used by each individual shard `si`, with per-shard `checkShardsLorenzFull` self-check."""
    tag = f"Slab{slab_k:02d}"
    n_shards = sum(len(s) for _, s in groups)

    eval_code = f"""import YuQ9.Interior.{tag}EllSummaries
import YuQ9.Interior.{tag}DataGrid

set_option autoImplicit false

namespace YuQ9.Interior.StdLorEval{tag}
open YuQ9.Interior.EllAnchor YuQ9.Interior.LorenzAdapter

def qvLit (q : YuQ9.Ell.SOSChannelEval.QVal) : String := s!"⟨{{q.num}}, {{q.den}}⟩"
def u1dLit (s : U1DSummary) : String :=
  s!"⟨{{qvLit s.rAnc}}, {{qvLit s.mu}}, {{qvLit s.tau}}, {{qvLit s.uBound}}⟩"
def ub1Lit (s : Ub1Summary) : String :=
  s!"⟨{{qvLit s.rAnc}}, {{qvLit s.bLo}}, {{qvLit s.bHi}}, {{qvLit s.tau}}, {{qvLit s.uBound}}⟩"

#eval (do
  let u1dArr := {tag}EllSummaries.u1dArr
  let ub1Arr := {tag}EllSummaries.ub1Arr
  for i in List.range u1dArr.size do
    if h : i < u1dArr.size then IO.println ("U1|" ++ u1dLit u1dArr[i])
  for i in List.range ub1Arr.size do
    if h : i < ub1Arr.size then IO.println ("UB|" ++ ub1Lit ub1Arr[i])
  let findIdx {{α : Type}} (arr : Array α) (cmp : α → Int) (pred : α → Bool) : Option Nat :=
    let rec go : Nat → Nat → Nat → Option Nat
      | 0, _, _ => none
      | fuel + 1, lo, hi =>
        if hi ≤ lo then none
        else
          let mid := lo + (hi - lo) / 2
          if h : mid < arr.size then
            let x := arr[mid]
            let c := cmp x
            if c == 0 && pred x then some mid
            else if c < 0 then go fuel lo mid
            else if c > 0 then go fuel (mid + 1) hi
            else
              match go fuel lo mid with
              | some idx => some idx
              | none => go fuel (mid + 1) hi
          else none
    go 32 0 arr.size
  let shArr := {tag}Data.leafShards.toArray
  for si in List.range shArr.size do
    if hs : si < shArr.size then
      let sh := shArr[si]
      let mut idxs1 : Array Nat := #[]
      let mut idxsB : Array Nat := #[]
      for lf in sh do
        for u in lf.lorenz do
          let rHi := lf.box.rHi; let bLo := lf.box.bLo; let bHi := lf.box.bHi
          let muQ := YuQ9.Interior.LorenzAdapter.channelMuQ u.ch bLo bHi
          let tauQ := YuQ9.Interior.LorenzAdapter.rpToQVal u.tau
          let rhsQ := YuQ9.Interior.LorenzAdapter.rpToQVal u.rhs
          let pred1 := fun s => YuQ9.Cert.band (YuQ9.Interior.LorenzAdapter.summaryCoversCut rHi bLo bHi u s) (YuQ9.Ell.SOSChannelEval.qLe s.uBound rhsQ)
          match findIdx u1dArr (cmpU1DKey tauQ muQ) pred1 with
          | some idx => idxs1 := idxs1.push idx
          | none =>
            let predB := fun s => YuQ9.Cert.band (summaryCoversUb1 rHi bLo bHi u s) (YuQ9.Ell.SOSChannelEval.qLe s.uBound rhsQ)
            match findIdx ub1Arr (cmpUb1Key tauQ (YuQ9.Interior.LorenzAdapter.qIntToQVal bLo) (YuQ9.Interior.LorenzAdapter.qIntToQVal bHi)) predB with
            | some idx => idxsB := idxsB.push idx
            | none => throw (IO.userError s!"UNMATCHED std lorenz cut on lid={{lf.lid}}")
      -- Sort & dedup small per-shard index arrays (typically ~50 elems!)
      let s1 := (idxs1.qsort (· < ·)).foldl (fun acc x => if acc.back? == some x then acc else acc.push x) #[]
      let sB := (idxsB.qsort (· < ·)).foldl (fun acc x => if acc.back? == some x then acc else acc.push x) #[]
      let mut loc1 : Array U1DSummary := #[]
      for i in s1 do
        if h : i < u1dArr.size then loc1 := loc1.push u1dArr[i]
      let mut locB : Array Ub1Summary := #[]
      for i in sB do
        if h : i < ub1Arr.size then locB := locB.push ub1Arr[i]
      if !checkShardsLorenzFull loc1 locB [sh] then
        throw (IO.userError s!"SELF-CHECK FAILED on shard {{si}}")
      IO.println (s!"S1|{{si}}|" ++ String.intercalate "," (s1.toList.map toString))
      IO.println (s!"SB|{{si}}|" ++ String.intercalate "," (sB.toList.map toString))
  : IO Unit)
end YuQ9.Interior.StdLorEval{tag}
"""
    with tempfile.NamedTemporaryFile("w", suffix=".lean", delete=False) as tf:
        tf.write(eval_code)
        tpath = tf.name
    try:
        env = os.environ.copy()
        env["LEAN_PATH"] = os.environ.get("GEN_STD_LORENZ_LP", LP_INIT)
        proc = subprocess.run(
            [LEAN_BIN, "-j", "1", "-DElab.async=false", tpath],
            capture_output=True, text=True, env=env,
        )
        if proc.returncode != 0:
            raise RuntimeError(f"#eval failed for {tag} (rc={proc.returncode}):\n{proc.stdout[-2000:]}\n{proc.stderr[-2000:]}")
    finally:
        Path(tpath).unlink(missing_ok=True)

    u1_lits: list[str] = []
    ub_lits: list[str] = []
    s1_map: dict[int, list[int]] = {}
    sb_map: dict[int, list[int]] = {}
    for ln in proc.stdout.splitlines():
        if ln.startswith("U1|"):
            u1_lits.append(ln[3:])
        elif ln.startswith("UB|"):
            ub_lits.append(ln[3:])
        elif ln.startswith("S1|"):
            _, sis, rest = ln.split("|", 2)
            s1_map[int(sis)] = [int(x) for x in rest.split(",") if x]
        elif ln.startswith("SB|"):
            _, sis, rest = ln.split("|", 2)
            sb_map[int(sis)] = [int(x) for x in rest.split(",") if x]

    return (
        u1_lits,
        ub_lits,
        [s1_map.get(i, []) for i in range(n_shards)],
        [sb_map.get(i, []) for i in range(n_shards)],
    )


def generate_std_lorenz(slab_k: int, groups_per_file: int = 16, wrapper_only: bool = False) -> list[Path]:
    t0 = time.time()
    tag = f"Slab{slab_k:02d}"
    groups = parse_datal_groups(tag)
    n_groups = len(groups)
    n_files = (n_groups + groups_per_file - 1) // groups_per_file

    ell_txt = (INT_DIR / f"{tag}EllLorenz.lean").read_text()
    m_args = re.search(rf"theorem slab{slab_k:02d}_u1dArr_valid(.*?)\n    ∀ s ∈ {tag}EllSummaries", ell_txt, re.S)
    assert m_args, f"Could not parse anchor args in {tag}EllLorenz.lean"
    anchor_tags = re.findall(r"EllAnchorTwoPtHyp\s+\.(\w+)", m_args.group(1))
    assert anchor_tags, f"Empty anchor tags in {tag}EllLorenz.lean"
    anchor_params = " ".join(f"(hTP_{a} : EllAnchorTwoPtHyp .{a})" for a in anchor_tags)
    anchor_args = " ".join(f"hTP_{a}" for a in anchor_tags)

    u1_lits, ub_lits, sh_u1, sh_ub = extract_std_shard_summaries(slab_k, groups, groups_per_file)
    avg_sh = sum(len(x) for x in sh_u1) / max(1, len(sh_u1))
    print(
        f"[{tag} StdLorenz #eval] {time.time()-t0:.1f}s | shards={len(sh_u1)} groups={n_groups} ({n_files} files) | "
        f"avg_sh_u1d={avg_sh:.1f} max_sh_u1d={max(len(x) for x in sh_u1)} max_sh_ub1={max(len(x) for x in sh_ub)}",
        flush=True,
    )

    # Map each group to its global shard index span
    grp_spans: list[tuple[int, int]] = []
    cur = 0
    for _, snames in groups:
        grp_spans.append((cur, cur + len(snames)))
        cur += len(snames)

    written: list[Path] = []

    # 1. Pure-Init check shards: Slab{K}StdLorenzC{fi:02d}.lean
    if not wrapper_only:
      for fi in range(n_files):
        g_lo = fi * groups_per_file
        g_hi = min(n_groups, g_lo + groups_per_file)
        file_groups = groups[g_lo:g_hi]
        sh_lo = grp_spans[g_lo][0]
        sh_hi = grp_spans[g_hi - 1][1]
        f1_idxs = sorted(set(i for si in range(sh_lo, sh_hi) for i in sh_u1[si]))
        fb_idxs = sorted(set(i for si in range(sh_lo, sh_hi) for i in sh_ub[si]))

        cname = f"{tag}StdLorenzC{fi:02d}"
        lines = [
            f"import YuQ9.Interior.{tag}EllSummaries",
            *[f"import YuQ9.Interior.{tag}DataL{g:02d}" for g, _ in file_groups],
            "",
            f"/-! Pure-`Init` per-shard std-leaf Lorenz check shard `{cname}` (`DataL{file_groups[0][0]:02d}..DataL{file_groups[-1][0]:02d}`). -/",
            "",
            "set_option autoImplicit false",
            "set_option maxRecDepth 200000",
            "",
            f"namespace YuQ9.Interior.{cname}",
            "",
            "open YuQ9.Interior.EllAnchor YuQ9.Interior.LorenzAdapter",
            f"open YuQ9.Interior.{tag}Data",
            "",
            SUBSEQ_HELPERS,
            "def u1dFile : List U1DSummary := [",
            ",\n".join(f"  {u1_lits[i]}" for i in f1_idxs),
            "]",
            "",
            "def ub1File : List Ub1Summary := [",
            ",\n".join(f"  {ub_lits[i]}" for i in fb_idxs),
            "]",
            "",
            "set_option maxHeartbeats 1000000 in",
            f"theorem u1dFile_sub : isSubseq eqU1D u1dFile {tag}EllSummaries.u1dList = true := by",
            "  decide +kernel",
            "",
            "set_option maxHeartbeats 1000000 in",
            f"theorem ub1File_sub : isSubseq eqUb1 ub1File {tag}EllSummaries.ub1List = true := by",
            "  decide +kernel",
            "",
        ]
        for gi in range(g_lo, g_hi):
            _, snames = groups[gi]
            slo, shi = grp_spans[gi]
            g1_idxs = sorted(set(i for si in range(slo, shi) for i in sh_u1[si]))
            gb_idxs = sorted(set(i for si in range(slo, shi) for i in sh_ub[si]))
            lines.extend([
                f"def u1d_g{gi:03d} : List U1DSummary := [" + ", ".join(u1_lits[i] for i in g1_idxs) + "]",
                f"def ub1_g{gi:03d} : List Ub1Summary := [" + ", ".join(ub_lits[i] for i in gb_idxs) + "]",
                f"theorem u1d_g{gi:03d}_sub : isSubseq eqU1D u1d_g{gi:03d} u1dFile = true := by decide +kernel",
                f"theorem ub1_g{gi:03d}_sub : isSubseq eqUb1 ub1_g{gi:03d} ub1File = true := by decide +kernel",
            ])
            for off, sn in enumerate(snames):
                si = slo + off
                s_tag = sn.replace("shard_", "")
                lines.extend([
                    f"def u1d_{s_tag} : List U1DSummary := [" + ", ".join(u1_lits[i] for i in sh_u1[si]) + "]",
                    f"def ub1_{s_tag} : List Ub1Summary := [" + ", ".join(ub_lits[i] for i in sh_ub[si]) + "]",
                    f"theorem u1d_{s_tag}_sub : isSubseq eqU1D u1d_{s_tag} u1d_g{gi:03d} = true := by decide +kernel",
                    f"theorem ub1_{s_tag}_sub : isSubseq eqUb1 ub1_{s_tag} ub1_g{gi:03d} = true := by decide +kernel",
                    f"theorem std_ok_{s_tag} : checkShardsLorenzFull u1d_{s_tag}.toArray ub1_{s_tag}.toArray [{sn}] = true := by decide +kernel",
                ])
            lines.append("")
        lines.extend([f"end YuQ9.Interior.{cname}", ""])
        out_p = INT_DIR / f"{cname}.lean"
        out_p.write_text("\n".join(lines))
        written.append(out_p)

    # 2. Mathlib wrapper Slab{K}StdLorenz.lean
    mlines = [
        f"import YuQ9.Interior.{tag}EllLorenz",
        f"import YuQ9.Interior.{tag}DataGrid",
        *[f"import YuQ9.Interior.{tag}StdLorenzC{fi:02d}" for fi in range(n_files)],
        "",
        "/-!",
        f"# `YuQ9.Interior.{tag}StdLorenz`: Exact Zero-Slack Standard-Leaf Lorenz Discharge for {tag}",
        "",
        f"Discharges ALL `{sum(len(s) for _, s in groups)}` standard shards (`{tag}Data.leafShards`)",
        f"against `{tag}EllSummaries` (`0.0` slack!), strictly parameterized on `EllAnchorTwoPtHyp`.",
        "",
        "ZERO `sorry`, ZERO `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.",
        "-/",
        "",
        "set_option autoImplicit false",
        "",
        "namespace YuQ9.Interior",
        "",
        "open YuQ9.Cert.LeafPolyBridge (CertLeafData LorenzCutValid)",
        "open YuQ9.Interior.LorenzAdapter (U1DSummary U1DSummaryValid)",
        "open YuQ9.Interior.EllAnchor",
        f"open YuQ9.Interior.{tag}Data",
        "",
        "private theorem std_step {a b : List (List CertLeafData)}",
        "    (ha : ∀ sh ∈ a, ∀ lf ∈ sh, ∀ u ∈ lf.lorenz,",
        "      LorenzCutValid lf.box.rHi.toReal lf.box.bLo.toReal lf.box.bHi.toReal u)",
        "    (hb : ∀ sh ∈ b, ∀ lf ∈ sh, ∀ u ∈ lf.lorenz,",
        "      LorenzCutValid lf.box.rHi.toReal lf.box.bLo.toReal lf.box.bHi.toReal u) :",
        "    ∀ sh ∈ a ++ b, ∀ lf ∈ sh, ∀ u ∈ lf.lorenz,",
        "      LorenzCutValid lf.box.rHi.toReal lf.box.bLo.toReal lf.box.bHi.toReal u := by",
        "  intro sh hsh; rcases List.mem_append.mp hsh with h1 | h2",
        "  · exact ha sh h1",
        "  · exact hb sh h2",
        "",
        "private theorem std_cons {x : List CertLeafData} {xs : List (List CertLeafData)}",
        "    (hx : ∀ sh ∈ [x], ∀ lf ∈ sh, ∀ u ∈ lf.lorenz,",
        "      LorenzCutValid lf.box.rHi.toReal lf.box.bLo.toReal lf.box.bHi.toReal u)",
        "    (hxs : ∀ sh ∈ xs, ∀ lf ∈ sh, ∀ u ∈ lf.lorenz,",
        "      LorenzCutValid lf.box.rHi.toReal lf.box.bLo.toReal lf.box.bHi.toReal u) :",
        "    ∀ sh ∈ x :: xs, ∀ lf ∈ sh, ∀ u ∈ lf.lorenz,",
        "      LorenzCutValid lf.box.rHi.toReal lf.box.bLo.toReal lf.box.bHi.toReal u := by",
        "  intro sh hsh; rcases List.mem_cons.mp hsh with rfl | h2",
        "  · exact hx _ (List.mem_singleton_self _)",
        "  · exact hxs sh h2",
        "",
        "private theorem std_shard_ok {sh : List CertLeafData}",
        "    {u1g u1s : List U1DSummary} {ubg ubs : List Ub1Summary}",
        "    (h1 : ∀ s ∈ u1g, U1DSummaryValid s) (hB : ∀ s ∈ ubg, Ub1SummaryValid s)",
        "    (hsub1 : ∀ {s}, s ∈ u1s → s ∈ u1g) (hsubB : ∀ {s}, s ∈ ubs → s ∈ ubg)",
        "    (hok : checkShardsLorenzFull u1s.toArray ubs.toArray [sh] = true) :",
        "    ∀ s ∈ [sh], ∀ lf ∈ s, ∀ u ∈ lf.lorenz,",
        "      LorenzCutValid lf.box.rHi.toReal lf.box.bLo.toReal lf.box.bHi.toReal u :=",
        "  checkShardsLorenzFull_sound",
        "    (fun s hs => h1 s (hsub1 (by simpa only [List.toList_toArray] using hs)))",
        "    (fun s hs => hB s (hsubB (by simpa only [List.toList_toArray] using hs))) hok",
        "",
    ]

    for fi in range(n_files):
        cname = f"{tag}StdLorenzC{fi:02d}"
        g_lo = fi * groups_per_file
        g_hi = min(n_groups, g_lo + groups_per_file)
        f_snames = [sn for gi in range(g_lo, g_hi) for sn in groups[gi][1]]
        mlines.extend([
            "set_option maxRecDepth 200000 in",
            f"private theorem std_file_{fi:02d}",
            f"    (h1 : ∀ s ∈ {tag}EllSummaries.u1dList, U1DSummaryValid s)",
            f"    (hB : ∀ s ∈ {tag}EllSummaries.ub1List, Ub1SummaryValid s) :",
            f"    ∀ sh ∈ [{', '.join(f_snames)}], ∀ lf ∈ sh, ∀ u ∈ lf.lorenz,",
            "      LorenzCutValid lf.box.rHi.toReal lf.box.bLo.toReal lf.box.bHi.toReal u := by",
            f"  have h1F : ∀ s ∈ {cname}.u1dFile, U1DSummaryValid s :=",
            f"    fun s hs => h1 s ({cname}.mem_of_isSubseq {cname}.eqU1D_eq {cname}.u1dFile_sub hs)",
            f"  have hBF : ∀ s ∈ {cname}.ub1File, Ub1SummaryValid s :=",
            f"    fun s hs => hB s ({cname}.mem_of_isSubseq {cname}.eqUb1_eq {cname}.ub1File_sub hs)",
        ])
        for gi in range(g_lo, g_hi):
            _, snames = groups[gi]
            mlines.extend([
                f"  have h1G{gi:03d} : ∀ s ∈ {cname}.u1d_g{gi:03d}, U1DSummaryValid s :=",
                f"    fun s hs => h1F s ({cname}.mem_of_isSubseq {cname}.eqU1D_eq {cname}.u1d_g{gi:03d}_sub hs)",
                f"  have hBG{gi:03d} : ∀ s ∈ {cname}.ub1_g{gi:03d}, Ub1SummaryValid s :=",
                f"    fun s hs => hBF s ({cname}.mem_of_isSubseq {cname}.eqUb1_eq {cname}.ub1_g{gi:03d}_sub hs)",
                f"  have hg{gi:03d} : ∀ sh ∈ [{', '.join(snames)}], ∀ lf ∈ sh, ∀ u ∈ lf.lorenz,",
                "      LorenzCutValid lf.box.rHi.toReal lf.box.bLo.toReal lf.box.bHi.toReal u :=",
            ])
            for sn in snames:
                s_tag = sn.replace("shard_", "")
                mlines.append(
                    f"    std_cons (std_shard_ok h1G{gi:03d} hBG{gi:03d} "
                    f"({cname}.mem_of_isSubseq {cname}.eqU1D_eq {cname}.u1d_{s_tag}_sub) "
                    f"({cname}.mem_of_isSubseq {cname}.eqUb1_eq {cname}.ub1_{s_tag}_sub) "
                    f"{cname}.std_ok_{s_tag}) <|"
                )
            mlines.append("    (fun _ hs => by cases hs)")
        if g_hi - g_lo == 1:
            mlines.append(f"  exact hg{g_lo:03d}")
        else:
            chain = " <| ".join(f"std_step hg{gi:03d}" for gi in range(g_lo, g_hi - 1))
            mlines.append(f"  exact {chain} hg{g_hi - 1:03d}")
        mlines.append("")

    mlines.extend([
        "set_option maxRecDepth 200000 in",
        f"/-- Exact zero-slack discharge of `{tag}StdLorenzHyp` from `EllAnchorTwoPtHyp`. -/",
        f"theorem slab{slab_k:02d}_stdLorenz_of_twoPt {anchor_params} :",
        f"    ∀ sh ∈ {tag}Data.leafShards, ∀ lf ∈ sh, ∀ u ∈ lf.lorenz,",
        "      LorenzCutValid lf.box.rHi.toReal lf.box.bLo.toReal lf.box.bHi.toReal u := by",
        f"  have h1 : ∀ s ∈ {tag}EllSummaries.u1dList, U1DSummaryValid s := by",
        f"    intro s hs; exact slab{slab_k:02d}_u1dArr_valid {anchor_args} s (by simpa [{tag}EllSummaries.u1dArr] using hs)",
        f"  have hB : ∀ s ∈ {tag}EllSummaries.ub1List, Ub1SummaryValid s := by",
        f"    intro s hs; exact slab{slab_k:02d}_ub1Arr_valid {anchor_args} s (by simpa [{tag}EllSummaries.ub1Arr] using hs)",
    ])
    if n_files == 1:
        mlines.append("  exact std_file_00 h1 hB")
    else:
        fchain = " <|\n    ".join(f"std_step (std_file_{fi:02d} h1 hB)" for fi in range(n_files - 1))
        mlines.append(f"  exact\n    {fchain} <|\n    std_file_{n_files - 1:02d} h1 hB")
    mlines.extend(["", "end YuQ9.Interior", ""])

    main_p = INT_DIR / f"{tag}StdLorenz.lean"
    main_p.write_text("\n".join(mlines))
    written.append(main_p)
    print(f"Wrote {len(written)} files in {time.time()-t0:.1f}s", flush=True)
    return written


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--slab", type=int, required=True)
    ap.add_argument("--groups-per-file", type=int, default=16)
    ap.add_argument("--wrapper-only", action="store_true")
    args = ap.parse_args()
    generate_std_lorenz(args.slab, groups_per_file=args.groups_per_file, wrapper_only=args.wrapper_only)


if __name__ == "__main__":
    main()
