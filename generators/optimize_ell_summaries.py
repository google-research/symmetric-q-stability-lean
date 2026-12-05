#!/usr/bin/env python3
# Copyright 2026 Google LLC
# Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
"""Optimize `Slab{K}EllSummaries.lean` + `Slab{K}EllLorenz.lean` for 10-50x faster / < 2 GiB kernel compilation!

Eliminates `deterministic timeout` (`410s / 21.9 GiB`) on large smooth-leaf slabs (`Slab11..18`, etc.)
with ZERO rebuilds of any `EllU1D*` / `EllUb1*` batch shard, `EllAnchorEval`, `EllAnchorSound`, or `EllAnchorBridge`:

1. Runs one tiny ~3-8s Lean `#eval` on the drained `Slab{K}` `.olean`s to extract:
   - Global smooth-used sorted subsequences `u1dSmoothList ⊆ u1dList` & `ub1SmoothList ⊆ ub1List`, AND
   - Per-chunk (`chunk_size = 40` shards ≈ 80 leaves) ultra-short sorted subsequences
     `u1d_ch_i ⊆ u1dSmoothList` (~25..60 elems!) and `ub1_ch_i ⊆ ub1SmoothList` (~5..15 elems!).
2. Proves `u1dSmooth_subseq` (`~2s`), `ub1Smooth_subseq` (`~0.5s`), and per-chunk `u1d_ch_i_sub` /
   `ub1_ch_i_sub` (`~0.02s` each) by structural O(N) `isSubseq` + `decide +kernel`.
3. Checks each chunk `sm_ok_i : checkSmoothShardsLorenzFull u1d_ch_i.toArray ub1_ch_i.toArray sm_ch_i = true`
   (~1-3s per chunk because `Array.get` in kernel only traverses ~30 elements instead of ~1,500-2,500!).
4. Lifts and concatenates all chunks in `Slab{K}EllLorenz.lean` via `sm_step` (zero `maxRecDepth` blowup,
   identical public theorem signatures, strictly `[propext, Classical.choice, Quot.sound]`).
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
INT_DIR = ROOT / "YuQ9" / "Interior"
LEAN_BIN = os.path.expanduser("~/.elan/toolchains/leanprover--lean4---v4.33.1/bin/lean")
LP_INIT = ":".join([
    str(ROOT / ".lake" / "build" / "lib" / "lean"),
    os.path.expanduser("~/.elan/toolchains/leanprover--lean4---v4.33.1/lib/lean"),
])

HELPER_DEFS = """def mergeListsFuel {α : Type} (le : α → α → Bool) : Nat → List α → List α → List α
  | 0, xs, ys => xs ++ ys
  | _ + 1, [], ys => ys
  | _ + 1, xs, [] => xs
  | n + 1, x :: xs, y :: ys =>
    if le x y then x :: mergeListsFuel le n xs (y :: ys)
    else y :: mergeListsFuel le n (x :: xs) ys

theorem mem_mergeListsFuel {α : Type} (le : α → α → Bool) :
    ∀ n xs ys (z : α), z ∈ mergeListsFuel le n xs ys → z ∈ xs ∨ z ∈ ys
  | 0, _, _, _, h => List.mem_append.mp h
  | _ + 1, [], _, _, h => Or.inr h
  | _ + 1, _ :: _, [], _, h => Or.inl h
  | n + 1, x :: xs, y :: ys, z, h => by
    unfold mergeListsFuel at h
    cases hle : le x y with
    | true =>
      rw [hle] at h; simp only [↓reduceIte] at h
      cases h with
      | head => exact Or.inl (List.Mem.head _)
      | tail _ h' =>
        exact (mem_mergeListsFuel le n xs (y :: ys) z h').elim
          (fun hx => Or.inl (List.Mem.tail _ hx)) Or.inr
    | false =>
      rw [hle] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
      cases h with
      | head => exact Or.inr (List.Mem.head _)
      | tail _ h' =>
        exact (mem_mergeListsFuel le n (x :: xs) ys z h').elim
          Or.inl (fun hy => Or.inr (List.Mem.tail _ hy))

def eqQVal (a b : YuQ9.Ell.SOSChannelEval.QVal) : Bool :=
  decide (a.num = b.num) && decide (a.den = b.den)

theorem eqQVal_eq {a b : YuQ9.Ell.SOSChannelEval.QVal} (h : eqQVal a b = true) : a = b := by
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

/-- Structural O(|ys|) subsequence check (recursing strictly on `ys`, zero `WellFounded.fix`). -/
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


def extract_chunk_summaries(
    slab_k: int, sum_txt: str, chunk_size: int
) -> tuple[list[str], list[str], list[list[str]], list[list[str]]]:
    """Run one fast Lean `#eval` on the drained `Slab{K}` `.olean`s to extract exact sorted
    subsequences globally (`u1dSmoothList`, `ub1SmoothList`) AND per `chunk_size`-shard chunk."""
    tag = f"Slab{slab_k:02d}"
    imp_lines = [ln for ln in sum_txt.splitlines() if ln.startswith("import ")]
    list_defs = []
    for ln in sum_txt.splitlines():
        if re.match(r"^def (u1dList|u1dArr|ub1List|ub1Arr)", ln) and not ln.startswith(("def u1dSmooth", "def ub1Smooth")):
            list_defs.append(ln)

    eval_code = "\n".join([
        *imp_lines,
        "set_option autoImplicit false",
        f"namespace YuQ9.Interior.OptEval{tag}",
        "open YuQ9.Interior.EllAnchor YuQ9.Interior.LorenzAdapter",
        HELPER_DEFS,
        "private def leU1D (a b : U1DSummary) : Bool := decide (cmpU1DKey a.tau a.mu b ≤ 0)",
        "private def leUb1 (a b : Ub1Summary) : Bool := decide (cmpUb1Key a.tau a.bLo a.bHi b ≤ 0)",
        *list_defs,
        f"""
def qvLit (q : YuQ9.Ell.SOSChannelEval.QVal) : String := s!"⟨{{q.num}}, {{q.den}}⟩"
def u1dLit (s : U1DSummary) : String :=
  s!"⟨{{qvLit s.rAnc}}, {{qvLit s.mu}}, {{qvLit s.tau}}, {{qvLit s.uBound}}⟩"
def ub1Lit (s : Ub1Summary) : String :=
  s!"⟨{{qvLit s.rAnc}}, {{qvLit s.bLo}}, {{qvLit s.bHi}}, {{qvLit s.tau}}, {{qvLit s.uBound}}⟩"

#eval (do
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
  let mut glob1 : Array Bool := Array.replicate u1dArr.size false
  let mut globB : Array Bool := Array.replicate ub1Arr.size false
  let shArr := {tag}Data.smoothShards.toArray
  let nSh := shArr.size
  let chSz := {chunk_size}
  let nCh := (nSh + chSz - 1) / chSz
  for ci in List.range nCh do
    let mut loc1 : Array Bool := Array.replicate u1dArr.size false
    let mut locB : Array Bool := Array.replicate ub1Arr.size false
    let lo := ci * chSz
    let hi := min nSh (lo + chSz)
    for si in [lo:hi] do
      if hs : si < shArr.size then
        for lf in shArr[si] do
          for u in lf.base.lorenz do
            let rHi := lf.base.box.rHi; let bLo := lf.base.box.bLo; let bHi := lf.base.box.bHi
            let muQ := YuQ9.Interior.LorenzAdapter.channelMuQ u.ch bLo bHi
            let tauQ := YuQ9.Interior.LorenzAdapter.rpToQVal u.tau
            let rhsQ := YuQ9.Interior.LorenzAdapter.rpToQVal u.rhs
            let pred1 := fun s => YuQ9.Cert.band (YuQ9.Interior.LorenzAdapter.summaryCoversCut rHi bLo bHi u s) (YuQ9.Ell.SOSChannelEval.qLe s.uBound rhsQ)
            match findIdx u1dArr (cmpU1DKey tauQ muQ) pred1 with
            | some idx =>
              glob1 := glob1.set! idx true
              loc1 := loc1.set! idx true
            | none =>
              let predB := fun s => YuQ9.Cert.band (summaryCoversUb1 rHi bLo bHi u s) (YuQ9.Ell.SOSChannelEval.qLe s.uBound rhsQ)
              match findIdx ub1Arr (cmpUb1Key tauQ (YuQ9.Interior.LorenzAdapter.qIntToQVal bLo) (YuQ9.Interior.LorenzAdapter.qIntToQVal bHi)) predB with
              | some idx =>
                globB := globB.set! idx true
                locB := locB.set! idx true
              | none => throw (IO.userError s!"UNMATCHED cut on lid={{lf.base.lid}}")
    let mut loc1Arr : Array U1DSummary := #[]
    let mut locBArr : Array Ub1Summary := #[]
    for i in List.range u1dArr.size do
      if h : i < u1dArr.size then
        if loc1[i]! then
          loc1Arr := loc1Arr.push u1dArr[i]
          IO.println (s!"C1|{{ci}}|" ++ u1dLit u1dArr[i])
    for i in List.range ub1Arr.size do
      if h : i < ub1Arr.size then
        if locB[i]! then
          locBArr := locBArr.push ub1Arr[i]
          IO.println (s!"CB|{{ci}}|" ++ ub1Lit ub1Arr[i])
    let mut chSh : List (List YuQ9.Interior.SmoothBridge.SmoothLeafData) := []
    for si in [lo:hi] do
      if hs : si < shArr.size then
        chSh := chSh ++ [shArr[si]]
    if !checkSmoothShardsLorenzFull loc1Arr locBArr chSh then
      throw (IO.userError s!"SELF-CHECK FAILED on chunk {{ci}}")
  for i in List.range u1dArr.size do
    if h : i < u1dArr.size then
      if glob1[i]! then IO.println ("G1|" ++ u1dLit u1dArr[i])
  for i in List.range ub1Arr.size do
    if h : i < ub1Arr.size then
      if globB[i]! then IO.println ("GB|" ++ ub1Lit ub1Arr[i])
  : IO Unit)
end YuQ9.Interior.OptEval{tag}
""",
    ])
    with tempfile.NamedTemporaryFile("w", suffix=".lean", delete=False) as tf:
        tf.write(eval_code)
        tpath = tf.name
    try:
        env = os.environ.copy()
        env["LEAN_PATH"] = LP_INIT
        proc = subprocess.run(
            [LEAN_BIN, "-j", "1", "-DElab.async=false", tpath],
            capture_output=True, text=True, env=env,
        )
        if proc.returncode != 0:
            raise RuntimeError(f"#eval failed for {tag} (rc={proc.returncode}):\n{proc.stdout}\n{proc.stderr}")
    finally:
        Path(tpath).unlink(missing_ok=True)

    g1: list[str] = []
    gb: list[str] = []
    c1_map: dict[int, list[str]] = {}
    cb_map: dict[int, list[str]] = {}
    for ln in proc.stdout.splitlines():
        if ln.startswith("G1|"):
            g1.append(ln[3:])
        elif ln.startswith("GB|"):
            gb.append(ln[3:])
        elif ln.startswith("C1|"):
            _, cis, lit = ln.split("|", 2)
            c1_map.setdefault(int(cis), []).append(lit)
        elif ln.startswith("CB|"):
            _, cis, lit = ln.split("|", 2)
            cb_map.setdefault(int(cis), []).append(lit)

    # Number of chunks matches smoothShards
    sm_all_txt = (INT_DIR / f"{tag}DataSmoothAll.lean").read_text()
    m_sh = re.search(r"def smoothShards\s*:\s*List \(List SmoothLeafData\)\s*:=\s*\[(.*?)\]", sm_all_txt, re.S)
    sh_names = [x.strip() for x in m_sh.group(1).split(",") if x.strip()]
    n_ch = (len(sh_names) + chunk_size - 1) // chunk_size
    c1 = [c1_map.get(i, []) for i in range(n_ch)]
    cb = [cb_map.get(i, []) for i in range(n_ch)]
    return g1, gb, c1, cb


def optimize_slab(slab_k: int, chunk_size: int = 40) -> None:
    t0 = time.time()
    tag = f"Slab{slab_k:02d}"
    sum_path = INT_DIR / f"{tag}EllSummaries.lean"
    lor_path = INT_DIR / f"{tag}EllLorenz.lean"
    sm_all_path = INT_DIR / f"{tag}DataSmoothAll.lean"

    sum_txt = sum_path.read_text()
    g1, gb, c1, cb = extract_chunk_summaries(slab_k, sum_txt, chunk_size)

    sm_all_txt = sm_all_path.read_text()
    m_sh = re.search(r"def smoothShards\s*:\s*List \(List SmoothLeafData\)\s*:=\s*\[(.*?)\]", sm_all_txt, re.S)
    assert m_sh, f"Could not parse smoothShards in {sm_all_path}"
    sh_names = [x.strip() for x in m_sh.group(1).split(",") if x.strip()]
    n_ch = len(c1)

    imp_lines = [ln for ln in sum_txt.splitlines() if ln.startswith("import ")]
    list_defs = []
    for ln in sum_txt.splitlines():
        if re.match(r"^def (u1dList|u1dArr|ub1List|ub1Arr)", ln) and not ln.startswith(("def u1dSmooth", "def ub1Smooth")):
            list_defs.append(ln)

    out = [
        *imp_lines,
        "",
        f"/-! Pure-`Init` sorted summary arrays & ultra-fast per-chunk smooth Lorenz kernel checks for {tag}. -/",
        "",
        "set_option autoImplicit false",
        "",
        f"namespace YuQ9.Interior.{tag}EllSummaries",
        "",
        "open YuQ9.Interior.EllAnchor YuQ9.Interior.LorenzAdapter",
        "",
        HELPER_DEFS,
        "private def leU1D (a b : U1DSummary) : Bool :=",
        "  decide (cmpU1DKey a.tau a.mu b ≤ 0)",
        "",
        "private def leUb1 (a b : Ub1Summary) : Bool :=",
        "  decide (cmpUb1Key a.tau a.bLo a.bHi b ≤ 0)",
        "",
        *list_defs,
        "",
        "def u1dSmoothList : List U1DSummary := [",
        *[f"  {lit}{',' if i + 1 < len(g1) else ''}" for i, lit in enumerate(g1)],
        "]",
        "",
        "def ub1SmoothList : List Ub1Summary := [",
        *[f"  {lit}{',' if i + 1 < len(gb) else ''}" for i, lit in enumerate(gb)],
        "]",
        "",
        "set_option maxHeartbeats 800000 in",
        "theorem u1dSmooth_subseq : isSubseq eqU1D u1dSmoothList u1dList = true := by",
        "  decide +kernel",
        "",
        "set_option maxHeartbeats 800000 in",
        "theorem ub1Smooth_subseq : isSubseq eqUb1 ub1SmoothList ub1List = true := by",
        "  decide +kernel",
        "",
    ]

    for ci in range(n_ch):
        sub_sh = sh_names[ci * chunk_size : (ci + 1) * chunk_size]
        sh_items = ", ".join(f"{tag}Data.{nm}" for nm in sub_sh)
        u1_items = ", ".join(c1[ci])
        ub_items = ", ".join(cb[ci])
        out.append(f"def sm_ch_{ci} : List (List YuQ9.Interior.SmoothBridge.SmoothLeafData) := [{sh_items}]")
        out.append(f"def u1d_ch_{ci} : List U1DSummary := [{u1_items}]")
        out.append(f"def ub1_ch_{ci} : List Ub1Summary := [{ub_items}]")
        out.append(f"theorem u1d_ch_{ci}_sub : isSubseq eqU1D u1d_ch_{ci} u1dSmoothList = true := by decide +kernel")
        out.append(f"theorem ub1_ch_{ci}_sub : isSubseq eqUb1 ub1_ch_{ci} ub1SmoothList = true := by decide +kernel")
        out.append("set_option maxHeartbeats 400000 in")
        out.append(
            f"theorem sm_ok_{ci} : "
            f"checkSmoothShardsLorenzFull u1d_ch_{ci}.toArray ub1_ch_{ci}.toArray sm_ch_{ci} = true := by decide +kernel"
        )
        out.append("")

    # Build right-associated chunk append equation `smoothShards = sm_ch_0 ++ (sm_ch_1 ++ ...)`
    app_expr = f"sm_ch_{n_ch - 1}"
    for idx in reversed(range(n_ch - 1)):
        app_expr = f"sm_ch_{idx} ++ ({app_expr})"
    out.extend([
        "set_option maxRecDepth 16384 in",
        f"theorem smoothShards_eq_chunks : {tag}Data.smoothShards = {app_expr} := rfl",
        "",
        f"end YuQ9.Interior.{tag}EllSummaries",
        "",
    ])
    sum_path.write_text("\n".join(out))

    # Rewrite the tail of `Slab{K}EllLorenz.lean` cleanly (idempotent!) from `slab{k}_smoothLorenz_of_twoPt` onward
    lor_txt = lor_path.read_text()
    cut = lor_txt.find(f"/-- Exact zero-slack discharge of `{tag}SmoothLorenzHyp`")
    if cut < 0:
        cut = lor_txt.find(f"theorem slab{slab_k:02d}_smoothLorenz_of_twoPt")
    assert cut > 0, f"Could not find smoothLorenz_of_twoPt in {lor_path}"
    lor_prefix = lor_txt[:cut]
    # Remove old `private theorem sm_step` if re-running
    step_idx = lor_prefix.find("private theorem sm_step")
    if step_idx > 0:
        lor_prefix = lor_prefix[:step_idx]

    # Parse hyp_params from `theorem slab{k}_u1dArr_valid`
    m_hp = re.search(rf"theorem slab{slab_k:02d}_u1dArr_valid\s+([^\n]+?)\s*:\s*\n", lor_prefix)
    assert m_hp, f"Could not find slab{slab_k:02d}_u1dArr_valid signature in {lor_path}"
    hyp_params = m_hp.group(1).strip()
    hyp_vars = " ".join(re.findall(r"\((hTP_\w+)\s*:", hyp_params))

    lor_tail = [
        "private theorem sm_step {shs1 shs2 : List (List YuQ9.Interior.SmoothBridge.SmoothLeafData)}",
        "    (h1 : ∀ sh ∈ shs1, ∀ lf ∈ sh, ∀ u ∈ lf.base.lorenz,",
        "      LorenzCutValid lf.base.box.rHi.toReal lf.base.box.bLo.toReal lf.base.box.bHi.toReal u)",
        "    (h2 : ∀ sh ∈ shs2, ∀ lf ∈ sh, ∀ u ∈ lf.base.lorenz,",
        "      LorenzCutValid lf.base.box.rHi.toReal lf.base.box.bLo.toReal lf.base.box.bHi.toReal u) :",
        "    ∀ sh ∈ (shs1 ++ shs2), ∀ lf ∈ sh, ∀ u ∈ lf.base.lorenz,",
        "      LorenzCutValid lf.base.box.rHi.toReal lf.base.box.bLo.toReal lf.base.box.bHi.toReal u := by",
        "  intro sh hsh",
        "  rcases List.mem_append.mp hsh with h | h",
        "  · exact h1 sh h",
        "  · exact h2 sh h",
        "",
        f"/-- Exact zero-slack discharge of `{tag}SmoothLorenzHyp` from `EllAnchorTwoPtHyp`. -/",
        f"theorem slab{slab_k:02d}_smoothLorenz_of_twoPt {hyp_params} :",
        f"    ∀ sh ∈ {tag}Data.smoothShards, ∀ lf ∈ sh, ∀ u ∈ lf.base.lorenz,",
        "      LorenzCutValid lf.base.box.rHi.toReal lf.base.box.bLo.toReal lf.base.box.bHi.toReal u := by",
        f"  have hG1 : ∀ s ∈ {tag}EllSummaries.u1dSmoothList, U1DSummaryValid s :=",
        f"    fun s hs => slab{slab_k:02d}_u1dArr_valid {hyp_vars} s (by simpa [{tag}EllSummaries.u1dArr] using {tag}EllSummaries.mem_of_isSubseq {tag}EllSummaries.eqU1D_eq {tag}EllSummaries.u1dSmooth_subseq hs)",
        f"  have hGB : ∀ s ∈ {tag}EllSummaries.ub1SmoothList, Ub1SummaryValid s :=",
        f"    fun s hs => slab{slab_k:02d}_ub1Arr_valid {hyp_vars} s (by simpa [{tag}EllSummaries.ub1Arr] using {tag}EllSummaries.mem_of_isSubseq {tag}EllSummaries.eqUb1_eq {tag}EllSummaries.ub1Smooth_subseq hs)",
        f"  rw [{tag}EllSummaries.smoothShards_eq_chunks]",
    ]
    for ci in range(n_ch):
        ch_pf = (
            f"checkSmoothShardsLorenzFull_sound "
            f"(fun s hs => hG1 s ({tag}EllSummaries.mem_of_isSubseq {tag}EllSummaries.eqU1D_eq {tag}EllSummaries.u1d_ch_{ci}_sub (by simpa using hs))) "
            f"(fun s hs => hGB s ({tag}EllSummaries.mem_of_isSubseq {tag}EllSummaries.eqUb1_eq {tag}EllSummaries.ub1_ch_{ci}_sub (by simpa using hs))) "
            f"{tag}EllSummaries.sm_ok_{ci}"
        )
        if ci + 1 < n_ch:
            lor_tail.append(f"  refine sm_step ({ch_pf}) ?_")
        else:
            lor_tail.append(f"  exact {ch_pf}")
    lor_tail.extend(["", "end YuQ9.Interior", ""])
    lor_path.write_text(lor_prefix + "\n".join(lor_tail))

    max_c1 = max((len(x) for x in c1), default=0)
    max_cb = max((len(x) for x in cb), default=0)
    print(
        f"[{tag}] optimized in {time.time() - t0:.2f}s | glob=({len(g1)},{len(gb)}) | "
        f"chunks={n_ch} (max_ch_u1d={max_c1}, max_ch_ub1={max_cb})",
        flush=True,
    )


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--slabs", type=int, nargs="+", required=True)
    ap.add_argument("--chunk-size", type=int, default=40)
    args = ap.parse_args()
    for k in args.slabs:
        optimize_slab(k, chunk_size=args.chunk_size)


if __name__ == "__main__":
    main()
