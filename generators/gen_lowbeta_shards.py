#!/usr/bin/env python3
# Copyright 2026 Google LLC
# Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
"""Native Sharded Smooth `low_beta` (`PanelCert3D`) Lean 4 Certificate Generator.

Standalone production generator for all 25,717 smooth (`exp_y` / `erf_lin`) leaves across
`q9_cover.json.gz` (Slabs 3..34). Imports the exact Taylor-(5,9) + 5-block Putinar/SOS
certification core read-only from `generators/gen_poly3d_lean.py` without modifying it.

Key scalability properties (designed for Slab 12 with 2,726 smooth leaves / 1,363 shards):
  - Pure `Init` output (`import YuQ9.Cert.Poly3DKernel` ONLY, ZERO Mathlib imports).
  - Each `L{k:02d}.lean` shard (`--leaves-per-shard 2` default) pre-aggregates its own
    `panelEntries`, `tailEntries`, and `statePanelRanges` + proves `statePanelRanges_foldl_ok`
    locally via `decide +kernel` (< 1 ms per shard).
  - The slab aggregator `SlabXXLowBeta.lean` uses 2-level grouped `List.flatten`
    (depth <= 64 even for 3,000+ smooth leaves / 1,500+ shards) and ZERO `decide +kernel`
    calls, exposing the exact same public API as `Slab32LowBeta.lean` / `Slab33LowBeta.lean`:
      * `panelEntries`, `panelEntries_length`, `panelEntries_ok`
      * `tailEntries`, `tailEntries_length`, `tailEntries_ok`
      * `panelCoversFrom`, `statePanelRanges`, `statePanelRanges_length`, `statePanelRanges_ok`
  - All proved theorems depend strictly on `⊆ {propext}` (ZERO `sorry`, ZERO `native_decide`).
"""
from __future__ import annotations

import argparse
import concurrent.futures
import gzip
import json
import os
import re
import sys
import time
from pathlib import Path
from typing import Any

# Ensure `generators/` is on sys.path so read-only imports from `gen_poly3d_lean` work from any cwd
_GEN_DIR = Path(__file__).resolve().parent
if str(_GEN_DIR) not in sys.path:
    sys.path.insert(0, str(_GEN_DIR))

from gen_poly3d_lean import (
    SmoothStateCert,
    _certify_smooth_leaf_worker,
    _emit_panel_defs,
    _init_worker,
    fmt_rat,
    load_certified_leaves,
)

# Exact pure-Init foldl predicate shared definitionally between shards and aggregator
_FOLDL_STEP_EXPR = (
    "(fun (acc : Option RatQ) (p : RatQ × RatQ) =>\n"
    "  match acc with\n"
    "  | none => none\n"
    "  | some cur => if decide (cur = p.1) && ratLe p.1 p.2 then some p.2 else none)"
)

_FOLDL_PRED_EXPR = (
    "(fun s => decide (s.2.2.2.foldl\n"
    f"  {_FOLDL_STEP_EXPR}\n"
    "  (some ⟨0, 1⟩) = some s.2.2.1))"
)


# ============================================================================
# 1. Per-Slab Smooth Leaf Inventory across q9_cover.json.gz
# ============================================================================

def compute_smooth_inventory(cover_path: Path, leaves_per_shard: int = 2) -> list[dict[str, Any]]:
    """Compute exact per-slab smooth leaf inventory for all slabs in `cover_path`."""
    if cover_path.suffix == ".gz":
        with gzip.open(cover_path, "rt") as f:
            data = json.load(f)
    else:
        with open(cover_path) as f:
            data = json.load(f)

    def _walk(node: dict, st: dict[str, int]) -> None:
        status = node.get("status")
        if status == "split":
            for ch in node.get("children", []):
                _walk(ch, st)
            for k in ("left", "right"):
                if k in node and isinstance(node[k], dict):
                    _walk(node[k], st)
        else:
            st["tot"] += 1
            if status == "certified" and "cert" in node:
                cert = node["cert"]
                st["cert"] += 1
                if cert.get("exp_y") or cert.get("erf_lin"):
                    st["smooth"] += 1
                    if cert.get("erf_lin"):
                        st["smooth_erf"] += 1
                    lam = cert.get("lam", ())
                    if any(len(lam) > i and str(lam[i]) not in ("0", "0/1", "") for i in (99, 100, 101, 102)):
                        st["smooth_rhc"] += 1
                    if cert.get("ep3"):
                        st["smooth_ep3"] += 1
                else:
                    st["std"] += 1
            else:
                st["excl"] += 1

    rows: list[dict[str, Any]] = []
    slabs = data.get("slabs", [])
    for idx, slab in enumerate(slabs):
        st = {k: 0 for k in ("tot", "cert", "std", "smooth", "excl", "smooth_erf", "smooth_rhc", "smooth_ep3")}
        if "roots" in slab:
            for r in slab["roots"]:
                _walk(r["tree"] if "tree" in r else r, st)
        elif "tree" in slab:
            _walk(slab["tree"], st)
        elif "leaves" in slab:
            for lf in slab["leaves"]:
                _walk(lf, st)
        n_shards = (st["smooth"] + leaves_per_shard - 1) // leaves_per_shard if st["smooth"] > 0 else 0
        rows.append({
            "slab": idx,
            "name": str(slab.get("name", slab.get("file", f"slab_{idx:02d}"))),
            "shards": n_shards,
            **st,
        })
    return rows


def print_smooth_inventory(rows: list[dict[str, Any]], leaves_per_shard: int = 2) -> None:
    hdr = f"{'Slab':>4} {'Name':<24} {'Tot':>7} {'Cert':>7} {'Std':>7} {'Smooth':>7} {f'Shards({leaves_per_shard})':>10} {'SmErf':>6} {'SmRHC':>6} {'SmEP3':>6}"
    print(hdr)
    print("-" * len(hdr))
    tot = {k: 0 for k in ("tot", "cert", "std", "smooth", "shards", "smooth_erf", "smooth_rhc", "smooth_ep3")}
    for r in rows:
        for k in tot:
            tot[k] += r[k]
        print(
            f"{r['slab']:>4} {r['name']:<24} {r['tot']:>7} {r['cert']:>7} {r['std']:>7} "
            f"{r['smooth']:>7} {r['shards']:>10} {r['smooth_erf']:>6} {r['smooth_rhc']:>6} {r['smooth_ep3']:>6}"
        )
    print("-" * len(hdr))
    print(
        f"{'ALL':>4} {f'{len(rows)} slabs':<24} {tot['tot']:>7} {tot['cert']:>7} {tot['std']:>7} "
        f"{tot['smooth']:>7} {tot['shards']:>10} {tot['smooth_erf']:>6} {tot['smooth_rhc']:>6} {tot['smooth_ep3']:>6}"
    )


# ============================================================================
# 2. Pure-Init Shard Emitter (`L{idx:02d}.lean`)
# ============================================================================

def _flatten_chain(combinator: str, names: list[str]) -> str:
    if not names:
        return "rfl"
    return "".join(f"{combinator} {nm} (" for nm in names) + "rfl" + ")" * len(names)


def _cons_chain(exprs: list[str]) -> list[str]:
    if not exprs:
        return ["  rfl"]
    lines = []
    for i, ex in enumerate(exprs):
        if i == len(exprs) - 1:
            lines.append(f"  all_cons_ok {ex} rfl" + ")" * i)
        else:
            lines.append(f"  all_cons_ok {ex} (")
    return lines


def emit_lowbeta_shard_lean(
    shard_idx: int,
    module_prefix: str,
    cover_name: str,
    leaf_items: list[tuple[int, list[SmoothStateCert]]],
    out_path: Path,
) -> dict[str, int]:
    """Emit one pure-Init `LowBeta` shard `L{shard_idx:02d}.lean` containing `leaf_items`
    plus shard-level pre-aggregated `panelEntries`, `tailEntries`, `statePanelRanges`."""
    c_names = {-1: "cm1", 0: "c0", 1: "cp1"}
    shard_name = f"L{shard_idx:02d}"
    ns = f"{module_prefix}.{shard_name}"
    body: list[str] = []
    state_panel_list_names: list[str] = []
    tail_entry_lines: list[str] = []
    tail_ok_exprs: list[str] = []
    range_lines: list[str] = []
    used_chunked = False
    tot_panels = 0
    tot_bern = 0
    tot_sos = 0

    for lid, states_res in leaf_items:
        for sc in states_res:
            cn = c_names[sc.c]
            st_tag = f"leaf{lid}_{cn}"
            p_entries: list[str] = []
            p_oks: list[str] = []
            p_ranges: list[str] = []
            for p_idx, (pspec, pcert, pst) in enumerate(sc.panels):
                ptag = f"{st_tag}_p{p_idx}"
                tot_panels += 1
                tot_bern += pst.bern_leaves
                tot_sos += pst.sos_leaves
                if _emit_panel_defs(ptag, pspec, pcert, pst, body, chunk_thresh=12):
                    used_chunked = True
                p_entries.append(f"  ({lid}, {sc.c}, {ptag}_spec, {ptag}_cert)")
                p_oks.append(f"{ptag}_ok")
                p_ranges.append(f"({fmt_rat(pcert.ya)}, {fmt_rat(pcert.yb)})")

            body.append(f"def {st_tag}_panels : List (Nat × Int × Poly3DSpec × PanelCert3D) := [")
            body.append(",\n".join(p_entries))
            body.append("]")
            body.append("")
            body.append(f"theorem {st_tag}_panels_length : {st_tag}_panels.length = {len(p_entries)} := rfl")
            body.append("")
            body.append(f"theorem {st_tag}_panels_ok : {st_tag}_panels.all (fun e => checkPanel3D e.2.2.1 e.2.2.2) = true :=")
            body.extend(_cons_chain(p_oks))
            body.append("")
            state_panel_list_names.append(f"{st_tag}_panels")
            range_lines.append(f"  ({lid}, {sc.c}, {fmt_rat(sc.K)}, [{', '.join(p_ranges)}])")

            ttag = f"{st_tag}_tail0"
            tspec_name = f"{st_tag}_tail_spec"
            tot_bern += sc.tail0_stats.bern_leaves
            tot_sos += sc.tail0_stats.sos_leaves
            if _emit_panel_defs(
                ttag, sc.tail_spec, sc.tail0_panel, sc.tail0_stats,
                body, emit_spec=True, spec_name=tspec_name, chunk_thresh=12,
            ):
                used_chunked = True
            body.append("set_option maxHeartbeats 1000000 in")
            body.append(f"theorem {st_tag}_tail_ok : checkTail3D {tspec_name} = true := by")
            body.append("  decide +kernel")
            body.append("")
            tail_entry_lines.append(f"  ({lid}, {sc.c}, {tspec_name}, {ttag}_cert)")
            tail_ok_exprs.append(f"(bool_and_ok {st_tag}_tail_ok {ttag}_ok)")

    n_states = len(tail_entry_lines)
    leaf_ids_str = ", ".join(str(lid) for lid, _ in leaf_items)

    parts = [
        "import YuQ9.Cert.Poly3DKernel",
        "",
        "/-!",
        f"# `{ns}`: Pure-`Init` Smooth `low_beta` Shard ({len(leaf_items)} leaves: [{leaf_ids_str}], {n_states} states)",
        "",
        f"Auto-generated from `{cover_name}`: `{tot_panels}` Taylor-(5,9) `y`-panels + `{n_states}` `tail0` slices",
        f"(`{tot_bern}` Bern + `{tot_sos}` SOS sub-leaves). ZERO Mathlib imports, ZERO `native_decide`, ZERO `sorry`.",
        "-/",
        "",
        f"namespace {ns}",
        "",
        "open YuQ9.Cert.Poly3D",
        "",
        "private theorem bool_and_ok {a b : Bool} (ha : a = true) (hb : b = true) : (a && b) = true := by",
        "  cases a",
        "  · cases ha",
        "  · cases b",
        "    · cases hb",
        "    · rfl",
        "",
        "private theorem all_cons_ok {α : Type} {f : α → Bool} {x : α} {xs : List α}",
        "    (hx : f x = true) (hxs : xs.all f = true) : (x :: xs).all f = true := by",
        "  simp only [List.all_cons, hx, hxs, Bool.and_true]",
        "",
        "private theorem len_flatten_cons {α : Type} {x : List α} {xs : List (List α)} {m n : Nat}",
        "    (hx : x.length = m) (hxs : xs.flatten.length = n) :",
        "    (x :: xs).flatten.length = m + n := by",
        "  simp only [List.flatten_cons, List.length_append, hx, hxs]",
        "",
        "private theorem all_flatten_cons {α : Type} {f : α → Bool} {x : List α} {xs : List (List α)}",
        "    (hx : x.all f = true) (hxs : xs.flatten.all f = true) :",
        "    (x :: xs).flatten.all f = true := by",
        "  simp only [List.flatten_cons, List.all_append, hx, hxs, Bool.and_true]",
        "",
    ]
    if used_chunked:
        parts.extend([
            "private theorem split_cutLine_ok {spec F A B C H ya yb tree L pos neg}",
            "    (heq : tree = .cutLine L pos neg)",
            "    (h1 : checkSplitTree ctx160 spec F A B C (L :: H) ya yb pos = true)",
            "    (h2 : checkSplitTree ctx160 spec F A B C (negLine L :: H) ya yb neg = true) :",
            "    checkSplitTree ctx160 spec F A B C H ya yb tree = true := by",
            "  cases heq; exact bool_and_ok h1 h2",
            "",
            "private theorem split_cutY_ok {spec F A B C H ya yb tree t lo hi}",
            "    (heq : tree = .cutY t lo hi)",
            "    (ht : (Nat.blt 0 t.den && ratLe ya t && ratLe t yb) = true)",
            "    (h1 : checkSplitTree ctx160 spec F A B C H ya t lo = true)",
            "    (h2 : checkSplitTree ctx160 spec F A B C H t yb hi = true) :",
            "    checkSplitTree ctx160 spec F A B C H ya yb tree = true := by",
            "  cases heq; exact bool_and_ok (bool_and_ok ht h1) h2",
            "",
            "private theorem panel3D_ok_of {spec panel F A B C}",
            "    (hF : F = fTermsToDense panel.specT.fTerms)",
            "    (hA : A = yTermsToDense panel.specT.aTerms)",
            "    (hB : B = yTermsToDense panel.specT.bTerms)",
            "    (hC : C = yTermsToDense panel.specT.cTerms)",
            "    (hhdr : (Nat.blt 0 panel.ya.den && Nat.blt 0 panel.yb.den",
            "      && intLe 0 panel.ya.num && ratLe panel.ya panel.yb",
            "      && checkStateLowerBoundOn spec panel.specT panel.yb) = true)",
            "    (htree : checkSplitTree ctx160 panel.specT F A B C",
            "      baseLines panel.ya panel.yb panel.tree = true) :",
            "    checkPanel3D spec panel = true := by",
            "  cases hF; cases hA; cases hB; cases hC",
            "  exact bool_and_ok hhdr htree",
            "",
        ])

    parts.extend(body)

    # Shard-level pre-aggregated exports (O(1) per shard in aggregator!)
    parts.extend([
        "def panelEntries : List (Nat × Int × Poly3DSpec × PanelCert3D) :=",
        "  List.flatten [",
        "    " + ",\n    ".join(state_panel_list_names),
        "  ]",
        "",
        f"theorem panelEntries_length : panelEntries.length = {tot_panels} := by",
        "  unfold panelEntries",
        "  exact " + _flatten_chain("len_flatten_cons", [f"{nm}_length" for nm in state_panel_list_names]),
        "",
        "theorem panelEntries_ok : panelEntries.all (fun e => checkPanel3D e.2.2.1 e.2.2.2) = true := by",
        "  unfold panelEntries",
        "  exact " + _flatten_chain("all_flatten_cons", [f"{nm}_ok" for nm in state_panel_list_names]),
        "",
        "def tailEntries : List (Nat × Int × Poly3DSpec × PanelCert3D) := [",
        ",\n".join(tail_entry_lines),
        "]",
        "",
        f"theorem tailEntries_length : tailEntries.length = {n_states} := rfl",
        "",
        "theorem tailEntries_ok : tailEntries.all (fun e => checkTail3D e.2.2.1 && checkPanel3D e.2.2.1 e.2.2.2) = true :=",
        *_cons_chain(tail_ok_exprs),
        "",
        "def statePanelRanges : List (Nat × Int × RatQ × List (RatQ × RatQ)) := [",
        ",\n".join(range_lines),
        "]",
        "",
        f"theorem statePanelRanges_length : statePanelRanges.length = {n_states} := rfl",
        "",
        "set_option maxHeartbeats 1000000 in",
        "theorem statePanelRanges_foldl_ok :",
        f"    statePanelRanges.all {_FOLDL_PRED_EXPR} = true := by",
        "  decide +kernel",
        "",
        f"end {ns}",
        "",
    ])

    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text("\n".join(parts))
    return {
        "shard_idx": shard_idx,
        "n_leaves": len(leaf_items),
        "n_states": n_states,
        "n_panels": tot_panels,
        "n_bern": tot_bern,
        "n_sos": tot_sos,
    }


# ============================================================================
# 3. Scalable 2-Level Aggregator Emitter (`SlabXXLowBeta.lean`)
# ============================================================================

def emit_lowbeta_aggregator_lean(
    module_prefix: str,
    cover_name: str,
    shard_meta: list[dict[str, int]],
    out_path: Path,
    group_size: int = 32,
) -> None:
    """Emit pure-Init sharded aggregator `SlabXXLowBeta.lean` combining `L00..L{n-1:02d}`
    with ZERO `decide +kernel` and bounded nesting depth (<= 64 even for 3,000+ leaves)."""
    n_shards = len(shard_meta)
    tot_leaves = sum(m["n_leaves"] for m in shard_meta)
    tot_states = sum(m["n_states"] for m in shard_meta)
    tot_panels = sum(m["n_panels"] for m in shard_meta)
    shard_names = [f"L{m['shard_idx']:02d}" for m in shard_meta]

    # Auto-widen group_size if n_shards > group_size^2 so depth stays <= 64
    eff_group = group_size
    if n_shards > eff_group * eff_group:
        eff_group = 64

    parts = ["import YuQ9.Cert.Poly3DKernel"]
    parts.extend(f"import {module_prefix}.{sn}" for sn in shard_names)
    parts.extend([
        "",
        "/-!",
        f"# `{module_prefix}`: Aggregated Pure-`Init` Smooth `low_beta` `PanelCert3D` Certificates",
        "",
        f"Combines `{n_shards}` shards (`{tot_leaves}` smooth leaves, `{tot_states}` states, `{tot_panels}` Taylor-(5,9) panels",
        f"+ `{tot_states}` `tail0` slices) exported from `{cover_name}`.",
        "ZERO Mathlib imports, ZERO `native_decide`, ZERO `sorry` (`[propext]` only).",
        "-/",
        "",
        "set_option maxRecDepth 200000",
        f"namespace {module_prefix}",
        "",
        "open YuQ9.Cert.Poly3D",
        "",
        "private theorem len_flatten_cons {α : Type} {x : List α} {xs : List (List α)} {m n : Nat}",
        "    (hx : x.length = m) (hxs : xs.flatten.length = n) :",
        "    (x :: xs).flatten.length = m + n := by",
        "  simp only [List.flatten_cons, List.length_append, hx, hxs]",
        "",
        "private theorem all_flatten_cons {α : Type} {f : α → Bool} {x : List α} {xs : List (List α)}",
        "    (hx : x.all f = true) (hxs : xs.flatten.all f = true) :",
        "    (x :: xs).flatten.all f = true := by",
        "  simp only [List.flatten_cons, List.all_append, hx, hxs, Bool.and_true]",
        "",
        "private theorem all_imp_ok {α : Type} {p q : α → Bool}",
        "    (hpq : ∀ x, p x = true → q x = true) :",
        "    ∀ {xs : List α}, xs.all p = true → xs.all q = true",
        "  | [], _ => rfl",
        "  | x :: xs, h => by",
        "    simp only [List.all_cons, Bool.and_eq_true] at h ⊢",
        "    exact ⟨hpq x h.1, all_imp_ok hpq h.2⟩",
        "",
        "def panelCoversFrom (cur K : RatQ) : List (RatQ × RatQ) → Bool",
        "  | [] => decide (cur = K)",
        "  | (ya, yb) :: rest => decide (cur = ya) && ratLe ya yb && panelCoversFrom yb K rest",
        "",
        "private theorem foldl_none_eq_none (rs : List (RatQ × RatQ)) :",
        f"    rs.foldl {_FOLDL_STEP_EXPR} none = none := by",
        "  induction rs with",
        "  | nil => rfl",
        "  | cons _ _ ih => exact ih",
        "",
        "private theorem panelCoversFrom_of_foldl (rs : List (RatQ × RatQ)) :",
        "    ∀ (cur K : RatQ),",
        f"      decide (rs.foldl {_FOLDL_STEP_EXPR} (some cur) = some K) = true →",
        "      panelCoversFrom cur K rs = true := by",
        "  induction rs with",
        "  | nil =>",
        "    intro cur K h",
        "    simp only [List.foldl_nil] at h",
        "    have heq : some cur = some K := of_decide_eq_true h",
        "    cases heq",
        "    exact decide_eq_true rfl",
        "  | cons p rest ih =>",
        "    intro cur K h",
        "    rcases p with ⟨ya, yb⟩",
        "    simp only [List.foldl_cons] at h",
        "    cases hcond : (decide (cur = ya) && ratLe ya yb)",
        "    · rw [hcond] at h",
        "      simp only [Bool.false_eq_true, ↓reduceIte, foldl_none_eq_none] at h",
        "      have hne : (none : Option RatQ) = some K := of_decide_eq_true h",
        "      cases hne",
        "    · rw [hcond] at h",
        "      simp only [↓reduceIte] at h",
        "      simp only [panelCoversFrom, hcond, Bool.true_and]",
        "      exact ih yb K h",
        "",
    ])

    def _emit_flat_collection(
        def_name: str,
        elem_type: str,
        shard_field: str,
        shard_len_field: str,
        shard_ok_field: str,
        pred_expr: str,
        ok_thm_name: str,
        ok_is_private: bool,
        meta_count_key: str,
        total_count: int,
    ) -> None:
        if n_shards <= eff_group:
            items = [f"{sn}.{shard_field}" for sn in shard_names]
            len_proofs = [f"{sn}.{shard_len_field}" for sn in shard_names]
            ok_proofs = [f"{sn}.{shard_ok_field}" for sn in shard_names]
        else:
            items = []
            len_proofs = []
            ok_proofs = []
            for g_idx in range(0, n_shards, eff_group):
                chunk_meta = shard_meta[g_idx : g_idx + eff_group]
                chunk_sns = [f"L{m['shard_idx']:02d}" for m in chunk_meta]
                g_num = g_idx // eff_group
                g_name = f"{def_name}_grp{g_num}"
                g_cnt = sum(m[meta_count_key] for m in chunk_meta)
                parts.extend([
                    f"private def {g_name} : List ({elem_type}) :=",
                    "  List.flatten [",
                    "    " + ",\n    ".join(f"{sn}.{shard_field}" for sn in chunk_sns),
                    "  ]",
                    "",
                    f"private theorem {g_name}_length : {g_name}.length = {g_cnt} := by",
                    f"  unfold {g_name}",
                    "  exact " + _flatten_chain("len_flatten_cons", [f"{sn}.{shard_len_field}" for sn in chunk_sns]),
                    "",
                    f"private theorem {g_name}_ok : {g_name}.all {pred_expr} = true := by",
                    f"  unfold {g_name}",
                    "  exact " + _flatten_chain("all_flatten_cons", [f"{sn}.{shard_ok_field}" for sn in chunk_sns]),
                    "",
                ])
                items.append(g_name)
                len_proofs.append(f"{g_name}_length")
                ok_proofs.append(f"{g_name}_ok")

        parts.extend([
            f"def {def_name} : List ({elem_type}) :=",
            "  List.flatten [",
            "    " + ",\n    ".join(items) if items else "",
            "  ]",
            "",
            f"theorem {def_name}_length : {def_name}.length = {total_count} := by",
            f"  unfold {def_name}",
            "  exact " + _flatten_chain("len_flatten_cons", len_proofs),
            "",
            f"{'private ' if ok_is_private else ''}theorem {ok_thm_name} : {def_name}.all {pred_expr} = true := by",
            f"  unfold {def_name}",
            "  exact " + _flatten_chain("all_flatten_cons", ok_proofs),
            "",
        ])

    _emit_flat_collection(
        def_name="panelEntries",
        elem_type="Nat × Int × Poly3DSpec × PanelCert3D",
        shard_field="panelEntries",
        shard_len_field="panelEntries_length",
        shard_ok_field="panelEntries_ok",
        pred_expr="(fun e => checkPanel3D e.2.2.1 e.2.2.2)",
        ok_thm_name="panelEntries_ok",
        ok_is_private=False,
        meta_count_key="n_panels",
        total_count=tot_panels,
    )

    _emit_flat_collection(
        def_name="tailEntries",
        elem_type="Nat × Int × Poly3DSpec × PanelCert3D",
        shard_field="tailEntries",
        shard_len_field="tailEntries_length",
        shard_ok_field="tailEntries_ok",
        pred_expr="(fun e => checkTail3D e.2.2.1 && checkPanel3D e.2.2.1 e.2.2.2)",
        ok_thm_name="tailEntries_ok",
        ok_is_private=False,
        meta_count_key="n_states",
        total_count=tot_states,
    )

    _emit_flat_collection(
        def_name="statePanelRanges",
        elem_type="Nat × Int × RatQ × List (RatQ × RatQ)",
        shard_field="statePanelRanges",
        shard_len_field="statePanelRanges_length",
        shard_ok_field="statePanelRanges_foldl_ok",
        pred_expr=_FOLDL_PRED_EXPR,
        ok_thm_name="statePanelRanges_foldl_ok",
        ok_is_private=True,
        meta_count_key="n_states",
        total_count=tot_states,
    )

    parts.extend([
        "theorem statePanelRanges_ok : statePanelRanges.all (fun s => panelCoversFrom ⟨0, 1⟩ s.2.2.1 s.2.2.2) = true :=",
        "  all_imp_ok (fun s hs => panelCoversFrom_of_foldl s.2.2.2 ⟨0, 1⟩ s.2.2.1 hs) statePanelRanges_foldl_ok",
        "",
        f"end {module_prefix}",
        "",
    ])

    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text("\n".join(parts))


def scan_existing_shards(emit_dir: Path) -> list[dict[str, int]]:
    """Scan existing `L{k:02d}.lean` shards in `emit_dir` for `--emit-aggregator-only`."""
    re_name = re.compile(r"^L(\d+)\.lean$")
    re_plen = re.compile(r"theorem panelEntries_length : panelEntries\.length = (\d+)")
    re_tlen = re.compile(r"theorem tailEntries_length : tailEntries\.length = (\d+)")
    meta: list[dict[str, int]] = []
    for p in emit_dir.iterdir():
        m = re_name.match(p.name)
        if not m:
            continue
        txt = p.read_text()
        mp = re_plen.search(txt)
        mt = re_tlen.search(txt)
        if not mp or not mt:
            raise ValueError(f"Shard {p} missing panelEntries_length / tailEntries_length")
        n_states = int(mt.group(1))
        meta.append({
            "shard_idx": int(m.group(1)),
            "n_leaves": n_states // 3,
            "n_states": n_states,
            "n_panels": int(mp.group(1)),
        })
    meta.sort(key=lambda d: d["shard_idx"])
    return meta


# ============================================================================
# 4. Main CLI Driver
# ============================================================================

def _infer_module_prefix(emit_dir: Path | None, emit_agg: Path | None, slab: int | None) -> str:
    target = emit_dir or (emit_agg.with_suffix("") if emit_agg is not None else None)
    if target is not None:
        parts = target.parts
        if "YuQ9" in parts:
            idx = parts.index("YuQ9")
            return ".".join(parts[idx:])
    if slab is not None:
        return f"YuQ9.Interior.Slab{slab:02d}LowBeta"
    raise ValueError("Cannot infer --module-prefix; please pass --module-prefix explicitly")


def main() -> None:
    ap = argparse.ArgumentParser(description="YuQ9 Native Sharded Smooth LowBeta Lean Generator")
    ap.add_argument(
        "--cover",
        type=Path,
        default=Path("refs/q9_audit_bundle/q9_cover.json.gz"),
        help="Cover JSON / JSON.GZ path (default: refs/q9_audit_bundle/q9_cover.json.gz)",
    )
    ap.add_argument("--slab", type=int, default=None, help="Slab index (0..36) inside q9_cover.json.gz")
    ap.add_argument("--inventory", action="store_true", help="Print 37-slab smooth-leaf inventory and exit")
    ap.add_argument("--workers", type=int, default=4, help="Parallel Python workers (default: 4)")
    ap.add_argument("--leaves-per-shard", type=int, default=2, help="Smooth leaves per L*.lean shard (default: 2)")
    ap.add_argument("--fast-bern", type=int, default=7, help="Fast Bern max leaves before SOS (default: 7)")
    ap.add_argument("--limit", type=int, default=None, help="Optional limit on smooth leaves certified")
    ap.add_argument("--emit-dir", type=Path, default=None, help="Output directory for L00.lean .. L{n-1}.lean")
    ap.add_argument("--emit-aggregator", type=Path, default=None, help="Output aggregator .lean file")
    ap.add_argument("--module-prefix", type=str, default=None, help="Lean module prefix (auto-inferred if omitted)")
    ap.add_argument("--group-size", type=int, default=32, help="Aggregator 2-level flatten group size (default: 32)")
    ap.add_argument("--stats-out", type=Path, default=None, help="Optional JSON stats output path")
    ap.add_argument(
        "--emit-aggregator-only",
        action="store_true",
        help="Rebuild aggregator from already-emitted L*.lean shards in --emit-dir",
    )
    args = ap.parse_args()

    os.environ["OPENBLAS_NUM_THREADS"] = "1"
    os.environ["OMP_NUM_THREADS"] = "1"
    os.environ["MKL_NUM_THREADS"] = "1"
    os.environ["RAYON_NUM_THREADS"] = "1"

    if args.inventory:
        rows = compute_smooth_inventory(args.cover, leaves_per_shard=args.leaves_per_shard)
        print_smooth_inventory(rows, leaves_per_shard=args.leaves_per_shard)
        return

    if args.emit_aggregator_only:
        if args.emit_dir is None or args.emit_aggregator is None:
            raise ValueError("--emit-aggregator-only requires both --emit-dir and --emit-aggregator")
        mod_prefix = args.module_prefix or _infer_module_prefix(args.emit_dir, args.emit_aggregator, args.slab)
        meta = scan_existing_shards(args.emit_dir)
        cover_label = f"{args.cover.name}[slab={args.slab}]" if args.slab is not None else args.cover.name
        emit_lowbeta_aggregator_lean(mod_prefix, cover_label, meta, args.emit_aggregator, group_size=args.group_size)
        print(
            f"Emitted aggregator {args.emit_aggregator} ({len(meta)} shards, "
            f"{sum(m['n_leaves'] for m in meta)} leaves, {sum(m['n_panels'] for m in meta)} panels)",
            flush=True,
        )
        return

    if args.slab is None:
        ap.print_help()
        raise SystemExit("Please specify --slab <k> or --inventory")

    cert_leaves = load_certified_leaves(args.cover, slab_idx=args.slab)
    cover_label = f"{args.cover.name}[slab={args.slab}]"
    smooth_leaves = [
        (lid, cert)
        for lid, cert in cert_leaves
        if cert.get("exp_y") or cert.get("erf_lin")
    ]
    smooth_leaves.sort(key=lambda x: x[0])
    if args.limit is not None:
        smooth_leaves = smooth_leaves[: args.limit]

    lps = max(1, args.leaves_per_shard)
    n_expected_shards = (len(smooth_leaves) + lps - 1) // lps if smooth_leaves else 0
    print(
        f"Certifying {len(smooth_leaves)} smooth low_beta leaves from {cover_label} "
        f"({n_expected_shards} shards @ {lps} leaves/shard) with {args.workers} workers ...",
        flush=True,
    )

    if not smooth_leaves:
        if args.emit_aggregator is not None:
            mod_prefix = args.module_prefix or _infer_module_prefix(args.emit_dir, args.emit_aggregator, args.slab)
            emit_lowbeta_aggregator_lean(mod_prefix, cover_label, [], args.emit_aggregator, group_size=args.group_size)
            print(f"Emitted empty aggregator {args.emit_aggregator} (0 smooth leaves)", flush=True)
        return

    keep_certs = args.emit_dir is not None
    tasks = [(lid, cert, args.fast_bern, keep_certs) for lid, cert in smooth_leaves]
    t_all = time.perf_counter()
    rows: list[dict[str, Any]] = []
    kept_smooth: dict[int, list[SmoothStateCert]] = {}

    # Stream shard emission as contiguous chunks complete so peak RAM stays tiny even for Slab 12 (2,726 leaves)!
    mod_prefix = (
        args.module_prefix or _infer_module_prefix(args.emit_dir, args.emit_aggregator, args.slab)
        if (args.emit_dir is not None or args.emit_aggregator is not None)
        else ""
    )
    shard_meta: list[dict[str, int]] = []
    next_shard_start = 0

    def _maybe_flush_shards() -> None:
        nonlocal next_shard_start
        if args.emit_dir is None:
            return
        while next_shard_start < len(smooth_leaves):
            end = min(next_shard_start + lps, len(smooth_leaves))
            chunk_lids = [smooth_leaves[i][0] for i in range(next_shard_start, end)]
            if not all(lid in kept_smooth for lid in chunk_lids):
                break
            shard_idx = next_shard_start // lps
            shard_items = [(lid, kept_smooth.pop(lid)) for lid in chunk_lids]
            shard_path = args.emit_dir / f"L{shard_idx:02d}.lean"
            meta = emit_lowbeta_shard_lean(shard_idx, mod_prefix, cover_label, shard_items, shard_path)
            shard_meta.append(meta)
            next_shard_start = end

    def _record_result(r: dict[str, Any], kept: list[SmoothStateCert] | None) -> None:
        rows.append(r)
        if kept is not None:
            kept_smooth[r["idx"]] = kept
            _maybe_flush_shards()
        if len(rows) % 10 == 0 or len(rows) == len(tasks) or not r["passed"]:
            ok_so_far = sum(1 for x in rows if x["passed"])
            el = time.perf_counter() - t_all
            print(
                f"  [{len(rows)}/{len(tasks)}] ok={ok_so_far} idx={r['idx']} "
                f"panels={r['n_panels']} L={r['bern_leaves']+r['sos_leaves']} "
                f"({r['bern_leaves']}b+{r['sos_leaves']}s) shards_written={len(shard_meta)} "
                f"t={el:.1f}s err={r['error']!r}",
                flush=True,
            )

    if args.workers <= 1:
        _init_worker()
        for t in tasks:
            r, kept = _certify_smooth_leaf_worker(t)
            _record_result(r, kept)
    else:
        with concurrent.futures.ProcessPoolExecutor(max_workers=args.workers, initializer=_init_worker) as ex:
            for r, kept in ex.map(_certify_smooth_leaf_worker, tasks):
                _record_result(r, kept)

    wall_s = time.perf_counter() - t_all
    n_ok = sum(1 for r in rows if r["passed"])
    n_fail = len(rows) - n_ok
    tot_panels = sum(r["n_panels"] for r in rows if r["passed"])
    tot_bern = sum(r["bern_leaves"] for r in rows if r["passed"])
    tot_bern0 = sum(r["bern0_leaves"] for r in rows if r["passed"])
    tot_sos = sum(r["sos_leaves"] for r in rows if r["passed"])
    tot_sq3 = sum(r["tot_sq_3d"] for r in rows if r["passed"])
    tot_sq2 = sum(r["tot_sq_2d"] for r in rows if r["passed"])
    max_ctx = max((r["max_ctx_bits"] for r in rows if r["passed"]), default=160)
    max_pb = max((r["max_p_bits"] for r in rows if r["passed"]), default=32)

    summary = {
        "cover": str(args.cover),
        "slab": args.slab,
        "mode": "low_beta_sharded",
        "leaves_per_shard": lps,
        "n_smooth": len(rows),
        "n_passed": n_ok,
        "n_failed": n_fail,
        "n_shards": len(shard_meta),
        "tot_panels": tot_panels,
        "tot_tail0": n_ok * 3,
        "tot_leaves": tot_bern + tot_sos,
        "tot_bern_leaves": tot_bern,
        "tot_bern0_leaves": tot_bern0,
        "tot_sos_leaves": tot_sos,
        "tot_sq_3d": tot_sq3,
        "tot_sq_2d": tot_sq2,
        "max_ctx_bits": max_ctx,
        "max_p_bits": max_pb,
        "python_wall_s": round(wall_s, 2),
        "failures": [r for r in rows if not r["passed"]],
        "per_leaf": rows,
    }
    print(
        f"\nLOW_BETA SHARDED SUMMARY ({cover_label}): {n_ok}/{len(rows)} PASS ({n_ok*3}/{len(rows)*3} states) in {wall_s:.2f}s | "
        f"shards={len(shard_meta)} | panels={tot_panels} + {n_ok*3} tail0 | "
        f"leaves={tot_bern+tot_sos} ({tot_bern} Bern [{tot_bern0} bern0] + {tot_sos} SOS), "
        f"sq3={tot_sq3}, sq2={tot_sq2}, max_ctxBits={max_ctx}, max_pBits={max_pb}",
        flush=True,
    )
    if args.stats_out is not None:
        args.stats_out.parent.mkdir(parents=True, exist_ok=True)
        args.stats_out.write_text(json.dumps(summary, indent=2))
        print(f"Saved stats to {args.stats_out}", flush=True)

    if n_fail > 0:
        raise RuntimeError(f"Refusing to emit aggregator: {n_fail} smooth leaves failed!")

    if args.emit_dir is not None:
        _maybe_flush_shards()
        assert len(shard_meta) == n_expected_shards, f"Expected {n_expected_shards} shards, wrote {len(shard_meta)}"
        print(f"Emitted {len(shard_meta)} shards under {args.emit_dir}", flush=True)

    if args.emit_aggregator is not None:
        if not shard_meta and args.emit_dir is not None:
            shard_meta = scan_existing_shards(args.emit_dir)
        emit_lowbeta_aggregator_lean(
            mod_prefix, cover_label, shard_meta, args.emit_aggregator, group_size=args.group_size
        )
        size_kb = args.emit_aggregator.stat().st_size / 1024.0
        print(f"Emitted aggregator {args.emit_aggregator} ({size_kb:.1f} KB)", flush=True)


if __name__ == "__main__":
    main()
