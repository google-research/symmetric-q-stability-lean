#!/usr/bin/env python3
# Copyright 2026 Google LLC
# Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
"""Generate Pure-Init Lean 4 Exterior Cover Assembly Modules for YuQ9 (Claims 4 Mid & 5a High-Rho).

Reads:
  - refs/q9_audit_bundle/exterior_w1_mid_cover.json   (257 leaves: 64 w1_gt_2_5 + 193 certified)
  - refs/q9_audit_bundle/exterior_high_rho_cover.json (1717 leaves: 230 non-Fourier + 36 fourier_w1d + 1451 certified)
  - YuQ9/Exterior/MidPoly3D/S00..S15.lean             (read-only: extracts exact shard leaf_id ordering)
  - YuQ9/Exterior/HighRhoPoly3D/S00..S63.lean         (read-only: extracts exact shard leaf_id ordering)

Emits ONLY owned pure-Init Lean modules (ZERO Mathlib imports, ZERO `MidPoly3D/HighRhoPoly3D` edits):
  - YuQ9/Exterior/Claim4MidData.lean
  - YuQ9/Exterior/Claim4MidDataBridge.lean
  - YuQ9/Exterior/Claim5aDataTables.lean
  - YuQ9/Exterior/Claim5aDataL00.lean .. Claim5aDataL07.lean
  - YuQ9/Exterior/Claim5aDataGrid.lean
  - YuQ9/Exterior/Claim5aDataB00.lean .. Claim5aDataB07.lean

Uses zero-float exact rational arithmetic + exact_q9.q9_extra_params (flint.arb) to extract
the exact rational Fourier cuts for the unique (B, V, tilt, obj) groups.
"""
from __future__ import annotations

import json
import re
import sys
import time
from fractions import Fraction as Q
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parent.parent
BUNDLE = ROOT / "refs" / "q9_audit_bundle"
for _p in (str(BUNDLE), str(BUNDLE / "base_modules")):
    if _p not in sys.path:
        sys.path.insert(0, _p)

import exact_q9 as EQ9
import exact_fourier_w1d as W1D


def fmt_int(z: int) -> str:
    return f"({z})" if z < 0 else str(z)


def fmt_qint(q: Q) -> str:
    return f"⟨{fmt_int(q.numerator)}, {q.denominator}⟩"


def fmt_rp(q: Q) -> str:
    return f"({fmt_int(q.numerator)}, {q.denominator})"


def fmt_box3d(R: tuple[Q, Q], B: tuple[Q, Q], V: tuple[Q, Q]) -> str:
    return (
        f"⟨{fmt_qint(R[0])}, {fmt_qint(R[1])}, "
        f"{fmt_qint(B[0])}, {fmt_qint(B[1])}, "
        f"{fmt_qint(V[0])}, {fmt_qint(V[1])}⟩"
    )


def parse_poly3d_shards(shard_dir: Path) -> list[tuple[str, list[int]]]:
    """Read already-compiled `S*.lean` shards (read-only) to get exact `(shard_name, [lid...])` order."""
    shards = sorted(shard_dir.glob("S*.lean"))
    out: list[tuple[str, list[int]]] = []
    for sp in shards:
        txt = sp.read_text()
        idx = txt.find("def entries : List")
        end = txt.find("theorem entries_length", idx)
        assert idx != -1 and end != -1, f"Missing entries block in {sp}"
        block = txt[idx:end]
        triples = re.findall(r"\((\d+),\s*(-?\d+),\s*leaf\d+_c[mp01]+_spec,", block)
        assert len(triples) % 3 == 0, f"Non-multiple-of-3 entries in {sp}"
        lids: list[int] = []
        for i in range(0, len(triples), 3):
            l0, c0 = int(triples[i][0]), int(triples[i][1])
            l1, c1 = int(triples[i + 1][0]), int(triples[i + 1][1])
            l2, c2 = int(triples[i + 2][0]), int(triples[i + 2][1])
            assert l0 == l1 == l2 and (c0, c1, c2) == (-1, 0, 1), f"Bad state triple in {sp}"
            lids.append(l0)
        out.append((sp.stem, lids))
    return out


def extract_cover_structure(
    cover_path: Path,
    shard_lids: list[tuple[str, list[int]]],
    allow_w1_gt25: bool,
) -> dict[str, Any]:
    """Walk cover JSON, build PartTree3D trees, collect all certified leaves & unique Fourier tables."""
    with open(cover_path) as f:
        data = json.load(f)

    lid_to_loc: dict[int, tuple[int, int]] = {}
    for sidx, (_, lids) in enumerate(shard_lids):
        for loc, lid in enumerate(lids):
            assert lid not in lid_to_loc
            lid_to_loc[lid] = (sidx, loc)

    domain_R = (Q(data["domain"]["R"][0]), Q(data["domain"]["R"][1]))
    domain_B = (Q(data["domain"]["B"][0]), Q(data["domain"]["B"][1]))
    domain_V = (Q(data["domain"]["V"][0]), Q(data["domain"]["V"][1]))

    r_ivs = sorted(set((Q(r["R"][0]), Q(r["R"][1])) for r in data["roots"]))
    b_ivs = sorted(set((Q(r["B"][0]), Q(r["B"][1])) for r in data["roots"]))
    v_ivs = sorted(set((Q(r["V"][0]), Q(r["V"][1])) for r in data["roots"]))

    # Verify contiguous Cartesian breakpoints
    def intervals_to_part(ivs: list[tuple[Q, Q]]) -> list[Q]:
        part = [ivs[0][0]]
        for lo, hi in ivs:
            assert lo == part[-1], f"Non-contiguous root grid: {lo} != {part[-1]}"
            part.append(hi)
        return part

    r_part = intervals_to_part(r_ivs)
    b_part = intervals_to_part(b_ivs)
    v_part = intervals_to_part(v_ivs)

    expected_order = [(ri, bi, vi) for ri in r_ivs for bi in b_ivs for vi in v_ivs]
    actual_order = [
        ((Q(r["R"][0]), Q(r["R"][1])), (Q(r["B"][0]), Q(r["B"][1])), (Q(r["V"][0]), Q(r["V"][1])))
        for r in data["roots"]
    ]
    assert expected_order == actual_order, "Root grid is not row-major (R, B, V)!"

    fourier_cuts: list[tuple[Q, Q, Q, Q, str, Q, Q, Q, Q]] = []
    # key = (bLo, bHi, vLo, vHi, objKind, mQ, uGlob, gB, gV) -> idx
    fourier_cut_map: dict[tuple[Q, Q, Q, Q, str, Q, Q, Q, Q], int] = {}

    fourier_excls: list[tuple[Q, Q, Q, Q]] = []
    fourier_excl_map: dict[tuple[Q, Q, Q, Q], int] = {}

    cert_by_lid: dict[int, dict[str, Any]] = {}
    counter = [0]
    counts = {"cert": 0, "exclW1Gt25": 0, "exclNonFourier": 0, "exclFourier": 0}

    def get_cut_idx(bLo: Q, bHi: Q, vLo: Q, vHi: Q, kind: str, mQ: Q, uGlob: Q, gB: Q, gV: Q) -> int:
        key = (bLo, bHi, vLo, vHi, kind, mQ, uGlob, gB, gV)
        if key not in fourier_cut_map:
            fourier_cut_map[key] = len(fourier_cuts)
            fourier_cuts.append(key)
        return fourier_cut_map[key]

    def get_excl_idx(bLo: Q, bHi: Q, vLo: Q, vHi: Q) -> int:
        key = (bLo, bHi, vLo, vHi)
        if key not in fourier_excl_map:
            fourier_excl_map[key] = len(fourier_excls)
            fourier_excls.append(key)
        return fourier_excl_map[key]

    def walk(node: dict) -> Any:
        st = node.get("status")
        if st == "split":
            ax = node["axis"]
            ch = node["children"]
            assert len(ch) == 2
            mid = Q(ch[0][ax][1])
            assert mid == Q(ch[1][ax][0])
            return ("split", ax, mid, walk(ch[0]), walk(ch[1]))

        lid = counter[0]
        counter[0] += 1
        cert = node["cert"]
        R = (Q(node["R"][0]), Q(node["R"][1]))
        B = (Q(node["B"][0]), Q(node["B"][1]))
        V = (Q(node["V"][0]), Q(node["V"][1]))

        if st == "excluded":
            reason = cert["excluded"]
            if reason == "w1_gt_2_5":
                assert allow_w1_gt25
                counts["exclW1Gt25"] += 1
                return ("leaf", ".exclW1Gt25")
            elif reason == "fourier_w1d":
                counts["exclFourier"] += 1
                eidx = get_excl_idx(B[0], B[1], V[0], V[1])
                return ("leaf", f".exclFourier {eidx}")
            else:
                assert reason in ("w1_range", "source_parseval", "island_khintchine", "refined", "stein97"), reason
                counts["exclNonFourier"] += 1
                return ("leaf", ".exclNonFourier")

        assert st == "certified", f"Unexpected leaf status: {st}"
        assert Q(cert["r0"]) == R[1], f"r0 != R[1] at lid={lid}"
        counts["cert"] += 1
        sidx, loc = lid_to_loc[lid]

        # Extract eqs, base97 lam, fourier, weven, ep3
        eqs = [(j, Q(v)) for j, v in enumerate(cert["h"]) if Q(v) != 0]
        lam_all = [Q(v) for v in cert["lam"]]
        lam_base = [
            (i, v)
            for i, v in enumerate(lam_all)
            if v != 0 and i <= 114 and i != 98
        ]
        for forb in EQ9.FORBIDDEN_ROWS:
            assert lam_all[forb] == 0

        fourier_uses: list[tuple[int, Q, int]] = []
        f_idxs = [98, 115, 116, 117] + list(range(118, 133))
        if any(lam_all[i] != 0 for i in f_idxs):
            BB = (str(B[0]), str(B[1]))
            VV = (str(V[0]), str(V[1]))
            wt = int(cert.get("w1d_tilt", 0))
            (
                w1d_ub, d0_min, g_w1d, g_d0,
                _, _, _, _,
                coupled_ey4, _, _, _, _,
            ) = EQ9.q9_extra_params(BB, VV, str(R[1]), need_w1d=True, w1d_tilt=wt)
            # Also retrieve exact (m_s, B_s, gB_s, gV_s) directly from W1D for coupled rows!
            if wt == 4:
                _, _, _, _, ey4_specs = W1D.certify_ey4_w1d_tilted_v3_arb(BB, VV)
            elif wt == 3:
                _, _, _, _, ey4_specs = W1D.certify_ey4_w1d_tilted_v2_arb(BB, VV)
            elif wt in (1, 2):
                _, _, _, _, tlines = W1D.certify_ey4_w1d_tilted_arb(BB, VV, use_cos2pi=(wt == 2))
                ey4_specs = tuple((m_s, B_s, Q(2) * B[0] * g_s, g_s) for m_s, B_s, g_s in tlines)
            else:
                _, _, lines = W1D.certify_ey4_w1d_envelope_arb(BB, VV)
                ey4_specs = tuple((m_s, B_s, Q(0), Q(0)) for m_s, B_s in lines)

            for i in (98, 115, 116):
                if lam_all[i] != 0:
                    cidx = get_cut_idx(B[0], B[1], V[0], V[1], "w1d", Q(0), w1d_ub, g_w1d[0], g_w1d[1])
                    fourier_uses.append((i, lam_all[i], cidx))
            if lam_all[117] != 0:
                # Row 117 uses obj = .coupled (0, 1) with uGlob = -d0_min!
                cidx = get_cut_idx(B[0], B[1], V[0], V[1], "coupled", Q(0), -d0_min, g_d0[0], g_d0[1])
                fourier_uses.append((117, lam_all[117], cidx))
            for k_s, (m_s, B_s, gB_s, gV_s) in enumerate(ey4_specs):
                bidx = 118 + 3 * k_s
                for off in (0, 1, 2):
                    if lam_all[bidx + off] != 0:
                        cidx = get_cut_idx(B[0], B[1], V[0], V[1], "coupled", m_s, B_s, gB_s, gV_s)
                        fourier_uses.append((bidx + off, lam_all[bidx + off], cidx))

        weven_item = None
        if cert.get("weven") is not None:
            w = cert["weven"]
            ws = [Q(x) for x in w["w"]]
            if any(ws):
                weven_item = (Q(w["sigma"]), ws[0], ws[1], ws[2])

        ep3_items = []
        for item in cert.get("ep3", []):
            wt_q = Q(item["w"])
            if wt_q != 0:
                ep3_items.append((Q(item["t"]), wt_q))

        assert not cert.get("lorenz"), "Unexpected lorenz in exterior cover"
        assert not cert.get("exp_y") and not cert.get("erf_lin"), "Unexpected smooth in exterior cover"

        cert_by_lid[lid] = {
            "lid": lid,
            "R": R, "B": B, "V": V,
            "eqs": eqs,
            "lam": lam_base,
            "fourier": fourier_uses,
            "weven": weven_item,
            "ep3": ep3_items,
        }
        return ("leaf", f".cert {sidx} {loc}")

    root_trees = [walk(r["tree"]) for r in data["roots"]]
    assert len(cert_by_lid) == len(lid_to_loc), (len(cert_by_lid), len(lid_to_loc))

    return {
        "domain": (domain_R, domain_B, domain_V),
        "r_part": r_part, "b_part": b_part, "v_part": v_part,
        "r_ivs": r_ivs, "b_ivs": b_ivs, "v_ivs": v_ivs,
        "root_trees": root_trees,
        "cert_by_lid": cert_by_lid,
        "fourier_cuts": fourier_cuts,
        "fourier_excls": fourier_excls,
        "counts": counts,
    }


def fmt_tree(t: Any) -> str:
    if t[0] == "leaf":
        return f".leaf ({t[1]})"
    _, ax, mid, lo, hi = t
    ax_name = {"R": ".axisR", "B": ".axisB", "V": ".axisV"}[ax]
    return f".split {ax_name} {fmt_qint(mid)} ({fmt_tree(lo)}) ({fmt_tree(hi)})"


def fmt_cert_leaf(lf: dict[str, Any]) -> str:
    eqs_s = "[" + ", ".join(f"({j}, {fmt_rp(q)})" for j, q in lf["eqs"]) + "]"
    lam_s = "[" + ", ".join(f"({i}, {fmt_rp(q)})" for i, q in lf["lam"]) + "]"
    parts = [
        f"lid := {lf['lid']}",
        f"box := {fmt_box3d(lf['R'], lf['B'], lf['V'])}",
        f"eqs := {eqs_s}",
        f"lam := {lam_s}",
    ]
    if lf["fourier"]:
        fs = "[" + ", ".join(f"⟨{i}, {fmt_rp(w)}, {ci}⟩" for i, w, ci in lf["fourier"]) + "]"
        parts.append(f"fourier := {fs}")
    if lf["weven"] is not None:
        sig, w1, w2, w3 = lf["weven"]
        parts.append(f"weven := some ⟨{fmt_rp(sig)}, {fmt_rp(w1)}, {fmt_rp(w2)}, {fmt_rp(w3)}⟩")
    if lf["ep3"]:
        es = "[" + ", ".join(f"({fmt_rp(t)}, {fmt_rp(w)})" for t, w in lf["ep3"]) + "]"
        parts.append(f"ep3 := {es}")
    return "{ " + ", ".join(parts) + " }"


def fmt_fourier_cut(e: tuple[Q, Q, Q, Q, str, Q, Q, Q, Q]) -> str:
    bLo, bHi, vLo, vHi, kind, mQ, uGlob, gB, gV = e
    obj_s = ".w1d" if kind == "w1d" else f".coupled {fmt_rp(mQ)}"
    return (
        f"⟨{fmt_rp(bLo)}, {fmt_rp(bHi)}, {fmt_rp(vLo)}, {fmt_rp(vHi)}, "
        f"{obj_s}, {fmt_rp(uGlob)}, {fmt_rp(gB)}, {fmt_rp(gV)}⟩"
    )


def fmt_fourier_excl(e: tuple[Q, Q, Q, Q]) -> str:
    bLo, bHi, vLo, vHi = e
    return f"⟨{fmt_rp(bLo)}, {fmt_rp(bHi)}, {fmt_rp(vLo)}, {fmt_rp(vHi)}⟩"


def emit_claim4_mid() -> None:
    t0 = time.perf_counter()
    shard_lids = parse_poly3d_shards(ROOT / "YuQ9/Exterior/MidPoly3D")
    info = extract_cover_structure(
        BUNDLE / "exterior_w1_mid_cover.json", shard_lids, allow_w1_gt25=True
    )
    print(
        f"[Mid] parsed in {time.perf_counter() - t0:.2f}s | counts={info['counts']} | "
        f"fourier_cuts={len(info['fourier_cuts'])} | fourier_excls={len(info['fourier_excls'])}"
    )

    # 1. YuQ9/Exterior/Claim4MidData.lean (pure Init, ZERO MidPoly3D imports)
    lines = [
        "import YuQ9.Cert.LeafPolyBridgeEval",
        "",
        "/-!",
        "# `YuQ9.Exterior.Claim4MidData`: Pure-`Init` Claim 4 Mid Partition & Dual Leaf Data",
        "",
        "Auto-generated from `exterior_w1_mid_cover.json` (`257` leaves = `64` `w1_gt_2_5` + `193` certified).",
        "ZERO Mathlib imports, ZERO `native_decide`, ZERO `sorry`.",
        "-/",
        "",
        "set_option autoImplicit false",
        "",
        "namespace YuQ9.Exterior.Claim4MidData",
        "",
        "open YuQ9.Cert",
        "open YuQ9.Cert.LeafPolyBridge",
        "",
        f"def midDomain : Box3D := {fmt_box3d(*info['domain'])}",
        "",
        "def midFourierCuts : List FourierCutEntry := [",
        ",\n".join(f"  {fmt_fourier_cut(e)}" for e in info["fourier_cuts"]),
        "]",
        "",
    ]
    for sidx, (sname, lids) in enumerate(shard_lids):
        lines.append(f"def shard_{sname} : List CertLeafData := [")
        lines.append(",\n".join(f"  {fmt_cert_leaf(info['cert_by_lid'][lid])}" for lid in lids))
        lines.append("]")
        lines.append("")
    lines.append("def midLeafShards : List (List CertLeafData) := [")
    lines.append("  " + ", ".join(f"shard_{sname}" for sname, _ in shard_lids))
    lines.append("]")
    lines.append("")
    lines.append("def midGrid : RootGrid3D ExtLeaf :=")
    lines.append("{")
    lines.append("  rPart := [" + ", ".join(fmt_qint(q) for q in info["r_part"]) + "]")
    lines.append("  bPart := [" + ", ".join(fmt_qint(q) for q in info["b_part"]) + "]")
    lines.append("  vPart := [" + ", ".join(fmt_qint(q) for q in info["v_part"]) + "]")
    lines.append("  trees := [")
    lines.append(",\n".join(f"    {fmt_tree(t)}" for t in info["root_trees"]))
    lines.append("  ]")
    lines.append("}")
    lines.append("")
    lines.append("set_option maxHeartbeats 1000000 in")
    lines.append("theorem midGrid_ok :")
    lines.append("    checkRootGrid3D (checkExtLeaf false false [] midLeafShards) midDomain midGrid = true := by")
    lines.append("  decide +kernel")
    lines.append("")
    lines.append("end YuQ9.Exterior.Claim4MidData")
    lines.append("")
    out1 = ROOT / "YuQ9/Exterior/Claim4MidData.lean"
    out1.write_text("\n".join(lines))
    print(f"Wrote {out1} ({len(lines)} lines)")

    # 2. YuQ9/Exterior/Claim4MidDataBridge.lean (pure Init, checks all 16 shards vs MidPoly3D!)
    blines = [
        "import YuQ9.Exterior.Claim4MidData",
        "import YuQ9.Exterior.MidPoly3D",
        "",
        "/-!",
        "# `YuQ9.Exterior.Claim4MidDataBridge`: Pure-`Init` `decide +kernel` Bridge Check for All 16 Mid Shards",
        "",
        "Verifies `checkShardAgainstPoly3D` on all `193` certified leaves (`579` states) against the",
        "already-compiled `YuQ9.Exterior.MidPoly3D.S00..S15.entries` without touching `Poly3DCert`.",
        "ZERO Mathlib imports, ZERO `native_decide`, ZERO `sorry`.",
        "-/",
        "",
        "set_option autoImplicit false",
        "",
        "namespace YuQ9.Exterior.Claim4MidDataBridge",
        "",
        "open YuQ9.Cert.LeafPolyBridge",
        "open YuQ9.Exterior.Claim4MidData",
        "",
    ]
    for sname, _ in shard_lids:
        blines.extend([
            "set_option maxHeartbeats 1000000 in",
            f"theorem bridge_{sname}_ok :",
            f"    checkShardAgainstPoly3D midFourierCuts false false shard_{sname} MidPoly3D.{sname}.entries = true := by",
            "  decide +kernel",
            "",
        ])
    blines.append("end YuQ9.Exterior.Claim4MidDataBridge")
    blines.append("")
    out2 = ROOT / "YuQ9/Exterior/Claim4MidDataBridge.lean"
    out2.write_text("\n".join(blines))
    print(f"Wrote {out2} ({len(blines)} lines)")


def emit_claim5a_high_rho() -> None:
    t0 = time.perf_counter()
    shard_lids = parse_poly3d_shards(ROOT / "YuQ9/Exterior/HighRhoPoly3D")
    assert len(shard_lids) == 64
    info = extract_cover_structure(
        BUNDLE / "exterior_high_rho_cover.json", shard_lids, allow_w1_gt25=False
    )
    print(
        f"[HighRho] parsed in {time.perf_counter() - t0:.2f}s | counts={info['counts']} | "
        f"fourier_cuts={len(info['fourier_cuts'])} | fourier_excls={len(info['fourier_excls'])}"
    )

    # 1. YuQ9/Exterior/Claim5aDataTables.lean
    tlines = [
        "import YuQ9.Cert.LeafPolyBridgeEval",
        "",
        "/-!",
        "# `YuQ9.Exterior.Claim5aDataTables`: Pure-`Init` Claim 5a Domain & Finite Fourier Tables",
        "",
        f"Auto-generated from `exterior_high_rho_cover.json` ({len(info['fourier_cuts'])} unique Fourier cuts,",
        f"{len(info['fourier_excls'])} unique `fourier_w1d` box exclusions).",
        "ZERO Mathlib imports, ZERO `native_decide`, ZERO `sorry`.",
        "-/",
        "",
        "set_option autoImplicit false",
        "",
        "namespace YuQ9.Exterior.Claim5aData",
        "",
        "open YuQ9.Cert",
        "open YuQ9.Cert.LeafPolyBridge",
        "",
        f"def highRhoDomain : Box3D := {fmt_box3d(*info['domain'])}",
        "",
        "def highRhoFourierCuts : List FourierCutEntry := [",
        ",\n".join(f"  {fmt_fourier_cut(e)}" for e in info["fourier_cuts"]),
        "]",
        "",
        "def highRhoFourierExcls : List FourierExclEntry := [",
        ",\n".join(f"  {fmt_fourier_excl(e)}" for e in info["fourier_excls"]),
        "]",
        "",
        "end YuQ9.Exterior.Claim5aData",
        "",
    ]
    out_t = ROOT / "YuQ9/Exterior/Claim5aDataTables.lean"
    out_t.write_text("\n".join(tlines))
    print(f"Wrote {out_t} ({len(tlines)} lines)")

    # 2. 8 leaf-data groups Claim5aDataL00..L07 (8 shards each, ZERO HighRhoPoly3D imports)
    for g in range(8):
        g_shards = shard_lids[8 * g : 8 * (g + 1)]
        llines = [
            "import YuQ9.Cert.LeafPolyBridgeEval",
            "",
            "/-!",
            f"# `YuQ9.Exterior.Claim5aDataL{g:02d}`: Pure-`Init` Claim 5a Leaf Dual Data (Shards `S{8*g:02d}..S{8*g+7:02d}`)",
            "-/",
            "",
            "set_option autoImplicit false",
            "",
            "namespace YuQ9.Exterior.Claim5aData",
            "",
            "open YuQ9.Cert",
            "open YuQ9.Cert.LeafPolyBridge",
            "",
        ]
        for sname, lids in g_shards:
            llines.append(f"def shard_{sname} : List CertLeafData := [")
            llines.append(",\n".join(f"  {fmt_cert_leaf(info['cert_by_lid'][lid])}" for lid in lids))
            llines.append("]")
            llines.append("")
        llines.append("end YuQ9.Exterior.Claim5aData")
        llines.append("")
        out_l = ROOT / f"YuQ9/Exterior/Claim5aDataL{g:02d}.lean"
        out_l.write_text("\n".join(llines))
        print(f"Wrote {out_l} ({len(llines)} lines)")

    # 3. YuQ9/Exterior/Claim5aDataGrid.lean (3 R-slabs, pure Init, ZERO HighRhoPoly3D imports)
    n_r = len(info["r_ivs"])
    n_bv = len(info["b_ivs"]) * len(info["v_ivs"])
    assert n_r == 3 and n_bv == 100
    glines = [
        "import YuQ9.Exterior.Claim5aDataTables",
        *[f"import YuQ9.Exterior.Claim5aDataL{g:02d}" for g in range(8)],
        "",
        "/-!",
        "# `YuQ9.Exterior.Claim5aDataGrid`: Pure-`Init` Claim 5a 3-Slab Partition Cover (1,717 Leaves)",
        "",
        "Verifies all `300` root trees (`1,717` leaves: `230` non-Fourier exclusions, `36` `fourier_w1d`",
        "exclusions, `1,451` certified leaves) via `decide +kernel` across `3` contiguous `r`-slabs.",
        "ZERO Mathlib imports, ZERO `HighRhoPoly3D` imports, ZERO `native_decide`, ZERO `sorry`.",
        "-/",
        "",
        "set_option autoImplicit false",
        "",
        "namespace YuQ9.Exterior.Claim5aData",
        "",
        "open YuQ9.Cert",
        "open YuQ9.Cert.LeafPolyBridge",
        "",
        "def highRhoLeafShards : List (List CertLeafData) := [",
        "  " + ", ".join(f"shard_{sname}" for sname, _ in shard_lids),
        "]",
        "",
        "private def bPartHR : List QInt := [" + ", ".join(fmt_qint(q) for q in info["b_part"]) + "]",
        "private def vPartHR : List QInt := [" + ", ".join(fmt_qint(q) for q in info["v_part"]) + "]",
        "",
    ]
    for si in range(n_r):
        rLo, rHi = info["r_ivs"][si]
        slab_trees = info["root_trees"][si * n_bv : (si + 1) * n_bv]
        glines.extend([
            f"def slab{si}Box : Box3D := {fmt_box3d((rLo, rHi), info['domain'][1], info['domain'][2])}",
            f"def slab{si}Grid : RootGrid3D ExtLeaf :=",
            "{",
            f"  rPart := [{fmt_qint(rLo)}, {fmt_qint(rHi)}]",
            "  bPart := bPartHR",
            "  vPart := vPartHR",
            "  trees := [",
            ",\n".join(f"    {fmt_tree(t)}" for t in slab_trees),
            "  ]",
            "}",
            "",
            "set_option maxHeartbeats 1000000 in",
            f"theorem slab{si}_ok :",
            f"    checkRootGrid3D (checkExtLeaf true true highRhoFourierExcls highRhoLeafShards) slab{si}Box slab{si}Grid = true := by",
            "  decide +kernel",
            "",
        ])
    glines.extend([
        "def highRhoSlabs : List Interval1Q := [",
        ",\n".join(f"  ⟨{fmt_qint(rLo)}, {fmt_qint(rHi)}⟩" for rLo, rHi in info["r_ivs"]),
        "]",
        "",
        "theorem highRhoSlabs_cover_ok :",
        "    checkIntervals1D highRhoDomain.rLo highRhoDomain.rHi highRhoSlabs = true := by",
        "  decide +kernel",
        "",
        "end YuQ9.Exterior.Claim5aData",
        "",
    ])
    out_g = ROOT / "YuQ9/Exterior/Claim5aDataGrid.lean"
    out_g.write_text("\n".join(glines))
    print(f"Wrote {out_g} ({len(glines)} lines)")

    # 4. 8 bridge-checker modules Claim5aDataB00..B07 (8 shards each)
    for g in range(8):
        g_shards = shard_lids[8 * g : 8 * (g + 1)]
        blines = [
            "import YuQ9.Exterior.Claim5aDataTables",
            f"import YuQ9.Exterior.Claim5aDataL{g:02d}",
            *[f"import YuQ9.Exterior.HighRhoPoly3D.{sname}" for sname, _ in g_shards],
            "",
            "/-!",
            f"# `YuQ9.Exterior.Claim5aDataB{g:02d}`: Pure-`Init` `decide +kernel` Bridge Check (Shards `S{8*g:02d}..S{8*g+7:02d}`)",
            "-/",
            "",
            "set_option autoImplicit false",
            "",
            f"namespace YuQ9.Exterior.Claim5aDataB{g:02d}",
            "",
            "open YuQ9.Cert.LeafPolyBridge",
            "open YuQ9.Exterior.Claim5aData",
            "",
        ]
        for sname, _ in g_shards:
            blines.extend([
                "set_option maxHeartbeats 1000000 in",
                f"theorem bridge_{sname}_ok :",
                f"    checkShardAgainstPoly3D highRhoFourierCuts true true shard_{sname} HighRhoPoly3D.{sname}.entries = true := by",
                "  decide +kernel",
                "",
            ])
        blines.append(f"end YuQ9.Exterior.Claim5aDataB{g:02d}")
        blines.append("")
        out_b = ROOT / f"YuQ9/Exterior/Claim5aDataB{g:02d}.lean"
        out_b.write_text("\n".join(blines))
        print(f"Wrote {out_b} ({len(blines)} lines)")


def main() -> None:
    emit_claim4_mid()
    emit_claim5a_high_rho()


if __name__ == "__main__":
    main()
