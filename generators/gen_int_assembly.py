#!/usr/bin/env python3
# Copyright 2026 Google LLC
# Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
"""Generate Pure-Init & Bridge Lean 4 Interior Slab Assembly Modules for YuQ9 (`q9_cover.json.gz`).

Reads:
  - refs/q9_audit_bundle/q9_cover.json.gz (release asset; see generators/README.md)
  - YuQ9/Interior/Slab{K:02d}Poly3D/S*.lean  (read-only: extracts exact shard leaf_id ordering)

Emits ONLY owned modules under `YuQ9/Interior/`:
  - YuQ9/Interior/Slab{K:02d}DataTables.lean  (pure Init)
  - YuQ9/Interior/Slab{K:02d}DataL{g:02d}.lean (pure Init, leaf dual payloads)
  - YuQ9/Interior/Slab{K:02d}DataGrid.lean    (pure Init, RootGrid3D + non-Fourier exclusions)
  - YuQ9/Interior/Slab{K:02d}DataB{g:02d}.lean (pure Init, decide +kernel bridge vs Slab{K:02d}Poly3D)
  - YuQ9/Interior/Slab{K:02d}Bridge.lean      (proves `slab{K:02d}_strict : SlabStrict rLo rHi`)
  - YuQ9/Interior/Assembly.lean               (with `--assembly`: glues all 37 slabs into `InteriorBoxStrict`)

NEVER modifies `YuQ9/Cert/*`, `YuQ9/Exterior/*`, `Slab*Poly3D*`, or `Slab*LowBeta*`!
"""
from __future__ import annotations

import argparse
import gzip
import json
import re
import sys
import time
from fractions import Fraction as Q
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parent.parent
BUNDLE = Path(__file__).resolve().parent.parent / "refs" / "q9_audit_bundle"
for _p in (str(BUNDLE), str(BUNDLE / "base_modules")):
    if _p not in sys.path:
        sys.path.insert(0, _p)

import exact_q9 as EQ9
import exact_fourier_w1d as W1D


def _prepopulate_ell_anchors() -> None:
    """Populate `EQ9._PREVERIFIED_ELL_ANCHORS` with parsed specs + verified cutoffs so
    `lorenz_rhs_arb` does not spend ~10 min/anchor re-running Python SOS verification
    (Lean's `LorenzBoundValid` theorem seam is verified independently in Lean by Track F2)."""
    adir = BUNDLE / "anchors"
    if not adir.exists():
        return
    for p in sorted(adir.glob("phi_ell_cert_*.json")):
        rel = f"anchors/{p.name}"
        if rel not in EQ9._PREVERIFIED_ELL_ANCHORS:
            cert = json.loads(p.read_text())
            sp = EQ9.CPE.parse_ell_spec(cert["spec"])
            _, r_sb_hi_q, _, _ = EQ9.CPE.verify_ell_cutoffs(sp)
            EQ9._PREVERIFIED_ELL_ANCHORS[rel] = (sp, r_sb_hi_q)


_prepopulate_ell_anchors()


def fmt_int(z: int) -> str:
    return f"({z})" if z < 0 else str(z)


def fmt_qint(q: Q) -> str:
    return f"⟨{fmt_int(q.numerator)}, {q.denominator}⟩"


def fmt_rp(q: Q) -> str:
    return f"({fmt_int(q.numerator)}, {q.denominator})"


def fmt_real_q(q: Q) -> str:
    if q.denominator == 1:
        return str(q.numerator)
    return f"{q.numerator} / {q.denominator}"


def fmt_box3d(R: tuple[Q, Q], B: tuple[Q, Q], V: tuple[Q, Q]) -> str:
    return (
        f"⟨{fmt_qint(R[0])}, {fmt_qint(R[1])}, "
        f"{fmt_qint(B[0])}, {fmt_qint(B[1])}, "
        f"{fmt_qint(V[0])}, {fmt_qint(V[1])}⟩"
    )


def _shard_sort_key(p: Path) -> tuple[int, str]:
    m = re.match(r"^[A-Za-z]+(\d+)$", p.stem)
    return (int(m.group(1)), p.stem) if m else (10**9, p.stem)


def parse_poly3d_shards(shard_dir: Path) -> list[tuple[str, list[int]]]:
    """Read already-compiled `S*.lean` shards (flat OR sub-sharded `S*/P*.lean`, read-only)
    to get exact `(shard_name, [lid...])` order."""
    shards = sorted(shard_dir.glob("S*.lean"), key=_shard_sort_key)
    assert shards, f"No S*.lean shards found in {shard_dir}"
    out: list[tuple[str, list[int]]] = []
    for sp in shards:
        txt = sp.read_text()
        triples: list[tuple[str, str]] = []
        if "List.flatten" in txt:
            pnames = re.findall(r"\b(P\d+)\.entries\b", txt)
            assert pnames, f"No P*.entries in sub-sharded {sp}"
            for pn in pnames:
                pp = shard_dir / sp.stem / f"{pn}.lean"
                ptxt = pp.read_text()
                idx = ptxt.find("def entries : List")
                end = ptxt.find("theorem entries_length", idx)
                assert idx != -1 and end != -1, f"Missing entries block in {pp}"
                triples.extend(re.findall(r"\((\d+),\s*(-?\d+),\s*leaf\d+_c[mp01]+_spec,", ptxt[idx:end]))
        else:
            idx = txt.find("def entries : List")
            end = txt.find("theorem entries_length", idx)
            assert idx != -1 and end != -1, f"Missing entries block in {sp}"
            triples = re.findall(r"\((\d+),\s*(-?\d+),\s*leaf\d+_c[mp01]+_spec,", txt[idx:end])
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


LORENZ_CH_MAP = {
    "b": ".b",
    "1-b": ".oneSubB",
    "u": ".u",
    "v": ".v",
    "f": ".f",
}


def parse_lowbeta_shards(k: int, mono_chunk: int = 2) -> tuple[bool, list[tuple[str, str, list[int]]]]:
    """Read already-compiled `Slab{k:02d}LowBeta` (sharded `L*.lean` OR monolithic `.lean`).
    Returns `(is_sharded, [(chunk_name, lean_mod_prefix, [lid...]), ...])`."""
    tag = f"Slab{k:02d}LowBeta"
    sdir = ROOT / "YuQ9" / "Interior" / tag
    if sdir.is_dir():
        shards = sorted(sdir.glob("L*.lean"), key=_shard_sort_key)
        if shards:
            out: list[tuple[str, str, list[int]]] = []
            for sp in shards:
                lids = [int(m) for m in re.findall(r"def leaf(\d+)_cm1_panels :", sp.read_text())]
                assert lids, f"No leaf*_cm1_panels in {sp}"
                out.append((sp.stem, f"{tag}.{sp.stem}", lids))
            return True, out
    mono = ROOT / "YuQ9" / "Interior" / f"{tag}.lean"
    assert mono.exists(), f"Missing {mono} and {sdir}/L*.lean"
    lids = [int(m) for m in re.findall(r"def leaf(\d+)_cm1_panels :", mono.read_text())]
    assert lids, f"No leaf*_cm1_panels in {mono}"
    out = []
    for i in range(0, len(lids), mono_chunk):
        out.append((f"M{i // mono_chunk:02d}", tag, lids[i : i + mono_chunk]))
    return False, out


def has_local_lowbeta(k: int) -> bool:
    tag = f"Slab{k:02d}LowBeta"
    sdir = ROOT / "YuQ9" / "Interior" / tag
    if sdir.is_dir() and any(sdir.glob("L*.lean")):
        return True
    return (ROOT / "YuQ9" / "Interior" / f"{tag}.lean").exists()


from concurrent.futures import ProcessPoolExecutor

_GLOBAL_W1D_CACHE: dict[tuple[str, str, str, str, int], Any] = {}


def _compute_w1d_key(skey: tuple[str, str, str, str, int]):
    """Pure worker function for computing one `(bLo, bHi, vLo, vHi, wt)` W1D/EY4 bundle."""
    b0_s, b1_s, v0_s, v1_s, wt = skey
    BB = (b0_s, b1_s)
    VV = (v0_s, v1_s)
    bl = Q(b0_s)
    if wt == 4:
        w1d_ub, g_w1d, d0_min, g_d0, ey4_specs = W1D.certify_ey4_w1d_tilted_v3_arb(BB, VV)
    elif wt == 3:
        w1d_ub, g_w1d, d0_min, g_d0, ey4_specs = W1D.certify_ey4_w1d_tilted_v2_arb(BB, VV)
    elif wt in (1, 2):
        w1d_ub, gw_1d, d0_min, gd_1d, tlines = W1D.certify_ey4_w1d_tilted_arb(BB, VV, use_cos2pi=(wt == 2))
        g_w1d = (Q(2) * bl * gw_1d, gw_1d)
        g_d0 = (Q(2) * bl * gd_1d, gd_1d)
        ey4_specs = tuple((m_s, B_s, Q(2) * bl * g_s, g_s) for m_s, B_s, g_s in tlines)
    else:
        w1d_ub, d0_min, lines = W1D.certify_ey4_w1d_envelope_arb(BB, VV)
        g_w1d = (Q(0), Q(0))
        g_d0 = (Q(0), Q(0))
        ey4_specs = tuple((m_s, B_s, Q(0), Q(0)) for m_s, B_s in lines)
    return skey, (w1d_ub, g_w1d, d0_min, g_d0, ey4_specs)


def _ser_w1d_val(val) -> list:
    w1d_ub, g_w1d, d0_min, g_d0, ey4_specs = val
    return [
        str(w1d_ub),
        [str(g_w1d[0]), str(g_w1d[1])],
        str(d0_min),
        [str(g_d0[0]), str(g_d0[1])],
        [[str(m), str(b), str(gb), str(gv)] for (m, b, gb, gv) in ey4_specs],
    ]


def _deser_w1d_val(raw: list):
    return (
        Q(raw[0]),
        (Q(raw[1][0]), Q(raw[1][1])),
        Q(raw[2]),
        (Q(raw[3][0]), Q(raw[3][1])),
        tuple((Q(x[0]), Q(x[1]), Q(x[2]), Q(x[3])) for x in raw[4]),
    )


def load_w1d_cache(path: Path | None) -> None:
    if path is None or not path.exists():
        return
    raw = json.loads(path.read_text())
    for k_str, v in raw.items():
        parts = k_str.split("|")
        skey = (parts[0], parts[1], parts[2], parts[3], int(parts[4]))
        _GLOBAL_W1D_CACHE[skey] = _deser_w1d_val(v)


def save_w1d_cache(path: Path | None) -> None:
    if path is None:
        return
    path.parent.mkdir(parents=True, exist_ok=True)
    out = {
        f"{k[0]}|{k[1]}|{k[2]}|{k[3]}|{k[4]}": _ser_w1d_val(v)
        for k, v in _GLOBAL_W1D_CACHE.items()
    }
    tmp = path.with_suffix(path.suffix + ".tmp")
    tmp.write_text(json.dumps(out))
    tmp.replace(path)


def precompute_w1d_for_slabs(slabs: list[dict[str, Any]], workers: int, cache_path: Path | None = None) -> None:
    f_idxs = [98, 115, 116, 117] + list(range(118, 133))
    needed: set[tuple[str, str, str, str, int]] = set()
    def _scan(node):
        if node["status"] == "split":
            for c in node["children"]:
                _scan(c)
        elif node["status"] == "certified":
            c = node["cert"]
            lam = c["lam"]
            if any(lam[i] != "0" and lam[i] != 0 for i in f_idxs):
                B = (Q(node["B"][0]), Q(node["B"][1]))
                V = (Q(node["V"][0]), Q(node["V"][1]))
                wt = int(c.get("w1d_tilt", 0))
                skey = (str(B[0]), str(B[1]), str(V[0]), str(V[1]), wt)
                if skey not in _GLOBAL_W1D_CACHE:
                    needed.add(skey)
    for sl in slabs:
        for r in sl["roots"]:
            _scan(r["tree"])
    if not needed:
        return
    missing = sorted(needed)
    t0 = time.perf_counter()
    print(f"[W1D precompute] {len(missing)} unique (B,V,wt) boxes on {workers} workers...", flush=True)
    done = 0
    if workers <= 1:
        for skey in missing:
            k, v = _compute_w1d_key(skey)
            _GLOBAL_W1D_CACHE[k] = v
            done += 1
    else:
        with ProcessPoolExecutor(max_workers=workers) as ex:
            for k, v in ex.map(_compute_w1d_key, missing, chunksize=8):
                _GLOBAL_W1D_CACHE[k] = v
                done += 1
                if done % 500 == 0 or done == len(missing):
                    print(f"  W1D {done}/{len(missing)} in {time.perf_counter() - t0:.1f}s", flush=True)
                    if cache_path is not None:
                        save_w1d_cache(cache_path)
    if cache_path is not None:
        save_w1d_cache(cache_path)


def _get_w1d_bundle(B: tuple[Q, Q], V: tuple[Q, Q], wt: int):
    """Exact replica of `exact_q9.q9_extra_params` W1D/EY4 extraction, cached strictly on `(B, V, wt)`."""
    skey = (str(B[0]), str(B[1]), str(V[0]), str(V[1]), wt)
    cached = _GLOBAL_W1D_CACHE.get(skey)
    if cached is not None:
        return cached
    _, res = _compute_w1d_key(skey)
    _GLOBAL_W1D_CACHE[skey] = res
    return res


def extract_slab_structure(
    sl: dict[str, Any],
    shard_lids: list[tuple[str, list[int]]] | None,
    smooth_shards: list[tuple[str, str, list[int]]] | None = None,
    need_std_payloads: bool = True,
    allow_smooth_override: bool | None = None,
) -> dict[str, Any]:
    """Walk one slab of `q9_cover.json.gz`, build row-major `PartTree3D` trees, collect all std (+ smooth) leaves.
    When `shard_lids is None` (`--stage local` / `--stage tables`), std leaves still populate `fourier_cuts`
    and `fourier_excls` in exact deterministic tree order without needing `SlabXXPoly3D`."""
    allow_smooth = bool(smooth_shards) if allow_smooth_override is None else allow_smooth_override
    lid_to_loc: dict[int, tuple[int, int]] = {}
    if shard_lids is not None:
        for sidx, (_, lids) in enumerate(shard_lids):
            for loc, lid in enumerate(lids):
                assert lid not in lid_to_loc, f"Duplicate std lid {lid}"
                lid_to_loc[lid] = (sidx, loc)

    smooth_lid_to_loc: dict[int, tuple[int, int]] = {}
    if smooth_shards:
        for ssidx, (_, _, lids) in enumerate(smooth_shards):
            for sloc, lid in enumerate(lids):
                assert lid not in smooth_lid_to_loc, f"Duplicate smooth lid {lid}"
                smooth_lid_to_loc[lid] = (ssidx, sloc)

    r_part = [Q(x) for x in sl["R_partition"]]
    b_part = [Q(x) for x in sl["B_partition"]]
    v_part = [Q(x) for x in sl["V_partition"]]
    r_ivs = list(zip(r_part[:-1], r_part[1:]))
    b_ivs = list(zip(b_part[:-1], b_part[1:]))
    v_ivs = list(zip(v_part[:-1], v_part[1:]))

    domain_R = (r_part[0], r_part[-1])
    domain_B = (b_part[0], b_part[-1])
    domain_V = (v_part[0], v_part[-1])

    fourier_cuts: list[tuple[Q, Q, Q, Q, str, Q, Q, Q, Q]] = []
    fourier_cut_map: dict[tuple[Q, Q, Q, Q, str, Q, Q, Q, Q], int] = {}

    fourier_excls: list[tuple[Q, Q, Q, Q]] = []
    fourier_excl_map: dict[tuple[Q, Q, Q, Q], int] = {}
    w1d_param_cache: dict[tuple[str, str, str, str, str, int], Any] = {}
    ey4_spec_cache: dict[tuple[str, str, str, str, int], Any] = {}
    lorenz_rhs_cache: dict[tuple[str, str, Q, Q, Q], Q] = {}

    cert_by_lid: dict[int, dict[str, Any]] = {}
    smooth_by_lid: dict[int, dict[str, Any]] = {}
    counter = [0]
    counts = {"cert_std": 0, "cert_smooth": 0, "exclNonFourier": 0, "exclFourier": 0, "lorenz_leaves": 0}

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

    def walk(node: dict[str, Any]) -> Any:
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
            if reason == "fourier_w1d":
                counts["exclFourier"] += 1
                eidx = get_excl_idx(B[0], B[1], V[0], V[1])
                return ("leaf", f".exclFourier {eidx}")
            else:
                assert reason in ("w1_range", "source_parseval", "island_khintchine", "refined", "stein97"), reason
                counts["exclNonFourier"] += 1
                return ("leaf", ".exclNonFourier")

        assert st == "certified", f"Unexpected leaf status: {st}"
        assert Q(cert["r0"]) == R[1], f"r0 != R[1] at lid={lid}"

        is_smooth = bool(cert.get("exp_y") or cert.get("erf_lin"))
        if is_smooth:
            assert allow_smooth, f"Unexpected smooth leaf lid={lid} (allow_smooth=False)"
            counts["cert_smooth"] += 1
        else:
            counts["cert_std"] += 1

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
            wt = int(cert.get("w1d_tilt", 0))
            w1d_ub, g_w1d, d0_min, g_d0, ey4_specs = _get_w1d_bundle(B, V, wt)

            for i in (98, 115, 116):
                if lam_all[i] != 0:
                    cidx = get_cut_idx(B[0], B[1], V[0], V[1], "w1d", Q(0), w1d_ub, g_w1d[0], g_w1d[1])
                    fourier_uses.append((i, lam_all[i], cidx))
            if lam_all[117] != 0:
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

        lorenz_items = []
        need_this_lorenz = (is_smooth and bool(smooth_shards)) or ((not is_smooth) and need_std_payloads)
        if cert.get("lorenz"):
            if need_this_lorenz:
                anchor = cert["anchor"]
                anc_k = json.dumps(anchor, sort_keys=True) if isinstance(anchor, dict) else str(anchor)
                for item in cert["lorenz"]:
                    wt_q = Q(item["w"])
                    if wt_q != 0:
                        ch_s = item["ch"]
                        tau_q = Q(item["tau"])
                        lkey = (anc_k, ch_s, tau_q, B[0], B[1])
                        rhs_q = lorenz_rhs_cache.get(lkey)
                        if rhs_q is None:
                            rhs_q = EQ9.lorenz_rhs_arb(anchor, ch_s, tau_q, B[0], B[1])
                            lorenz_rhs_cache[lkey] = rhs_q
                        lorenz_items.append((LORENZ_CH_MAP[ch_s], tau_q, wt_q, rhs_q))
                if lorenz_items:
                    counts["lorenz_leaves"] += 1
            else:
                if any(Q(item["w"]) != 0 for item in cert["lorenz"]):
                    counts["lorenz_leaves"] += 1

        base_rec = {
            "lid": lid,
            "R": R, "B": B, "V": V,
            "eqs": eqs,
            "lam": lam_base,
            "fourier": fourier_uses,
            "weven": weven_item,
            "ep3": ep3_items,
            "lorenz": lorenz_items,
        }
        if is_smooth:
            if not smooth_shards:
                return ("leaf", ".smooth 0 0")
            assert weven_item is None, f"Unexpected weven on smooth leaf lid={lid}"
            exp_y_items = []
            for item in cert.get("exp_y", []):
                wp, wn = Q(item["w_pos"]), Q(item["w_neg"])
                if wp != 0 or wn != 0:
                    exp_y_items.append((Q(item["g"]), wp, wn))
            erf_lin_items = []
            for item in cert.get("erf_lin", []):
                wp, wn = Q(item["w_pos"]), Q(item["w_neg"])
                if wp != 0 or wn != 0:
                    erf_lin_items.append((Q(item["beta"]), wp, wn))
            ssidx, sloc = smooth_lid_to_loc[lid]
            smooth_by_lid[lid] = {
                "base": base_rec,
                "expY": exp_y_items,
                "erfLin": erf_lin_items,
            }
            return ("leaf", f".smooth {ssidx} {sloc}")
        else:
            if shard_lids is None:
                return ("leaf", ".cert 0 0")
            sidx, loc = lid_to_loc[lid]
            cert_by_lid[lid] = base_rec
            return ("leaf", f".cert {sidx} {loc}")

    # IMPORTANT: walk in exact JSON order so `lid` matches `SlabXXPoly3D`, then reorder roots to row-major (R,B,V)!
    tree_by_box: dict[tuple[tuple[Q, Q], tuple[Q, Q], tuple[Q, Q]], Any] = {}
    for root in sl["roots"]:
        key = (
            (Q(root["R"][0]), Q(root["R"][1])),
            (Q(root["B"][0]), Q(root["B"][1])),
            (Q(root["V"][0]), Q(root["V"][1])),
        )
        assert key not in tree_by_box
        tree_by_box[key] = walk(root["tree"])

    expected_order = [(ri, bi, vi) for ri in r_ivs for bi in b_ivs for vi in v_ivs]
    assert len(tree_by_box) == len(expected_order) and set(tree_by_box.keys()) == set(expected_order)
    root_trees = [tree_by_box[k] for k in expected_order]

    if shard_lids is not None:
        assert len(cert_by_lid) == len(lid_to_loc), (len(cert_by_lid), len(lid_to_loc))
    if smooth_shards:
        assert len(smooth_by_lid) == len(smooth_lid_to_loc), (len(smooth_by_lid), len(smooth_lid_to_loc))

    return {
        "domain": (domain_R, domain_B, domain_V),
        "r_part": r_part, "b_part": b_part, "v_part": v_part,
        "r_ivs": r_ivs, "b_ivs": b_ivs, "v_ivs": v_ivs,
        "root_trees": root_trees,
        "cert_by_lid": cert_by_lid,
        "smooth_by_lid": smooth_by_lid,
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


def fmt_tree_hoisted(
    t: Any,
    hoisted_defs: list[str],
    thresh: int = 40,
    type_name: str = "PartTree3D IntLeaf",
) -> str:
    """Format a `PartTree3D` while hoisting subtrees with `>= thresh` nodes into
    `private def _ht{i} : <type_name> := ...` so deep trees never blow Lean's elaborator `maxRecDepth`."""
    def _rec(node: Any) -> tuple[str, int]:
        if node[0] == "leaf":
            return f".leaf ({node[1]})", 1
        _, ax, mid, lo, hi = node
        ax_name = {"R": ".axisR", "B": ".axisB", "V": ".axisV"}[ax]
        s_lo, n_lo = _rec(lo)
        s_hi, n_hi = _rec(hi)
        expr = f".split {ax_name} {fmt_qint(mid)} ({s_lo}) ({s_hi})"
        sz = 1 + n_lo + n_hi
        if sz >= thresh:
            name = f"_ht{len(hoisted_defs)}"
            hoisted_defs.append(f"private def {name} : {type_name} :=\n  {expr}")
            return name, 1
        return expr, sz
    expr, _ = _rec(t)
    return expr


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
    if lf["lorenz"]:
        ls = "[" + ", ".join(f"⟨{ch}, {fmt_rp(tau)}, {fmt_rp(w)}, {fmt_rp(rhs)}⟩" for ch, tau, w, rhs in lf["lorenz"]) + "]"
        parts.append(f"lorenz := {ls}")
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


def fmt_smooth_leaf(slf: dict[str, Any]) -> str:
    parts = [f"base := {fmt_cert_leaf(slf['base'])}"]
    if slf["expY"]:
        es = "[" + ", ".join(f"⟨{fmt_rp(g)}, {fmt_rp(wp)}, {fmt_rp(wn)}⟩" for g, wp, wn in slf["expY"]) + "]"
        parts.append(f"expY := {es}")
    if slf["erfLin"]:
        fs = "[" + ", ".join(f"⟨{fmt_rp(b)}, {fmt_rp(wp)}, {fmt_rp(wn)}⟩" for b, wp, wn in slf["erfLin"]) + "]"
        parts.append(f"erfLin := {fs}")
    return "{ " + ", ".join(parts) + " }"


def emit_std_slab(sl: dict[str, Any], k: int, group_size: int = 8) -> dict[str, Any]:
    """Emit pure-Init data/grid/bridge modules + `Slab{k:02d}Bridge.lean` for a zero-smooth slab `k`."""
    t0 = time.perf_counter()
    tag = f"Slab{k:02d}"
    pdir = ROOT / "YuQ9" / "Interior" / f"{tag}Poly3D"
    shard_lids = parse_poly3d_shards(pdir)
    info = extract_slab_structure(sl, shard_lids, smooth_shards=None)
    n_shards = len(shard_lids)
    n_groups = (n_shards + group_size - 1) // group_size
    print(
        f"[{tag}] parsed in {time.perf_counter() - t0:.2f}s | shards={n_shards} ({n_groups} groups) | "
        f"counts={info['counts']} | fourier_cuts={len(info['fourier_cuts'])} | fourier_excls={len(info['fourier_excls'])}"
    )

    out_dir = ROOT / "YuQ9" / "Interior"

    # 1. Slab{k:02d}DataTables.lean
    tlines = [
        "import YuQ9.Cert.LeafPolyBridgeEval",
        "",
        "/-!",
        f"# `YuQ9.Interior.{tag}DataTables`: Pure-`Init` {tag} Domain & Finite Fourier Tables",
        "",
        f"Auto-generated from `q9_cover.json.gz[slab={k}]` (`{info['counts']['cert_std']}` std certified leaves,",
        f"`{info['counts']['exclNonFourier']}` non-Fourier exclusions, `{info['counts']['exclFourier']}` `fourier_w1d` exclusions,",
        f"`{len(info['fourier_cuts'])}` unique Fourier cuts, `{len(info['fourier_excls'])}` unique Fourier excl boxes).",
        "ZERO Mathlib imports, ZERO `native_decide`, ZERO `sorry`.",
        "-/",
        "",
        "set_option autoImplicit false",
        "",
        f"namespace YuQ9.Interior.{tag}Data",
        "",
        "open YuQ9.Cert",
        "open YuQ9.Cert.LeafPolyBridge",
        "",
        f"def domain : Box3D := {fmt_box3d(*info['domain'])}",
        "",
    ]
    fcuts = info["fourier_cuts"]
    if len(fcuts) <= 200:
        tlines.append("def fourierCuts : List FourierCutEntry := [" + (
            "" if not fcuts else "\n" + ",\n".join(f"  {fmt_fourier_cut(e)}" for e in fcuts) + "\n"
        ) + "]")
    else:
        n_fc = (len(fcuts) + 199) // 200
        for ci in range(n_fc):
            ch = fcuts[200 * ci : 200 * (ci + 1)]
            tlines.append(f"private def fc_{ci:02d} : List FourierCutEntry := [\n" + ",\n".join(f"  {fmt_fourier_cut(e)}" for e in ch) + "\n]")
            tlines.append("")
        tlines.append("def fourierCuts : List FourierCutEntry :=\n  " + " ++ ".join(f"fc_{ci:02d}" for ci in range(n_fc)))
    tlines += [
        "",
        "def fourierExcls : List FourierExclEntry := [" + (
            "" if not info["fourier_excls"] else "\n" + ",\n".join(f"  {fmt_fourier_excl(e)}" for e in info["fourier_excls"]) + "\n"
        ) + "]",
        "",
        f"end YuQ9.Interior.{tag}Data",
        "",
    ]
    (out_dir / f"{tag}DataTables.lean").write_text("\n".join(tlines))

    # 2. Slab{k:02d}DataL{g:02d}.lean
    for g in range(n_groups):
        g_shards = shard_lids[group_size * g : group_size * (g + 1)]
        s0_name, s1_name = g_shards[0][0], g_shards[-1][0]
        llines = [
            "import YuQ9.Cert.LeafPolyBridgeEval",
            "",
            "/-!",
            f"# `YuQ9.Interior.{tag}DataL{g:02d}`: Pure-`Init` {tag} Leaf Dual Data (Shards `{s0_name}..{s1_name}`)",
            "-/",
            "",
            "set_option autoImplicit false",
            "",
            f"namespace YuQ9.Interior.{tag}Data",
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
        llines.append(f"end YuQ9.Interior.{tag}Data")
        llines.append("")
        (out_dir / f"{tag}DataL{g:02d}.lean").write_text("\n".join(llines))

    # 3. Slab{k:02d}DataGrid.lean (pure Init, ZERO Poly3D imports)
    n_r = len(info["r_ivs"])
    n_bv = len(info["b_ivs"]) * len(info["v_ivs"])
    glines = [
        f"import YuQ9.Interior.{tag}DataTables",
        *[f"import YuQ9.Interior.{tag}DataL{g:02d}" for g in range(n_groups)],
        "",
        "/-!",
        f"# `YuQ9.Interior.{tag}DataGrid`: Pure-`Init` {tag} {n_r}-Subslab Partition Cover",
        "",
        f"Verifies all `{len(info['root_trees'])}` root trees across `{n_r}` contiguous `r`-subslabs via `decide +kernel`.",
        "ZERO Mathlib imports, ZERO `Poly3D` imports, ZERO `native_decide`, ZERO `sorry`.",
        "-/",
        "",
        "set_option autoImplicit false",
        "",
        f"namespace YuQ9.Interior.{tag}Data",
        "",
        "open YuQ9.Cert",
        "open YuQ9.Cert.LeafPolyBridge",
        "",
        "def leafShards : List (List CertLeafData) := [",
        "  " + ", ".join(f"shard_{sname}" for sname, _ in shard_lids),
        "]",
        "",
        "private def bPartSlab : List QInt := [" + ", ".join(fmt_qint(q) for q in info["b_part"]) + "]",
        "private def vPartSlab : List QInt := [" + ", ".join(fmt_qint(q) for q in info["v_part"]) + "]",
        "",
    ]
    for si in range(n_r):
        rLo, rHi = info["r_ivs"][si]
        slab_trees = info["root_trees"][si * n_bv : (si + 1) * n_bv]
        glines.extend([
            f"def sub{si}Box : Box3D := {fmt_box3d((rLo, rHi), info['domain'][1], info['domain'][2])}",
            f"def sub{si}Grid : RootGrid3D ExtLeaf :=",
            "{",
            f"  rPart := [{fmt_qint(rLo)}, {fmt_qint(rHi)}]",
            "  bPart := bPartSlab",
            "  vPart := vPartSlab",
            "  trees := [",
            ",\n".join(f"    {fmt_tree(t)}" for t in slab_trees),
            "  ]",
            "}",
            "",
            "set_option maxHeartbeats 1000000 in",
            f"theorem sub{si}_ok :",
            f"    checkRootGrid3D (checkExtLeaf true true fourierExcls leafShards) sub{si}Box sub{si}Grid = true := by",
            "  decide +kernel",
            "",
        ])
    glines.extend([
        "def subSlabs : List Interval1Q := [",
        ",\n".join(f"  ⟨{fmt_qint(rLo)}, {fmt_qint(rHi)}⟩" for rLo, rHi in info["r_ivs"]),
        "]",
        "",
        "theorem subSlabs_cover_ok :",
        "    checkIntervals1D domain.rLo domain.rHi subSlabs = true := by",
        "  decide +kernel",
        "",
        f"end YuQ9.Interior.{tag}Data",
        "",
    ])
    (out_dir / f"{tag}DataGrid.lean").write_text("\n".join(glines))

    # 4. Slab{k:02d}DataB{g:02d}.lean (pure Init, checks against Slab{k:02d}Poly3D.S*.entries!)
    for g in range(n_groups):
        g_shards = shard_lids[group_size * g : group_size * (g + 1)]
        s0_name, s1_name = g_shards[0][0], g_shards[-1][0]
        blines = [
            f"import YuQ9.Interior.{tag}DataTables",
            f"import YuQ9.Interior.{tag}DataL{g:02d}",
            *[f"import YuQ9.Interior.{tag}Poly3D.{sname}" for sname, _ in g_shards],
            "",
            "/-!",
            f"# `YuQ9.Interior.{tag}DataB{g:02d}`: Pure-`Init` `decide +kernel` Bridge Check (Shards `{s0_name}..{s1_name}`)",
            "-/",
            "",
            "set_option autoImplicit false",
            "",
            f"namespace YuQ9.Interior.{tag}DataB{g:02d}",
            "",
            "open YuQ9.Cert.LeafPolyBridge",
            f"open YuQ9.Interior.{tag}Data",
            "",
        ]
        for sname, _ in g_shards:
            blines.extend([
                "set_option maxHeartbeats 1000000 in",
                f"theorem bridge_{sname}_ok :",
                f"    checkShardAgainstPoly3D fourierCuts true true shard_{sname} {tag}Poly3D.{sname}.entries = true := by",
                "  decide +kernel",
                "",
            ])
        blines.append(f"end YuQ9.Interior.{tag}DataB{g:02d}")
        blines.append("")
        (out_dir / f"{tag}DataB{g:02d}.lean").write_text("\n".join(blines))

    # 5. Slab{k:02d}Bridge.lean (Mathlib soundness theorem)
    has_fcut = len(info["fourier_cuts"]) > 0
    has_fexcl = len(info["fourier_excls"]) > 0
    has_lorenz = info["counts"]["lorenz_leaves"] > 0
    rLo_q, rHi_q = info["domain"][0]

    mlines = [
        "import YuQ9.Interior.SlabSoundCore",
        f"import YuQ9.Interior.{tag}DataGrid",
        *[f"import YuQ9.Interior.{tag}DataB{g:02d}" for g in range(n_groups)],
        "",
        "/-!",
        f"# `YuQ9.Interior.{tag}Bridge`: End-to-End Interior Slab {k:02d} (`ρ ∈ [{rLo_q}, {rHi_q}]`)",
        "",
        f"Assembles all `{info['counts']['cert_std']}` certified std leaves (`{3 * info['counts']['cert_std']}` states",
        f"across `{n_shards}` `Poly3D` shards) and `{info['counts']['exclNonFourier'] + info['counts']['exclFourier']}` excluded leaves",
        f"(`{info['counts']['exclNonFourier']}` non-Fourier, `{info['counts']['exclFourier']}` `fourier_w1d`) into `SlabStrict`.",
        "-/",
        "",
        "set_option autoImplicit false",
        "",
        "namespace YuQ9.Interior",
        "",
        "open YuQ9.Cert YuQ9.Cert.LeafPolyBridge",
        f"open YuQ9.Interior.{tag}Data",
        "",
    ]
    if has_fcut:
        mlines.extend([
            f"/-- Finite `{len(info['fourier_cuts'])}`-entry Fourier cut validity hypothesis for {tag}. -/",
            f"def {tag}FourierCutHyp : Prop :=",
            f"  ∀ e ∈ {tag}Data.fourierCuts, FourierCutValid e",
            "",
        ])
    if has_fexcl:
        mlines.extend([
            f"/-- Finite `{len(info['fourier_excls'])}`-entry `fourier_w1d` box exclusion hypothesis for {tag}. -/",
            f"def {tag}FourierExclHyp : Prop :=",
            f"  ∀ e ∈ {tag}Data.fourierExcls, FourierExclValid e",
            "",
        ])
    if has_lorenz:
        mlines.extend([
            f"/-- Lorenz cut validity hypothesis for {tag} (seam for Track F2 `YuQ9.Ell.SOSChannelSound`). -/",
            f"def {tag}LorenzHyp : Prop :=",
            f"  ∀ sh ∈ {tag}Data.leafShards, ∀ lf ∈ sh, ∀ u ∈ lf.lorenz,",
            "    LorenzCutValid lf.box.rHi.toReal lf.box.bLo.toReal lf.box.bHi.toReal u",
            "",
        ])
    else:
        mlines.extend([
            f"private theorem {tag.lower()}Shards_noLorenz :",
            f"    shardsNoLorenz {tag}Data.leafShards = true := by",
            "  decide +kernel",
            "",
        ])

    for si in range(n_r):
        mlines.append(f"private theorem {tag.lower()}_sub{si}_noW1Gt25 : gridNoW1Gt25 {tag}Data.sub{si}Grid = true := by decide +kernel")
    mlines.append("")

    # Certified shards proof
    cert_args = []
    if has_fcut:
        cert_args.append(f"(hFCut : {tag}FourierCutHyp)")
    if has_lorenz:
        cert_args.append(f"(hLor : {tag}LorenzHyp)")
    fcut_term = "hFCut" if has_fcut else f"(fun _ h => by simp [{tag}Data.fourierCuts] at h)"
    step_fn = "shard_step_lorenz" if has_lorenz else "shard_step_noLorenz"

    mlines.append(f"private theorem {tag.lower()}LeafShards_certified " + " ".join(cert_args) + " :")
    mlines.append(f"    ∀ sh ∈ {tag}Data.leafShards, ∀ lf ∈ sh, LeafCertified true true lf := by")
    mlines.append("  refine (")
    for sidx, (sname, _) in enumerate(shard_lids):
        g = sidx // group_size
        mlines.append(f"    {step_fn} {fcut_term} {tag}DataB{g:02d}.bridge_{sname}_ok {tag}Poly3D.{sname}.entries_ok <|")
    tail_arg = "hLor" if has_lorenz else f"{tag.lower()}Shards_noLorenz"
    mlines.append(f"    (fun _ _ hs => by cases hs)) {tail_arg}")
    mlines.append("")

    # Headline slab theorem
    thm_args = []
    if has_fcut:
        thm_args.append(f"(hFCut : {tag}FourierCutHyp)")
    if has_fexcl:
        thm_args.append(f"(hFExcl : {tag}FourierExclHyp)")
    if has_lorenz:
        thm_args.append(f"(hLor : {tag}LorenzHyp)")

    args_str = (" " + " ".join(thm_args)) if thm_args else ""
    fexcl_term = "hFExcl" if has_fexcl else f"(fun _ h => by simp [{tag}Data.fourierExcls] at h)"
    cert_call_args = []
    if has_fcut:
        cert_call_args.append("hFCut")
    if has_lorenz:
        cert_call_args.append("hLor")
    cert_call = f"({tag.lower()}LeafShards_certified" + ("" if not cert_call_args else " " + " ".join(cert_call_args)) + ")"

    mlines.extend([
        f"/-- **Interior {tag} (`ρ ∈ [{rLo_q}, {rHi_q}]`)**: strict `< F₉(ρ)` on `InInteriorD`. -/",
        f"theorem slab{k:02d}_strict{args_str} : SlabStrict ({fmt_real_q(rLo_q)}) ({fmt_real_q(rHi_q)}) := by",
        f"  have hSub : ∀ iv ∈ {tag}Data.subSlabs, ∃ g : RootGrid3D ExtLeaf,",
        f"      checkRootGrid3D (checkExtLeaf true true {tag}Data.fourierExcls {tag}Data.leafShards)",
        f"        ⟨iv.lo, iv.hi, {tag}Data.domain.bLo, {tag}Data.domain.bHi, {tag}Data.domain.vLo, {tag}Data.domain.vHi⟩ g = true ∧",
        "      gridNoW1Gt25 g = true := by",
        "    intro iv hiv",
        f"    simp only [{tag}Data.subSlabs, List.mem_cons, List.not_mem_nil, or_false] at hiv",
        "    rcases hiv with " + " | ".join(["rfl"] * n_r),
    ])
    for si in range(n_r):
        mlines.append(f"    · exact ⟨{tag}Data.sub{si}Grid, {tag}Data.sub{si}_ok, {tag.lower()}_sub{si}_noW1Gt25⟩")
    mlines.extend([
        f"  rw [← show {tag}Data.domain.rLo.toReal = {fmt_real_q(rLo_q)} by simp [{tag}Data.domain, QInt.toReal],",
        f"      ← show {tag}Data.domain.rHi.toReal = {fmt_real_q(rHi_q)} by simp [{tag}Data.domain, QInt.toReal]]",
        "  intro N g i₀ ρ",
        f"  exact slabStrict_of_std_slabs (domain := {tag}Data.domain) (subSlabs := {tag}Data.subSlabs)",
        f"    (exclTable := {tag}Data.fourierExcls) (leafShards := {tag}Data.leafShards)",
        f"    (by simp [{tag}Data.domain, QInt.toReal])",
        f"    (by simp [{tag}Data.domain, QInt.toReal])",
        f"    (by simp [{tag}Data.domain, QInt.toReal])",
        f"    (by simp [{tag}Data.domain, QInt.toReal])",
        f"    {tag}Data.subSlabs_cover_ok hSub {fexcl_term} {cert_call}",
        "",
        "end YuQ9.Interior",
        "",
    ])
    (out_dir / f"{tag}Bridge.lean").write_text("\n".join(mlines))

    return {
        "k": k,
        "rLo": rLo_q,
        "rHi": rHi_q,
        "n_groups": n_groups,
        "n_shards": n_shards,
        "has_fcut": has_fcut,
        "has_fexcl": has_fexcl,
        "has_lorenz": has_lorenz,
        "counts": info["counts"],
    }


def emit_int_slab(
    sl: dict[str, Any],
    k: int,
    group_size: int = 8,
    smooth_group_size: int = 4,
    mono_chunk: int = 2,
    n_panels: int = 32,
) -> dict[str, Any]:
    """Emit pure-Init std + smooth data/grid/bridge modules + `Slab{k:02d}Bridge.lean` for a slab WITH smooth leaves."""
    t0 = time.perf_counter()
    tag = f"Slab{k:02d}"
    pdir = ROOT / "YuQ9" / "Interior" / f"{tag}Poly3D"
    shard_lids = parse_poly3d_shards(pdir)
    is_sharded_lb, smooth_shards = parse_lowbeta_shards(k, mono_chunk=mono_chunk)
    info = extract_slab_structure(sl, shard_lids, smooth_shards=smooth_shards)
    n_shards = len(shard_lids)
    n_groups = (n_shards + group_size - 1) // group_size
    n_sm_shards = len(smooth_shards)
    sm_grp = n_sm_shards if not is_sharded_lb else smooth_group_size
    n_sm_groups = (n_sm_shards + sm_grp - 1) // sm_grp
    print(
        f"[{tag}] parsed in {time.perf_counter() - t0:.2f}s | std_shards={n_shards} ({n_groups}g) | "
        f"smooth_shards={n_sm_shards} ({n_sm_groups}g, sharded_lb={is_sharded_lb}) | "
        f"counts={info['counts']} | fourier_cuts={len(info['fourier_cuts'])} | fourier_excls={len(info['fourier_excls'])}"
    )

    out_dir = ROOT / "YuQ9" / "Interior"

    # 1. Slab{k:02d}DataTables.lean
    tlines = [
        "import YuQ9.Cert.LeafPolyBridgeEval",
        "",
        "/-!",
        f"# `YuQ9.Interior.{tag}DataTables`: Pure-`Init` {tag} Domain & Finite Fourier Tables",
        "",
        f"Auto-generated from `q9_cover.json.gz[slab={k}]` (`{info['counts']['cert_std']}` std +",
        f"`{info['counts']['cert_smooth']}` smooth certified leaves, `{info['counts']['exclNonFourier']}` non-Fourier +",
        f"`{info['counts']['exclFourier']}` `fourier_w1d` exclusions, `{len(info['fourier_cuts'])}` unique Fourier cuts,",
        f"`{len(info['fourier_excls'])}` unique Fourier excl boxes).",
        "ZERO Mathlib imports, ZERO `native_decide`, ZERO `sorry`.",
        "-/",
        "",
        "set_option autoImplicit false",
        "",
        f"namespace YuQ9.Interior.{tag}Data",
        "",
        "open YuQ9.Cert",
        "open YuQ9.Cert.LeafPolyBridge",
        "",
        f"def domain : Box3D := {fmt_box3d(*info['domain'])}",
        "",
    ]
    fcuts = info["fourier_cuts"]
    if len(fcuts) <= 200:
        tlines.append("def fourierCuts : List FourierCutEntry := [" + (
            "" if not fcuts else "\n" + ",\n".join(f"  {fmt_fourier_cut(e)}" for e in fcuts) + "\n"
        ) + "]")
    else:
        n_fc = (len(fcuts) + 199) // 200
        for ci in range(n_fc):
            ch = fcuts[200 * ci : 200 * (ci + 1)]
            tlines.append(f"private def fc_{ci:02d} : List FourierCutEntry := [\n" + ",\n".join(f"  {fmt_fourier_cut(e)}" for e in ch) + "\n]")
            tlines.append("")
        tlines.append("def fourierCuts : List FourierCutEntry :=\n  " + " ++ ".join(f"fc_{ci:02d}" for ci in range(n_fc)))
    tlines += [
        "",
        "def fourierExcls : List FourierExclEntry := [" + (
            "" if not info["fourier_excls"] else "\n" + ",\n".join(f"  {fmt_fourier_excl(e)}" for e in info["fourier_excls"]) + "\n"
        ) + "]",
        "",
        f"end YuQ9.Interior.{tag}Data",
        "",
    ]
    (out_dir / f"{tag}DataTables.lean").write_text("\n".join(tlines))

    # 2. Std leaf data Slab{k:02d}DataL{g:02d}.lean
    for g in range(n_groups):
        g_shards = shard_lids[group_size * g : group_size * (g + 1)]
        s0_name, s1_name = g_shards[0][0], g_shards[-1][0]
        llines = [
            "import YuQ9.Cert.LeafPolyBridgeEval",
            "",
            "/-!",
            f"# `YuQ9.Interior.{tag}DataL{g:02d}`: Pure-`Init` {tag} Std Leaf Dual Data (`{s0_name}..{s1_name}`)",
            "-/",
            "",
            "set_option autoImplicit false",
            "",
            f"namespace YuQ9.Interior.{tag}Data",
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
        llines.append(f"end YuQ9.Interior.{tag}Data")
        llines.append("")
        (out_dir / f"{tag}DataL{g:02d}.lean").write_text("\n".join(llines))

    # 3. Smooth leaf data Slab{k:02d}DataSmoothL{sg:02d}.lean
    for sg in range(n_sm_groups):
        g_sm = smooth_shards[sm_grp * sg : sm_grp * (sg + 1)]
        s0_name, s1_name = g_sm[0][0], g_sm[-1][0]
        slines = [
            "import YuQ9.Interior.SmoothBridgeEval",
            "",
            "/-!",
            f"# `YuQ9.Interior.{tag}DataSmoothL{sg:02d}`: Pure-`Init` {tag} Smooth Leaf Dual Data (`{s0_name}..{s1_name}`)",
            "-/",
            "",
            "set_option autoImplicit false",
            "",
            f"namespace YuQ9.Interior.{tag}Data",
            "",
            "open YuQ9.Cert",
            "open YuQ9.Cert.LeafPolyBridge",
            "open YuQ9.Interior.SmoothBridge",
            "",
        ]
        for cname, _, lids in g_sm:
            slines.append(f"def smoothShard_{cname} : List SmoothLeafData := [")
            slines.append(",\n".join(f"  {fmt_smooth_leaf(info['smooth_by_lid'][lid])}" for lid in lids))
            slines.append("]")
            slines.append("")
        slines.append(f"end YuQ9.Interior.{tag}Data")
        slines.append("")
        (out_dir / f"{tag}DataSmoothL{sg:02d}.lean").write_text("\n".join(slines))

    # 4. Slab{k:02d}DataGrid.lean (pure Init, RootGrid3D IntLeaf!)
    n_r = len(info["r_ivs"])
    n_bv = len(info["b_ivs"]) * len(info["v_ivs"])
    glines = [
        f"import YuQ9.Interior.{tag}DataTables",
        *[f"import YuQ9.Interior.{tag}DataL{g:02d}" for g in range(n_groups)],
        *[f"import YuQ9.Interior.{tag}DataSmoothL{sg:02d}" for sg in range(n_sm_groups)],
        "",
        "/-!",
        f"# `YuQ9.Interior.{tag}DataGrid`: Pure-`Init` {tag} {n_r}-Subslab Partition Cover (Std + Smooth)",
        "-/",
        "",
        "set_option autoImplicit false",
        "",
        f"namespace YuQ9.Interior.{tag}Data",
        "",
        "open YuQ9.Cert",
        "open YuQ9.Cert.LeafPolyBridge",
        "open YuQ9.Interior.SmoothBridge",
        "",
        "def leafShards : List (List CertLeafData) := [",
        "  " + ", ".join(f"shard_{sname}" for sname, _ in shard_lids),
        "]",
        "",
        "def smoothShards : List (List SmoothLeafData) := [",
        "  " + ", ".join(f"smoothShard_{cname}" for cname, _, _ in smooth_shards),
        "]",
        "",
        "private def bPartSlab : List QInt := [" + ", ".join(fmt_qint(q) for q in info["b_part"]) + "]",
        "private def vPartSlab : List QInt := [" + ", ".join(fmt_qint(q) for q in info["v_part"]) + "]",
        "",
    ]
    for si in range(n_r):
        rLo, rHi = info["r_ivs"][si]
        slab_trees = info["root_trees"][si * n_bv : (si + 1) * n_bv]
        glines.extend([
            f"def sub{si}Box : Box3D := {fmt_box3d((rLo, rHi), info['domain'][1], info['domain'][2])}",
            f"def sub{si}Grid : RootGrid3D IntLeaf :=",
            "{",
            f"  rPart := [{fmt_qint(rLo)}, {fmt_qint(rHi)}]",
            "  bPart := bPartSlab",
            "  vPart := vPartSlab",
            "  trees := [",
            ",\n".join(f"    {fmt_tree(t)}" for t in slab_trees),
            "  ]",
            "}",
            "",
            "set_option maxHeartbeats 1000000 in",
            f"theorem sub{si}_ok :",
            f"    checkRootGrid3D (checkIntLeaf true true fourierExcls leafShards smoothShards) sub{si}Box sub{si}Grid = true := by",
            "  decide +kernel",
            "",
        ])
    glines.extend([
        "def subSlabs : List Interval1Q := [",
        ",\n".join(f"  ⟨{fmt_qint(rLo)}, {fmt_qint(rHi)}⟩" for rLo, rHi in info["r_ivs"]),
        "]",
        "",
        "theorem subSlabs_cover_ok :",
        "    checkIntervals1D domain.rLo domain.rHi subSlabs = true := by",
        "  decide +kernel",
        "",
        f"end YuQ9.Interior.{tag}Data",
        "",
    ])
    (out_dir / f"{tag}DataGrid.lean").write_text("\n".join(glines))

    # 5. Std bridge shards Slab{k:02d}DataB{g:02d}.lean
    for g in range(n_groups):
        g_shards = shard_lids[group_size * g : group_size * (g + 1)]
        s0_name, s1_name = g_shards[0][0], g_shards[-1][0]
        blines = [
            f"import YuQ9.Interior.{tag}DataTables",
            f"import YuQ9.Interior.{tag}DataL{g:02d}",
            *[f"import YuQ9.Interior.{tag}Poly3D.{sname}" for sname, _ in g_shards],
            "",
            "/-!",
            f"# `YuQ9.Interior.{tag}DataB{g:02d}`: Pure-`Init` Std Bridge Check (`{s0_name}..{s1_name}`)",
            "-/",
            "",
            "set_option autoImplicit false",
            "",
            f"namespace YuQ9.Interior.{tag}DataB{g:02d}",
            "",
            "open YuQ9.Cert.LeafPolyBridge",
            f"open YuQ9.Interior.{tag}Data",
            "",
        ]
        for sname, _ in g_shards:
            blines.extend([
                "set_option maxHeartbeats 1000000 in",
                f"theorem bridge_{sname}_ok :",
                f"    checkShardAgainstPoly3D fourierCuts true true shard_{sname} {tag}Poly3D.{sname}.entries = true := by",
                "  decide +kernel",
                "",
            ])
        blines.append(f"end YuQ9.Interior.{tag}DataB{g:02d}")
        blines.append("")
        (out_dir / f"{tag}DataB{g:02d}.lean").write_text("\n".join(blines))

    # 6. Smooth bridge shards Slab{k:02d}DataSmoothB{sg:02d}.lean (pure Init!)
    for sg in range(n_sm_groups):
        g_sm = smooth_shards[sm_grp * sg : sm_grp * (sg + 1)]
        s0_name, s1_name = g_sm[0][0], g_sm[-1][0]
        imp_mods = sorted({f"YuQ9.Interior.{mp}" for _, mp, _ in g_sm})
        sblines = [
            f"import YuQ9.Interior.{tag}DataTables",
            f"import YuQ9.Interior.{tag}DataSmoothL{sg:02d}",
            *[f"import {m}" for m in imp_mods],
            "",
            "/-!",
            f"# `YuQ9.Interior.{tag}DataSmoothB{sg:02d}`: Pure-`Init` Smooth Bridge Check (`{s0_name}..{s1_name}`)",
            "-/",
            "",
            "set_option autoImplicit false",
            "",
            f"namespace YuQ9.Interior.{tag}DataSmoothB{sg:02d}",
            "",
            "open YuQ9.Cert.Poly3D",
            "open YuQ9.Cert.LeafPolyBridge",
            "open YuQ9.Interior.SmoothBridge",
            f"open YuQ9.Interior.{tag}Data",
            "",
        ]
        for cname, mp, lids in g_sm:
            # tails list + _ok
            t_items = []
            t_ok_lems = []
            p_parts = []
            p_ok_lems = []
            for lid in lids:
                for cval, ctag in [(-1, "cm1"), (0, "c0"), (1, "cp1")]:
                    t_items.append(
                        f"  ({lid}, {fmt_int(cval)}, {mp}.leaf{lid}_{ctag}_tail_spec, {mp}.leaf{lid}_{ctag}_tail0_cert)"
                    )
                    t_ok_lems.extend([
                        f"{mp}.leaf{lid}_{ctag}_tail_ok",
                        f"{mp}.leaf{lid}_{ctag}_tail0_ok",
                    ])
                    p_parts.append(f"{mp}.leaf{lid}_{ctag}_panels")
                    p_ok_lems.append(f"{mp}.leaf{lid}_{ctag}_panels_ok")
            sblines.extend([
                f"def tails_{cname} : List (Nat × Int × Poly3DSpec × PanelCert3D) := [",
                ",\n".join(t_items),
                "]",
                "",
                f"theorem tails_{cname}_ok :",
                f"    tails_{cname}.all (fun e => checkTail3D e.2.2.1 && checkPanel3D e.2.2.1 e.2.2.2) = true := by",
                f"  simp only [tails_{cname}, List.all_cons, List.all_nil, Bool.and_true,",
                "    " + ", ".join(t_ok_lems) + "]",
                "",
                f"def panels_{cname} : List (Nat × Int × Poly3DSpec × PanelCert3D) :=",
                "  " + " ++ ".join(p_parts),
                "",
                f"theorem panels_{cname}_ok :",
                f"    panels_{cname}.all (fun e => checkPanel3D e.2.2.1 e.2.2.2) = true := by",
                f"  simp only [panels_{cname}, List.all_append, Bool.and_true,",
                "    " + ", ".join(p_ok_lems) + "]",
                "",
                "set_option maxHeartbeats 1000000 in",
                f"theorem smooth_bridge_{cname}_ok :",
                f"    checkSmoothShardAgainstLowBeta fourierCuts true true {n_panels} smoothShard_{cname} tails_{cname} panels_{cname} = true := by",
                "  decide +kernel",
                "",
            ])
        sblines.append(f"end YuQ9.Interior.{tag}DataSmoothB{sg:02d}")
        sblines.append("")
        (out_dir / f"{tag}DataSmoothB{sg:02d}.lean").write_text("\n".join(sblines))

    # 7. Slab{k:02d}Bridge.lean (Mathlib soundness theorem using SmoothBridgeSound!)
    has_fcut = len(info["fourier_cuts"]) > 0
    has_fexcl = len(info["fourier_excls"]) > 0
    has_lorenz_std = any(lf["lorenz"] for lf in info["cert_by_lid"].values())
    has_lorenz_sm = any(slf["base"]["lorenz"] for slf in info["smooth_by_lid"].values())
    has_lorenz = has_lorenz_std or has_lorenz_sm
    rLo_q, rHi_q = info["domain"][0]

    mlines = [
        "import YuQ9.Interior.SmoothBridgeSound",
        f"import YuQ9.Interior.{tag}DataGrid",
        *[f"import YuQ9.Interior.{tag}DataB{g:02d}" for g in range(n_groups)],
        *[f"import YuQ9.Interior.{tag}DataSmoothB{sg:02d}" for sg in range(n_sm_groups)],
        "",
        "/-!",
        f"# `YuQ9.Interior.{tag}Bridge`: End-to-End Interior Slab {k:02d} (`ρ ∈ [{rLo_q}, {rHi_q}]`, Std + Smooth)",
        "",
        f"Assembles `{info['counts']['cert_std']}` std leaves (`{n_shards}` `Poly3D` shards),",
        f"`{info['counts']['cert_smooth']}` smooth leaves (`{n_sm_shards}` `LowBeta` shards), and",
        f"`{info['counts']['exclNonFourier'] + info['counts']['exclFourier']}` excluded leaves into `SlabStrict`.",
        "-/",
        "",
        "set_option autoImplicit false",
        "",
        "namespace YuQ9.Interior",
        "",
        "open YuQ9.Cert YuQ9.Cert.LeafPolyBridge YuQ9.Interior.SmoothBridge",
        f"open YuQ9.Interior.{tag}Data",
        "",
    ]
    if has_fcut:
        mlines.extend([
            f"def {tag}FourierCutHyp : Prop := ∀ e ∈ {tag}Data.fourierCuts, FourierCutValid e",
            "",
        ])
    if has_fexcl:
        mlines.extend([
            f"def {tag}FourierExclHyp : Prop := ∀ e ∈ {tag}Data.fourierExcls, FourierExclValid e",
            "",
        ])
    if has_lorenz_std:
        mlines.extend([
            f"def {tag}StdLorenzHyp : Prop :=",
            f"  ∀ sh ∈ {tag}Data.leafShards, ∀ lf ∈ sh, ∀ u ∈ lf.lorenz,",
            "    LorenzCutValid lf.box.rHi.toReal lf.box.bLo.toReal lf.box.bHi.toReal u",
            "",
        ])
    else:
        mlines.extend([
            f"private theorem {tag.lower()}StdShards_noLorenz : shardsNoLorenz {tag}Data.leafShards = true := by decide +kernel",
            "",
        ])
    if has_lorenz_sm:
        mlines.extend([
            f"def {tag}SmoothLorenzHyp : Prop :=",
            f"  ∀ sh ∈ {tag}Data.smoothShards, ∀ lf ∈ sh, ∀ u ∈ lf.base.lorenz,",
            "    LorenzCutValid lf.base.box.rHi.toReal lf.base.box.bLo.toReal lf.base.box.bHi.toReal u",
            "",
        ])
    else:
        mlines.extend([
            f"private theorem {tag.lower()}SmoothShards_noLorenz : {tag}Data.smoothShards.all smoothShardNoLorenz = true := by decide +kernel",
            "",
        ])

    fcut_term = "hFCut" if has_fcut else f"(fun _ h => by simp [{tag}Data.fourierCuts] at h)"
    std_args = []
    if has_fcut:
        std_args.append(f"(hFCut : {tag}FourierCutHyp)")
    if has_lorenz_std:
        std_args.append(f"(hStdLor : {tag}StdLorenzHyp)")
    std_step = "shard_step_lorenz" if has_lorenz_std else "shard_step_noLorenz"
    mlines.append(f"private theorem {tag.lower()}StdShards_certified " + " ".join(std_args) + " :")
    mlines.append(f"    ∀ sh ∈ {tag}Data.leafShards, ∀ lf ∈ sh, LeafCertified true true lf := by")
    mlines.append("  refine (")
    for sidx, (sname, _) in enumerate(shard_lids):
        g = sidx // group_size
        mlines.append(f"    {std_step} {fcut_term} {tag}DataB{g:02d}.bridge_{sname}_ok {tag}Poly3D.{sname}.entries_ok <|")
    mlines.append(f"    (fun _ _ hs => by cases hs)) " + ("hStdLor" if has_lorenz_std else f"{tag.lower()}StdShards_noLorenz"))
    mlines.append("")

    sm_args = []
    if has_fcut:
        sm_args.append(f"(hFCut : {tag}FourierCutHyp)")
    if has_lorenz_sm:
        sm_args.append(f"(hSmLor : {tag}SmoothLorenzHyp)")
    sm_step = "smoothShard_step_lorenz" if has_lorenz_sm else "smoothShard_step_noLorenz"
    mlines.append(f"private theorem {tag.lower()}SmoothShards_certified " + " ".join(sm_args) + " :")
    mlines.append(f"    ∀ sh ∈ {tag}Data.smoothShards, ∀ lf ∈ sh, SmoothLeafCertified true true lf := by")
    mlines.append("  refine (")
    for ssidx, (cname, _, _) in enumerate(smooth_shards):
        sg = ssidx // sm_grp
        mlines.append(
            f"    {sm_step} {fcut_term} {tag}DataSmoothB{sg:02d}.smooth_bridge_{cname}_ok "
            f"{tag}DataSmoothB{sg:02d}.tails_{cname}_ok {tag}DataSmoothB{sg:02d}.panels_{cname}_ok <|"
        )
    mlines.append(f"    (fun _ _ hs => by cases hs)) " + ("hSmLor" if has_lorenz_sm else f"{tag.lower()}SmoothShards_noLorenz"))
    mlines.append("")

    thm_args = []
    if has_fcut:
        thm_args.append(f"(hFCut : {tag}FourierCutHyp)")
    if has_fexcl:
        thm_args.append(f"(hFExcl : {tag}FourierExclHyp)")
    if has_lorenz_std:
        thm_args.append(f"(hStdLor : {tag}StdLorenzHyp)")
    if has_lorenz_sm:
        thm_args.append(f"(hSmLor : {tag}SmoothLorenzHyp)")
    args_str = (" " + " ".join(thm_args)) if thm_args else ""
    fexcl_term = "hFExcl" if has_fexcl else f"(fun _ h => by simp [{tag}Data.fourierExcls] at h)"
    std_call = f"({tag.lower()}StdShards_certified" + ("".join(f" {x}" for x in (["hFCut"] if has_fcut else []) + (["hStdLor"] if has_lorenz_std else []))) + ")"
    sm_call = f"({tag.lower()}SmoothShards_certified" + ("".join(f" {x}" for x in (["hFCut"] if has_fcut else []) + (["hSmLor"] if has_lorenz_sm else []))) + ")"

    mlines.extend([
        f"/-- **Interior {tag} (`ρ ∈ [{rLo_q}, {rHi_q}]`, Std + Smooth)**: strict `< F₉(ρ)` on `InInteriorD`. -/",
        f"theorem slab{k:02d}_strict{args_str} : SlabStrict ({fmt_real_q(rLo_q)}) ({fmt_real_q(rHi_q)}) := by",
        f"  have hSub : ∀ iv ∈ {tag}Data.subSlabs, ∃ g : RootGrid3D IntLeaf,",
        f"      checkRootGrid3D (checkIntLeaf true true {tag}Data.fourierExcls {tag}Data.leafShards {tag}Data.smoothShards)",
        f"        ⟨iv.lo, iv.hi, {tag}Data.domain.bLo, {tag}Data.domain.bHi, {tag}Data.domain.vLo, {tag}Data.domain.vHi⟩ g = true := by",
        "    intro iv hiv",
        f"    simp only [{tag}Data.subSlabs, List.mem_cons, List.not_mem_nil, or_false] at hiv",
        "    rcases hiv with " + " | ".join(["rfl"] * n_r),
    ])
    for si in range(n_r):
        mlines.append(f"    · exact ⟨{tag}Data.sub{si}Grid, {tag}Data.sub{si}_ok⟩")
    mlines.extend([
        f"  rw [← show {tag}Data.domain.rLo.toReal = {fmt_real_q(rLo_q)} by simp [{tag}Data.domain, QInt.toReal],",
        f"      ← show {tag}Data.domain.rHi.toReal = {fmt_real_q(rHi_q)} by simp [{tag}Data.domain, QInt.toReal]]",
        "  intro N g i₀ ρ",
        f"  exact slabStrict_of_int_slabs (domain := {tag}Data.domain) (subSlabs := {tag}Data.subSlabs)",
        f"    (exclTable := {tag}Data.fourierExcls) (stdShards := {tag}Data.leafShards) (smoothShards := {tag}Data.smoothShards)",
        f"    (by simp [{tag}Data.domain, QInt.toReal])",
        f"    (by simp [{tag}Data.domain, QInt.toReal])",
        f"    (by simp [{tag}Data.domain, QInt.toReal])",
        f"    (by simp [{tag}Data.domain, QInt.toReal])",
        f"    {tag}Data.subSlabs_cover_ok hSub {fexcl_term} {std_call} {sm_call}",
        "",
        "end YuQ9.Interior",
        "",
    ])
    (out_dir / f"{tag}Bridge.lean").write_text("\n".join(mlines))

    return {
        "k": k,
        "rLo": rLo_q,
        "rHi": rHi_q,
        "n_groups": n_groups,
        "n_shards": n_shards,
        "n_sm_groups": n_sm_groups,
        "n_sm_shards": n_sm_shards,
        "has_fcut": has_fcut,
        "has_fexcl": has_fexcl,
        "has_lorenz": has_lorenz,
        "counts": info["counts"],
    }


def load_global_excl_map() -> dict[tuple[Q, Q, Q, Q], str]:
    """Read-only scan of Track D3/D4's global `YuQ9/Interior/Fourier/Excl/E*.lean` catalog."""
    edir = ROOT / "YuQ9" / "Interior" / "Fourier" / "Excl"
    out: dict[tuple[Q, Q, Q, Q], str] = {}
    rx = re.compile(
        r"bLo\s*:=\s*\(\(?(-?\d+)\)?,\s*(\d+)\),\s*bHi\s*:=\s*\(\(?(-?\d+)\)?,\s*(\d+)\),\s*"
        r"vLo\s*:=\s*\(\(?(-?\d+)\)?,\s*(\d+)\),\s*vHi\s*:=\s*\(\(?(-?\d+)\)?,\s*(\d+)\)"
    )
    for fp in sorted(edir.glob("E*.lean"), key=_shard_sort_key):
        m = rx.search(fp.read_text())
        assert m, f"Could not parse box in {fp}"
        key = (
            Q(int(m.group(1)), int(m.group(2))),
            Q(int(m.group(3)), int(m.group(4))),
            Q(int(m.group(5)), int(m.group(6))),
            Q(int(m.group(7)), int(m.group(8))),
        )
        out[key] = fp.stem
    return out


def emit_data_tables_and_excl(
    k: int,
    info: dict[str, Any],
    excl_map: dict[tuple[Q, Q, Q, Q], str],
) -> None:
    """Emit `Slab{k:02d}DataTables.lean` (pure Init) and `Slab{k:02d}FourierExcl.lean` (100% discharged)."""
    tag = f"Slab{k:02d}"
    out_dir = ROOT / "YuQ9" / "Interior"

    # 1. Slab{k:02d}DataTables.lean
    tlines = [
        "import YuQ9.Cert.LeafPolyBridgeEval",
        "",
        "/-!",
        f"# `YuQ9.Interior.{tag}DataTables`: Pure-`Init` {tag} Domain & Finite Fourier Tables",
        "",
        f"Auto-generated from `q9_cover.json.gz[slab={k}]` (`{info['counts']['cert_std']}` std +",
        f"`{info['counts']['cert_smooth']}` smooth certified leaves, `{info['counts']['exclNonFourier']}` non-Fourier +",
        f"`{info['counts']['exclFourier']}` `fourier_w1d` exclusions, `{len(info['fourier_cuts'])}` unique Fourier cuts,",
        f"`{len(info['fourier_excls'])}` unique Fourier excl boxes).",
        "ZERO Mathlib imports, ZERO `native_decide`, ZERO `sorry`.",
        "-/",
        "",
        "set_option autoImplicit false",
        "",
        f"namespace YuQ9.Interior.{tag}Data",
        "",
        "open YuQ9.Cert",
        "open YuQ9.Cert.LeafPolyBridge",
        "",
        f"def domain : Box3D := {fmt_box3d(*info['domain'])}",
        "",
    ]
    fcuts = info["fourier_cuts"]
    if len(fcuts) <= 200:
        tlines.append("def fourierCuts : List FourierCutEntry := [" + (
            "" if not fcuts else "\n" + ",\n".join(f"  {fmt_fourier_cut(e)}" for e in fcuts) + "\n"
        ) + "]")
    else:
        n_fc = (len(fcuts) + 199) // 200
        for ci in range(n_fc):
            ch = fcuts[200 * ci : 200 * (ci + 1)]
            tlines.append(f"private def fc_{ci:02d} : List FourierCutEntry := [\n" + ",\n".join(f"  {fmt_fourier_cut(e)}" for e in ch) + "\n]")
            tlines.append("")
        tlines.append("def fourierCuts : List FourierCutEntry :=\n  " + " ++ ".join(f"fc_{ci:02d}" for ci in range(n_fc)))
    tlines += [
        "",
        "def fourierExcls : List FourierExclEntry := [" + (
            "" if not info["fourier_excls"] else "\n" + ",\n".join(f"  {fmt_fourier_excl(e)}" for e in info["fourier_excls"]) + "\n"
        ) + "]",
        "",
        f"end YuQ9.Interior.{tag}Data",
        "",
    ]
    (out_dir / f"{tag}DataTables.lean").write_text("\n".join(tlines))

    # 2. Slab{k:02d}FourierExcl.lean (100% unconditional via YuQ9.Interior.Fourier.Excl.E*)
    matched_shards: list[str] = []
    for box in info["fourier_excls"]:
        assert box in excl_map, f"[{tag}] Missing global Excl shard for box {box}"
        matched_shards.append(excl_map[box])
    uniq_imports = sorted(set(matched_shards), key=lambda s: int(s[1:]))
    elines = [
        f"import YuQ9.Interior.{tag}DataTables",
        "import YuQ9.Interior.Fourier.FreeBoxExclSound",
        *[f"import YuQ9.Interior.Fourier.Excl.{es}" for es in uniq_imports],
        "",
        "/-!",
        f"# `YuQ9.Interior.{tag}FourierExcl`: Unconditional `{tag}FourierExclHyp` (`{len(matched_shards)}/{len(matched_shards)}` boxes)",
        "",
        f"Discharges EVERY entry of `YuQ9.Interior.{tag}Data.fourierExcls` (`{len(matched_shards)}` unique boxes =",
        f"`{info['counts']['exclFourier']}` `fourier_w1d` excluded leaves) reusing the global precompiled",
        "`YuQ9.Interior.Fourier.Excl.E*` shards. ZERO `sorry`, ZERO `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.",
        "-/",
        "",
        "set_option autoImplicit false",
        "",
        "namespace YuQ9.Interior",
        "",
        "open YuQ9.Cert.LeafPolyBridge YuQ9.Interior.Fourier.FreeBoxExcl",
        "",
        f"def {tag}FourierCutHyp : Prop := ∀ e ∈ {tag}Data.fourierCuts, FourierCutValid e",
        "",
        f"def {tag}FourierExclHyp : Prop := ∀ e ∈ {tag}Data.fourierExcls, FourierExclValid e",
        "",
        f"/-- Unconditional `{tag}FourierExclHyp` (`{len(matched_shards)}/{len(matched_shards)}` unique boxes). -/",
        f"theorem {tag.lower()}FourierExcl_uncond : {tag}FourierExclHyp := by",
        "  intro e he",
    ]
    if not matched_shards:
        elines.append(f"  simp [{tag}Data.fourierExcls] at he")
    else:
        elines.append(f"  simp only [{tag}Data.fourierExcls, List.mem_cons, List.not_mem_nil, or_false] at he")
        elines.append("  rcases he with " + " | ".join(["rfl"] * len(matched_shards)))
        for es in matched_shards:
            elines.append(
                f"  · exact excl_of_extCert _ YuQ9.Interior.Fourier.Excl.{es}.cert rfl rfl rfl rfl "
                f"YuQ9.Interior.Fourier.Excl.{es}.cert_ok"
            )
    elines.extend(["", "end YuQ9.Interior", ""])
    (out_dir / f"{tag}FourierExcl.lean").write_text("\n".join(elines))


def emit_smooth_local(
    k: int,
    info: dict[str, Any],
    smooth_shards: list[tuple[str, str, list[int]]],
    is_sharded_lb: bool,
    smooth_group_size: int = 4,
    n_panels: int = 64,
) -> dict[str, Any]:
    """Emit zero-`Poly3D` smooth data/all/bridge modules (`DataSmoothL*`, `DataSmoothAll`, `DataSmoothB*`, `SmoothBridge`)."""
    tag = f"Slab{k:02d}"
    out_dir = ROOT / "YuQ9" / "Interior"
    n_sm_shards = len(smooth_shards)
    sm_grp = n_sm_shards if not is_sharded_lb else smooth_group_size
    n_sm_groups = (n_sm_shards + sm_grp - 1) // sm_grp

    # 1. DataSmoothL{sg:02d}.lean
    for sg in range(n_sm_groups):
        g_sm = smooth_shards[sm_grp * sg : sm_grp * (sg + 1)]
        s0_name, s1_name = g_sm[0][0], g_sm[-1][0]
        slines = [
            "import YuQ9.Interior.SmoothBridgeEval",
            "",
            "/-!",
            f"# `YuQ9.Interior.{tag}DataSmoothL{sg:02d}`: Pure-`Init` {tag} Smooth Leaf Dual Data (`{s0_name}..{s1_name}`)",
            "-/",
            "",
            "set_option autoImplicit false",
            "",
            f"namespace YuQ9.Interior.{tag}Data",
            "",
            "open YuQ9.Cert",
            "open YuQ9.Cert.LeafPolyBridge",
            "open YuQ9.Interior.SmoothBridge",
            "",
        ]
        for cname, _, lids in g_sm:
            slines.append(f"def smoothShard_{cname} : List SmoothLeafData := [")
            slines.append(",\n".join(f"  {fmt_smooth_leaf(info['smooth_by_lid'][lid])}" for lid in lids))
            slines.append("]")
            slines.append("")
        slines.append(f"end YuQ9.Interior.{tag}Data")
        slines.append("")
        (out_dir / f"{tag}DataSmoothL{sg:02d}.lean").write_text("\n".join(slines))

    # 2. DataSmoothAll.lean (decoupled `smoothShards` definition independent of `DataGrid`/`Poly3D`!)
    alines = [
        *[f"import YuQ9.Interior.{tag}DataSmoothL{sg:02d}" for sg in range(n_sm_groups)],
        "",
        "/-!",
        f"# `YuQ9.Interior.{tag}DataSmoothAll`: Pure-`Init` {tag} Smooth Shard Table (`{n_sm_shards}` shards)",
        "-/",
        "",
        "set_option autoImplicit false",
        "",
        f"namespace YuQ9.Interior.{tag}Data",
        "",
        "open YuQ9.Interior.SmoothBridge",
        "",
        *(["set_option maxRecDepth 8192 in"] if n_sm_shards > 500 else []),
        "def smoothShards : List (List SmoothLeafData) := [",
        "  " + ", ".join(f"smoothShard_{cname}" for cname, _, _ in smooth_shards),
        "]",
        "",
        f"end YuQ9.Interior.{tag}Data",
        "",
    ]
    (out_dir / f"{tag}DataSmoothAll.lean").write_text("\n".join(alines))

    # 3. DataSmoothB{sg:02d}.lean (pure Init bridges against `Slab{k:02d}LowBeta.L*`)
    for sg in range(n_sm_groups):
        g_sm = smooth_shards[sm_grp * sg : sm_grp * (sg + 1)]
        s0_name, s1_name = g_sm[0][0], g_sm[-1][0]
        imp_mods = sorted({f"YuQ9.Interior.{mp}" for _, mp, _ in g_sm})
        sblines = [
            f"import YuQ9.Interior.{tag}DataTables",
            f"import YuQ9.Interior.{tag}DataSmoothL{sg:02d}",
            *[f"import {m}" for m in imp_mods],
            "",
            "/-!",
            f"# `YuQ9.Interior.{tag}DataSmoothB{sg:02d}`: Pure-`Init` Smooth Bridge Check (`{s0_name}..{s1_name}`)",
            "-/",
            "",
            "set_option autoImplicit false",
            "",
            f"namespace YuQ9.Interior.{tag}DataSmoothB{sg:02d}",
            "",
            "open YuQ9.Cert.Poly3D",
            "open YuQ9.Cert.LeafPolyBridge",
            "open YuQ9.Interior.SmoothBridge",
            f"open YuQ9.Interior.{tag}Data",
            "",
        ]
        for cname, mp, lids in g_sm:
            t_items, t_ok_lems, p_parts, p_ok_lems = [], [], [], []
            for lid in lids:
                for cval, ctag in [(-1, "cm1"), (0, "c0"), (1, "cp1")]:
                    t_items.append(
                        f"  ({lid}, {fmt_int(cval)}, {mp}.leaf{lid}_{ctag}_tail_spec, {mp}.leaf{lid}_{ctag}_tail0_cert)"
                    )
                    t_ok_lems.extend([
                        f"{mp}.leaf{lid}_{ctag}_tail_ok",
                        f"{mp}.leaf{lid}_{ctag}_tail0_ok",
                    ])
                    p_parts.append(f"{mp}.leaf{lid}_{ctag}_panels")
                    p_ok_lems.append(f"{mp}.leaf{lid}_{ctag}_panels_ok")
            sblines.extend([
                f"def tails_{cname} : List (Nat × Int × Poly3DSpec × PanelCert3D) := [",
                ",\n".join(t_items),
                "]",
                "",
                f"theorem tails_{cname}_ok :",
                f"    tails_{cname}.all (fun e => checkTail3D e.2.2.1 && checkPanel3D e.2.2.1 e.2.2.2) = true := by",
                f"  simp only [tails_{cname}, List.all_cons, List.all_nil, Bool.and_true,",
                "    " + ", ".join(t_ok_lems) + "]",
                "",
                f"def panels_{cname} : List (Nat × Int × Poly3DSpec × PanelCert3D) :=",
                "  " + " ++ ".join(p_parts),
                "",
                f"theorem panels_{cname}_ok :",
                f"    panels_{cname}.all (fun e => checkPanel3D e.2.2.1 e.2.2.2) = true := by",
                f"  simp only [panels_{cname}, List.all_append, Bool.and_true,",
                "    " + ", ".join(p_ok_lems) + "]",
                "",
                "set_option maxHeartbeats 1000000 in",
                f"theorem smooth_bridge_{cname}_ok :",
                f"    checkSmoothShardAgainstLowBeta fourierCuts true true {n_panels} smoothShard_{cname} tails_{cname} panels_{cname} = true := by",
                "  decide +kernel",
                "",
            ])
        sblines.append(f"end YuQ9.Interior.{tag}DataSmoothB{sg:02d}")
        sblines.append("")
        (out_dir / f"{tag}DataSmoothB{sg:02d}.lean").write_text("\n".join(sblines))

    # 4. Slab{k:02d}SmoothBridge.lean (polymorphic per-group step lemmas for O(1) elaboration depth!)
    has_fcut = len(info["fourier_cuts"]) > 0
    has_lorenz_sm = any(slf["base"]["lorenz"] for slf in info["smooth_by_lid"].values())
    fcut_term = "hFCut" if has_fcut else f"(fun _ h => by simp [{tag}Data.fourierCuts] at h)"
    sm_step = "smoothShard_step_lorenz" if has_lorenz_sm else "smoothShard_step_noLorenz"

    smlines = [
        "import YuQ9.Interior.SmoothBridgeSound",
        f"import YuQ9.Interior.{tag}DataTables",
        f"import YuQ9.Interior.{tag}FourierExcl",
        f"import YuQ9.Interior.{tag}DataSmoothAll",
        *[f"import YuQ9.Interior.{tag}DataSmoothB{sg:02d}" for sg in range(n_sm_groups)],
        "",
        "/-!",
        f"# `YuQ9.Interior.{tag}SmoothBridge`: Decoupled Smooth (`LowBeta`) Soundness Bridge (`{n_sm_shards}` shards)",
        "",
        f"Certifies all `{info['counts']['cert_smooth']}` smooth leaves of {tag} against already-compiled",
        f"`{tag}LowBeta` `.olean`s with ZERO dependency on `{tag}Poly3D`!",
        "ZERO `sorry`, ZERO `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.",
        "-/",
        "",
        "set_option autoImplicit false",
        "",
        "namespace YuQ9.Interior",
        "",
        "open YuQ9.Cert YuQ9.Cert.LeafPolyBridge YuQ9.Interior.SmoothBridge",
        f"open YuQ9.Interior.{tag}Data",
        "",
    ]
    if has_lorenz_sm:
        smlines.extend([
            f"def {tag}SmoothLorenzHyp : Prop :=",
            f"  ∀ sh ∈ {tag}Data.smoothShards, ∀ lf ∈ sh, ∀ u ∈ lf.base.lorenz,",
            "    LorenzCutValid lf.base.box.rHi.toReal lf.base.box.bLo.toReal lf.base.box.bHi.toReal u",
            "",
        ])
    else:
        smlines.extend([
            f"private theorem {tag.lower()}SmoothShards_noLorenz : {tag}Data.smoothShards.all smoothShardNoLorenz = true := by decide +kernel",
            "",
        ])

    # Emit compact per-group step lemmas (4 shards each) so the final theorem chains only `n_sm_groups` steps!
    for sg in range(n_sm_groups):
        g_sm = smooth_shards[sm_grp * sg : sm_grp * (sg + 1)]
        cons_chain = " :: ".join(f"smoothShard_{cname}" for cname, _, _ in g_sm) + " :: rest"
        farg = f"(hFCut : {tag}FourierCutHyp) " if has_fcut else ""
        if has_lorenz_sm:
            smlines.extend([
                f"private theorem sm_grp_{sg:02d} {farg}{{rest : List (List SmoothLeafData)}}",
                "    (htail : (∀ s ∈ rest, ∀ lf ∈ s, ∀ u ∈ lf.base.lorenz,",
                "      LorenzCutValid lf.base.box.rHi.toReal lf.base.box.bLo.toReal lf.base.box.bHi.toReal u) →",
                "      ∀ s ∈ rest, ∀ lf ∈ s, SmoothLeafCertified true true lf) :",
                f"    (∀ s ∈ {cons_chain}, ∀ lf ∈ s, ∀ u ∈ lf.base.lorenz,",
                "      LorenzCutValid lf.base.box.rHi.toReal lf.base.box.bLo.toReal lf.base.box.bHi.toReal u) →",
                f"    ∀ s ∈ {cons_chain}, ∀ lf ∈ s, SmoothLeafCertified true true lf :=",
            ])
        else:
            smlines.extend([
                f"private theorem sm_grp_{sg:02d} {farg}{{rest : List (List SmoothLeafData)}}",
                "    (htail : rest.all smoothShardNoLorenz = true →",
                "      ∀ s ∈ rest, ∀ lf ∈ s, SmoothLeafCertified true true lf) :",
                f"    ({cons_chain}).all smoothShardNoLorenz = true →",
                f"    ∀ s ∈ {cons_chain}, ∀ lf ∈ s, SmoothLeafCertified true true lf :=",
            ])
        for cname, _, _ in g_sm:
            smlines.append(
                f"  {sm_step} {fcut_term} {tag}DataSmoothB{sg:02d}.smooth_bridge_{cname}_ok "
                f"{tag}DataSmoothB{sg:02d}.tails_{cname}_ok {tag}DataSmoothB{sg:02d}.panels_{cname}_ok <|"
            )
        smlines.extend(["  htail", ""])

    sm_args = []
    if has_fcut:
        sm_args.append(f"(hFCut : {tag}FourierCutHyp)")
    if has_lorenz_sm:
        sm_args.append(f"(hSmLor : {tag}SmoothLorenzHyp)")
    if n_sm_groups > 300:
        smlines.append("set_option maxRecDepth 8192 in")
    smlines.append("set_option maxHeartbeats 800000 in")
    smlines.append(f"theorem {tag.lower()}SmoothShards_certified " + " ".join(sm_args) + " :")
    smlines.append(f"    ∀ sh ∈ {tag}Data.smoothShards, ∀ lf ∈ sh, SmoothLeafCertified true true lf := by")
    smlines.append("  refine (")
    for sg in range(n_sm_groups):
        fcall = " hFCut" if has_fcut else ""
        smlines.append(f"    sm_grp_{sg:02d}{fcall} <|")
    smlines.append(
        "    (fun _ _ hs => by cases hs)) "
        + ("hSmLor" if has_lorenz_sm else f"{tag.lower()}SmoothShards_noLorenz")
    )
    smlines.extend(["", "end YuQ9.Interior", ""])
    (out_dir / f"{tag}SmoothBridge.lean").write_text("\n".join(smlines))

    return {
        "n_sm_shards": n_sm_shards,
        "n_sm_groups": n_sm_groups,
        "has_fcut": has_fcut,
        "has_lorenz_sm": has_lorenz_sm,
    }


def emit_poly3d_stage(
    sl: dict[str, Any],
    k: int,
    group_size: int = 8,
    mono_chunk: int = 2,
    shard_lids_override: list[tuple[str, list[int]]] | None = None,
    smooth_shards_override: list[tuple[str, str, list[int]]] | None = None,
) -> dict[str, Any]:
    """Emit ONLY the `Poly3D`-dependent modules (`DataL*`, `DataGrid`, `DataB*`, `Bridge`) for a decoupled slab,
    reusing already-compiled `DataTables`, `FourierExcl`, `DataSmoothAll`, and `SmoothBridge` untouched!"""
    t0 = time.perf_counter()
    tag = f"Slab{k:02d}"
    out_dir = ROOT / "YuQ9" / "Interior"
    pdir = out_dir / f"{tag}Poly3D"
    shard_lids = shard_lids_override if shard_lids_override is not None else parse_poly3d_shards(pdir)
    if smooth_shards_override is not None:
        smooth_shards = smooth_shards_override
    else:
        _, smooth_shards = parse_lowbeta_shards(k, mono_chunk=mono_chunk)
    info = extract_slab_structure(sl, shard_lids, smooth_shards=smooth_shards)
    n_shards = len(shard_lids)
    n_groups = (n_shards + group_size - 1) // group_size
    n_sm_shards = len(smooth_shards)
    print(
        f"[{tag} poly3d] parsed in {time.perf_counter() - t0:.2f}s | std_shards={n_shards} ({n_groups}g) | "
        f"smooth_shards={n_sm_shards} | counts={info['counts']}"
    )

    # 1. Std leaf data Slab{k:02d}DataL{g:02d}.lean
    for g in range(n_groups):
        g_shards = shard_lids[group_size * g : group_size * (g + 1)]
        s0_name, s1_name = g_shards[0][0], g_shards[-1][0]
        llines = [
            "import YuQ9.Cert.LeafPolyBridgeEval",
            "",
            "/-!",
            f"# `YuQ9.Interior.{tag}DataL{g:02d}`: Pure-`Init` {tag} Std Leaf Dual Data (`{s0_name}..{s1_name}`)",
            "-/",
            "",
            "set_option autoImplicit false",
            "",
            f"namespace YuQ9.Interior.{tag}Data",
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
        llines.append(f"end YuQ9.Interior.{tag}Data")
        llines.append("")
        (out_dir / f"{tag}DataL{g:02d}.lean").write_text("\n".join(llines))

    # 2. Slab{k:02d}DataGrid.lean (imports `DataSmoothAll` instead of redefining `smoothShards`!)
    n_r = len(info["r_ivs"])
    n_bv = len(info["b_ivs"]) * len(info["v_ivs"])
    glines = [
        f"import YuQ9.Interior.{tag}DataTables",
        f"import YuQ9.Interior.{tag}DataSmoothAll",
        *[f"import YuQ9.Interior.{tag}DataL{g:02d}" for g in range(n_groups)],
        "",
        "/-!",
        f"# `YuQ9.Interior.{tag}DataGrid`: Pure-`Init` {tag} {n_r}-Subslab Partition Cover (Std + Smooth)",
        "-/",
        "",
        "set_option autoImplicit false",
        "set_option maxRecDepth 200000",
        "",
        f"namespace YuQ9.Interior.{tag}Data",
        "",
        "open YuQ9.Cert",
        "open YuQ9.Cert.LeafPolyBridge",
        "open YuQ9.Interior.SmoothBridge",
        "",
        "def leafShards : List (List CertLeafData) := [",
        "  " + ", ".join(f"shard_{sname}" for sname, _ in shard_lids),
        "]",
        "",
        "private def bPartSlab : List QInt := [" + ", ".join(fmt_qint(q) for q in info["b_part"]) + "]",
        "private def vPartSlab : List QInt := [" + ", ".join(fmt_qint(q) for q in info["v_part"]) + "]",
        "",
    ]
    hoisted_defs: list[str] = []
    for si in range(n_r):
        rLo, rHi = info["r_ivs"][si]
        slab_trees = info["root_trees"][si * n_bv : (si + 1) * n_bv]
        hoist_start = len(hoisted_defs)
        tree_strs = [fmt_tree_hoisted(t, hoisted_defs, thresh=40, type_name="PartTree3D IntLeaf") for t in slab_trees]
        if len(hoisted_defs) > hoist_start:
            glines.extend(hoisted_defs[hoist_start:])
            glines.append("")
        glines.extend([
            f"def sub{si}Box : Box3D := {fmt_box3d((rLo, rHi), info['domain'][1], info['domain'][2])}",
            f"def sub{si}Grid : RootGrid3D IntLeaf :=",
            "{",
            f"  rPart := [{fmt_qint(rLo)}, {fmt_qint(rHi)}]",
            "  bPart := bPartSlab",
            "  vPart := vPartSlab",
            "  trees := [",
            ",\n".join(f"    {ts}" for ts in tree_strs),
            "  ]",
            "}",
            "",
            "set_option maxHeartbeats 1000000 in",
            f"theorem sub{si}_ok :",
            f"    checkRootGrid3D (checkIntLeaf true true fourierExcls leafShards smoothShards) sub{si}Box sub{si}Grid = true := by",
            "  decide +kernel",
            "",
        ])
    glines.extend([
        "def subSlabs : List Interval1Q := [",
        ",\n".join(f"  ⟨{fmt_qint(rLo)}, {fmt_qint(rHi)}⟩" for rLo, rHi in info["r_ivs"]),
        "]",
        "",
        "theorem subSlabs_cover_ok :",
        "    checkIntervals1D domain.rLo domain.rHi subSlabs = true := by",
        "  decide +kernel",
        "",
        f"end YuQ9.Interior.{tag}Data",
        "",
    ])
    (out_dir / f"{tag}DataGrid.lean").write_text("\n".join(glines))

    # 3. Std bridge shards Slab{k:02d}DataB{g:02d}.lean
    for g in range(n_groups):
        g_shards = shard_lids[group_size * g : group_size * (g + 1)]
        s0_name, s1_name = g_shards[0][0], g_shards[-1][0]
        blines = [
            f"import YuQ9.Interior.{tag}DataTables",
            f"import YuQ9.Interior.{tag}DataL{g:02d}",
            *[f"import YuQ9.Interior.{tag}Poly3D.{sname}" for sname, _ in g_shards],
            "",
            "/-!",
            f"# `YuQ9.Interior.{tag}DataB{g:02d}`: Pure-`Init` Std Bridge Check (`{s0_name}..{s1_name}`)",
            "-/",
            "",
            "set_option autoImplicit false",
            "",
            f"namespace YuQ9.Interior.{tag}DataB{g:02d}",
            "",
            "open YuQ9.Cert.LeafPolyBridge",
            f"open YuQ9.Interior.{tag}Data",
            "",
        ]
        for sname, _ in g_shards:
            blines.extend([
                "set_option maxHeartbeats 1000000 in",
                f"theorem bridge_{sname}_ok :",
                f"    checkShardAgainstPoly3D fourierCuts true true shard_{sname} {tag}Poly3D.{sname}.entries = true := by",
                "  decide +kernel",
                "",
            ])
        blines.append(f"end YuQ9.Interior.{tag}DataB{g:02d}")
        blines.append("")
        (out_dir / f"{tag}DataB{g:02d}.lean").write_text("\n".join(blines))

    # 4. Slab{k:02d}Bridge.lean (imports `SmoothBridge` + `FourierExcl` with 100% FourierExcl ALREADY discharged!)
    has_fcut = len(info["fourier_cuts"]) > 0
    has_lorenz_std = any(lf["lorenz"] for lf in info["cert_by_lid"].values())
    has_lorenz_sm = any(slf["base"]["lorenz"] for slf in info["smooth_by_lid"].values())
    rLo_q, rHi_q = info["domain"][0]
    fcut_term = "hFCut" if has_fcut else f"(fun _ h => by simp [{tag}Data.fourierCuts] at h)"
    std_step = "shard_step_lorenz" if has_lorenz_std else "shard_step_noLorenz"

    mlines = [
        "import YuQ9.Interior.SmoothBridgeSound",
        f"import YuQ9.Interior.{tag}DataGrid",
        f"import YuQ9.Interior.{tag}FourierExcl",
        f"import YuQ9.Interior.{tag}SmoothBridge",
        *[f"import YuQ9.Interior.{tag}DataB{g:02d}" for g in range(n_groups)],
        "",
        "/-!",
        f"# `YuQ9.Interior.{tag}Bridge`: End-to-End Interior Slab {k:02d} (`ρ ∈ [{rLo_q}, {rHi_q}]`, Std + Smooth, Excl Discharged)",
        "",
        f"Assembles `{info['counts']['cert_std']}` std leaves (`{n_shards}` `Poly3D` shards),",
        f"`{info['counts']['cert_smooth']}` smooth leaves (`{n_sm_shards}` `LowBeta` shards via `{tag}SmoothBridge`),",
        f"and `{info['counts']['exclNonFourier']}` non-Fourier + `{info['counts']['exclFourier']}` `fourier_w1d`",
        f"exclusions (100% discharged via `{tag}FourierExcl`) into `SlabStrict`.",
        "-/",
        "",
        "set_option autoImplicit false",
        "",
        "namespace YuQ9.Interior",
        "",
        "open YuQ9.Cert YuQ9.Cert.LeafPolyBridge YuQ9.Interior.SmoothBridge",
        f"open YuQ9.Interior.{tag}Data",
        "",
    ]
    if has_lorenz_std:
        mlines.extend([
            f"def {tag}StdLorenzHyp : Prop :=",
            f"  ∀ sh ∈ {tag}Data.leafShards, ∀ lf ∈ sh, ∀ u ∈ lf.lorenz,",
            "    LorenzCutValid lf.box.rHi.toReal lf.box.bLo.toReal lf.box.bHi.toReal u",
            "",
        ])
    else:
        mlines.extend([
            f"private theorem {tag.lower()}StdShards_noLorenz : shardsNoLorenz {tag}Data.leafShards = true := by decide +kernel",
            "",
        ])

    # Per-group std step lemmas (8 shards each) for fast elaboration even on Slab03 (~600 shards)!
    for g in range(n_groups):
        g_shards = shard_lids[group_size * g : group_size * (g + 1)]
        cons_chain = " :: ".join(f"shard_{sname}" for sname, _ in g_shards) + " :: rest"
        farg = f"(hFCut : {tag}FourierCutHyp) " if has_fcut else ""
        if has_lorenz_std:
            mlines.extend([
                f"private theorem std_grp_{g:02d} {farg}{{rest : List (List CertLeafData)}}",
                "    (htail : (∀ s ∈ rest, ∀ lf ∈ s, ∀ u ∈ lf.lorenz,",
                "      LorenzCutValid lf.box.rHi.toReal lf.box.bLo.toReal lf.box.bHi.toReal u) →",
                "      ∀ s ∈ rest, ∀ lf ∈ s, LeafCertified true true lf) :",
                f"    (∀ s ∈ {cons_chain}, ∀ lf ∈ s, ∀ u ∈ lf.lorenz,",
                "      LorenzCutValid lf.box.rHi.toReal lf.box.bLo.toReal lf.box.bHi.toReal u) →",
                f"    ∀ s ∈ {cons_chain}, ∀ lf ∈ s, LeafCertified true true lf :=",
            ])
        else:
            mlines.extend([
                f"private theorem std_grp_{g:02d} {farg}{{rest : List (List CertLeafData)}}",
                "    (htail : shardsNoLorenz rest = true →",
                "      ∀ s ∈ rest, ∀ lf ∈ s, LeafCertified true true lf) :",
                f"    shardsNoLorenz ({cons_chain}) = true →",
                f"    ∀ s ∈ {cons_chain}, ∀ lf ∈ s, LeafCertified true true lf :=",
            ])
        for sname, _ in g_shards:
            mlines.append(
                f"  {std_step} {fcut_term} {tag}DataB{g:02d}.bridge_{sname}_ok {tag}Poly3D.{sname}.entries_ok <|"
            )
        mlines.extend(["  htail", ""])

    std_args = ([f"(hFCut : {tag}FourierCutHyp)"] if has_fcut else []) + (
        [f"(hStdLor : {tag}StdLorenzHyp)"] if has_lorenz_std else []
    )
    if n_groups >= 40:
        mlines.append("set_option maxRecDepth 200000 in")
    mlines.append("set_option maxHeartbeats 800000 in")
    mlines.append(f"private theorem {tag.lower()}StdShards_certified " + " ".join(std_args) + " :")
    mlines.append(f"    ∀ sh ∈ {tag}Data.leafShards, ∀ lf ∈ sh, LeafCertified true true lf := by")
    mlines.append("  refine (")
    for g in range(n_groups):
        fcall = " hFCut" if has_fcut else ""
        mlines.append(f"    std_grp_{g:02d}{fcall} <|")
    mlines.append(
        "    (fun _ _ hs => by cases hs)) "
        + ("hStdLor" if has_lorenz_std else f"{tag.lower()}StdShards_noLorenz")
    )
    mlines.append("")

    thm_args = (
        ([f"(hFCut : {tag}FourierCutHyp)"] if has_fcut else [])
        + ([f"(hStdLor : {tag}StdLorenzHyp)"] if has_lorenz_std else [])
        + ([f"(hSmLor : {tag}SmoothLorenzHyp)"] if has_lorenz_sm else [])
    )
    args_str = (" " + " ".join(thm_args)) if thm_args else ""
    std_call = f"({tag.lower()}StdShards_certified" + "".join(
        f" {x}" for x in (["hFCut"] if has_fcut else []) + (["hStdLor"] if has_lorenz_std else [])
    ) + ")"
    sm_call = f"({tag.lower()}SmoothShards_certified" + "".join(
        f" {x}" for x in (["hFCut"] if has_fcut else []) + (["hSmLor"] if has_lorenz_sm else [])
    ) + ")"

    mlines.extend([
        f"/-- **Interior {tag} (`ρ ∈ [{rLo_q}, {rHi_q}]`, Std + Smooth, Fourier-Excl Discharged)**: strict `< F₉(ρ)` on `InInteriorD`. -/",
        f"theorem slab{k:02d}_strict{args_str} : SlabStrict ({fmt_real_q(rLo_q)}) ({fmt_real_q(rHi_q)}) := by",
        f"  have hSub : ∀ iv ∈ {tag}Data.subSlabs, ∃ g : RootGrid3D IntLeaf,",
        f"      checkRootGrid3D (checkIntLeaf true true {tag}Data.fourierExcls {tag}Data.leafShards {tag}Data.smoothShards)",
        f"        ⟨iv.lo, iv.hi, {tag}Data.domain.bLo, {tag}Data.domain.bHi, {tag}Data.domain.vLo, {tag}Data.domain.vHi⟩ g = true := by",
        "    intro iv hiv",
        f"    simp only [{tag}Data.subSlabs, List.mem_cons, List.not_mem_nil, or_false] at hiv",
        "    rcases hiv with " + " | ".join(["rfl"] * n_r),
    ])
    for si in range(n_r):
        mlines.append(f"    · exact ⟨{tag}Data.sub{si}Grid, {tag}Data.sub{si}_ok⟩")
    mlines.extend([
        f"  rw [← show {tag}Data.domain.rLo.toReal = {fmt_real_q(rLo_q)} by simp [{tag}Data.domain, QInt.toReal],",
        f"      ← show {tag}Data.domain.rHi.toReal = {fmt_real_q(rHi_q)} by simp [{tag}Data.domain, QInt.toReal]]",
        "  intro N g i₀ ρ",
        f"  exact slabStrict_of_int_slabs (domain := {tag}Data.domain) (subSlabs := {tag}Data.subSlabs)",
        f"    (exclTable := {tag}Data.fourierExcls) (stdShards := {tag}Data.leafShards) (smoothShards := {tag}Data.smoothShards)",
        f"    (by simp [{tag}Data.domain, QInt.toReal])",
        f"    (by simp [{tag}Data.domain, QInt.toReal])",
        f"    (by simp [{tag}Data.domain, QInt.toReal])",
        f"    (by simp [{tag}Data.domain, QInt.toReal])",
        f"    {tag}Data.subSlabs_cover_ok hSub {tag.lower()}FourierExcl_uncond {std_call} {sm_call}",
        "",
        "end YuQ9.Interior",
        "",
    ])
    (out_dir / f"{tag}Bridge.lean").write_text("\n".join(mlines))
    return {"k": k, "n_shards": n_shards, "n_groups": n_groups, "n_sm_shards": n_sm_shards}


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--slabs", nargs="*", type=int, default=[36, 35, 0, 1])
    ap.add_argument(
        "--stage",
        choices=["legacy", "tables", "local", "smooth-only", "poly3d", "decoupled"],
        default="legacy",
        help="legacy: monolithic emit; tables: DataTables+FourierExcl only; "
             "local: DataTables+FourierExcl+Smooth* (zero Poly3D); "
             "smooth-only: DataSmoothL*/All/B*/SmoothBridge only (preserves existing DataTables/FourierExcl); "
             "poly3d: DataL*/Grid/B*/Bridge reusing local stage; decoupled: local+poly3d.",
    )
    ap.add_argument("--group-size", type=int, default=8)
    ap.add_argument("--smooth-group-size", type=int, default=4)
    ap.add_argument("--n-panels", type=int, default=64)
    ap.add_argument("--workers", type=int, default=16)
    ap.add_argument("--w1d-cache", type=str, default="")
    ap.add_argument("--lowbeta-manifest", type=str, default="", help="Optional JSON mapping slab str -> [[cname, mod_prefix, [lids...]], ...].")
    ap.add_argument("--poly3d-manifest", type=str, default="", help="Optional JSON with {'slab': k, 'shards': [[sname, [lids...]], ...]} or {slab_str: [[sname, [lids...]], ...]}.")
    args = ap.parse_args()

    lb_manifest: dict[str, list[tuple[str, str, list[int]]]] = {}
    if args.lowbeta_manifest:
        raw_m = json.loads(Path(args.lowbeta_manifest).read_text())
        for ks, entries in raw_m.items():
            lb_manifest[str(ks)] = [(str(c), str(mp), [int(x) for x in lids]) for c, mp, lids in entries]

    p3d_manifest: dict[str, list[tuple[str, list[int]]]] = {}
    if args.poly3d_manifest:
        raw_p = json.loads(Path(args.poly3d_manifest).read_text())
        if isinstance(raw_p, dict) and "slab" in raw_p and "shards" in raw_p:
            p3d_manifest[str(raw_p["slab"])] = [(str(s), [int(x) for x in lids]) for s, lids in raw_p["shards"]]
        else:
            for ks, entries in raw_p.items():
                p3d_manifest[str(ks)] = [(str(s), [int(x) for x in lids]) for s, lids in entries]

    def get_smooth_shards(k: int):
        if str(k) in lb_manifest:
            return True, lb_manifest[str(k)]
        return parse_lowbeta_shards(k)

    def has_any_lowbeta(k: int) -> bool:
        return (str(k) in lb_manifest) or has_local_lowbeta(k)

    t0 = time.perf_counter()
    with gzip.open(BUNDLE / "q9_cover.json.gz", "rt") as f:
        data = json.load(f)
    print(f"Loaded q9_cover.json.gz ({len(data['slabs'])} slabs) in {time.perf_counter() - t0:.2f}s", flush=True)

    cache_path = Path(args.w1d_cache) if args.w1d_cache else None
    load_w1d_cache(cache_path)
    if args.workers > 1:
        precompute_w1d_for_slabs([data["slabs"][k] for k in args.slabs], workers=args.workers, cache_path=cache_path)

    excl_map = load_global_excl_map() if args.stage != "legacy" else {}

    for k in args.slabs:
        sl = data["slabs"][k]
        # Auto-detect whether slab k has smooth leaves
        has_smooth = False
        def _chk(n):
            nonlocal has_smooth
            if has_smooth:
                return
            if n["status"] == "split":
                for c in n["children"]:
                    _chk(c)
            elif n["status"] == "certified":
                c = n["cert"]
                if c.get("exp_y") or c.get("erf_lin"):
                    has_smooth = True
        for r in sl["roots"]:
            _chk(r["tree"])

        if args.stage == "legacy":
            if has_smooth:
                emit_int_slab(
                    sl, k, group_size=args.group_size,
                    smooth_group_size=args.smooth_group_size, n_panels=args.n_panels,
                )
            else:
                emit_std_slab(sl, k, group_size=args.group_size)
        elif args.stage == "tables":
            ts = time.perf_counter()
            info = extract_slab_structure(
                sl, shard_lids=None, smooth_shards=None,
                need_std_payloads=False, allow_smooth_override=True,
            )
            emit_data_tables_and_excl(k, info, excl_map)
            print(
                f"[Slab{k:02d} tables] {time.perf_counter() - ts:.2f}s | counts={info['counts']} | "
                f"fcuts={len(info['fourier_cuts'])} | fexcls={len(info['fourier_excls'])}",
                flush=True,
            )
        elif args.stage == "smooth-only":
            ts = time.perf_counter()
            assert has_smooth and has_any_lowbeta(k), f"Slab{k:02d} missing smooth/lowbeta manifest"
            is_sharded_lb, smooth_shards = get_smooth_shards(k)
            info = extract_slab_structure(
                sl, shard_lids=None, smooth_shards=smooth_shards,
                need_std_payloads=False,
            )
            sm_info = emit_smooth_local(
                k, info, smooth_shards, is_sharded_lb,
                smooth_group_size=args.smooth_group_size, n_panels=args.n_panels,
            )
            print(
                f"[Slab{k:02d} smooth-only] {time.perf_counter() - ts:.2f}s | sm_leaves={info['counts']['cert_smooth']} | "
                f"sm_shards={sm_info['n_sm_shards']} ({sm_info['n_sm_groups']}g)",
                flush=True,
            )
        elif args.stage == "local":
            ts = time.perf_counter()
            if has_smooth and has_any_lowbeta(k):
                is_sharded_lb, smooth_shards = get_smooth_shards(k)
                info = extract_slab_structure(
                    sl, shard_lids=None, smooth_shards=smooth_shards,
                    need_std_payloads=False,
                )
                emit_data_tables_and_excl(k, info, excl_map)
                sm_info = emit_smooth_local(
                    k, info, smooth_shards, is_sharded_lb,
                    smooth_group_size=args.smooth_group_size, n_panels=args.n_panels,
                )
                print(
                    f"[Slab{k:02d} local] {time.perf_counter() - ts:.2f}s | counts={info['counts']} | "
                    f"fcuts={len(info['fourier_cuts'])} | fexcls={len(info['fourier_excls'])} | "
                    f"sm_shards={sm_info['n_sm_shards']} ({sm_info['n_sm_groups']}g)",
                    flush=True,
                )
            else:
                info = extract_slab_structure(
                    sl, shard_lids=None, smooth_shards=None,
                    need_std_payloads=False, allow_smooth_override=True,
                )
                emit_data_tables_and_excl(k, info, excl_map)
                print(
                    f"[Slab{k:02d} local(tables-only, has_smooth={has_smooth}, has_lb={has_local_lowbeta(k)})] "
                    f"{time.perf_counter() - ts:.2f}s | counts={info['counts']} | "
                    f"fcuts={len(info['fourier_cuts'])} | fexcls={len(info['fourier_excls'])}",
                    flush=True,
                )
        elif args.stage == "poly3d":
            emit_poly3d_stage(
                sl, k, group_size=args.group_size,
                shard_lids_override=p3d_manifest.get(str(k)),
                smooth_shards_override=lb_manifest.get(str(k)),
            )
        elif args.stage == "decoupled":
            ts = time.perf_counter()
            is_sharded_lb, smooth_shards = parse_lowbeta_shards(k)
            info = extract_slab_structure(
                sl, shard_lids=None, smooth_shards=smooth_shards, need_std_payloads=False,
            )
            emit_data_tables_and_excl(k, info, excl_map)
            emit_smooth_local(
                k, info, smooth_shards, is_sharded_lb,
                smooth_group_size=args.smooth_group_size, n_panels=args.n_panels,
            )
            emit_poly3d_stage(sl, k, group_size=args.group_size)
            print(f"[Slab{k:02d} decoupled] done in {time.perf_counter() - ts:.2f}s", flush=True)


if __name__ == "__main__":
    main()
