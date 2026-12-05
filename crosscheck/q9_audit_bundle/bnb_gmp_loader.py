# Copyright 2026 Google LLC
# Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
"""On-demand compiler, startup ABI + negative-vertex self-tester, and ctypes wrapper
for the optional zero-float C/GMP pure-integer BnB accelerator (bnb_gmp.c).

Compiles bnb_gmp.c on demand into the system temp directory (keyed by SHA-256 of
bnb_gmp.c so no prebuilt .so is relied upon), runs a strict GMP ABI/arithmetic +
positive/negative-vertex BnB self-test at startup, and automatically falls back
to None (pure-Python reference kernel) if gcc or libgmp is unavailable.
"""

from __future__ import annotations

if not __debug__:
    raise SystemExit("REFUSED: bnb_gmp_loader requires nonoptimized Python (no -O)")

import ctypes
import ctypes.util
import hashlib
import os
import shutil
import stat
import subprocess
import tempfile
from fractions import Fraction as Q
from pathlib import Path

BASE_DIR = Path(__file__).resolve().parent
C_SRC_PATH = BASE_DIR / "bnb_gmp.c"


class BnbResult(ctypes.Structure):
    _fields_ = [
        ("status", ctypes.c_int),
        ("nodes", ctypes.c_int),
        ("depth", ctypes.c_int),
        ("bx_idx", ctypes.c_uint64 * 3),
        ("bx_bits", ctypes.c_int * 3),
        ("fail_corner", ctypes.c_int * 3),
    ]


_LOADED_LIB = None
_LOAD_ATTEMPTED = False
_LOAD_STATUS = "uninitialized"


def _find_libgmp_path() -> str | None:
    """Locate libgmp shared library without relying on /usr/include/gmp.h."""
    candidates = []
    found = ctypes.util.find_library("gmp")
    if found:
        if os.path.isabs(found) and os.path.exists(found):
            candidates.append(found)
        else:
            for d in (
                "/usr/lib/x86_64-linux-gnu",
                "/usr/lib64",
                "/usr/lib/aarch64-linux-gnu",
                "/usr/lib",
                "/lib/x86_64-linux-gnu",
                "/usr/local/lib",
            ):
                p = os.path.join(d, found)
                if os.path.exists(p):
                    candidates.append(p)
    for p in (
        "/usr/lib/x86_64-linux-gnu/libgmp.so.10",
        "/usr/lib64/libgmp.so.10",
        "/usr/lib/aarch64-linux-gnu/libgmp.so.10",
        "/usr/lib/libgmp.so.10",
        "/usr/local/lib/libgmp.so.10",
    ):
        if os.path.exists(p) and p not in candidates:
            candidates.append(p)
    if not candidates:
        ldconfig = shutil.which("ldconfig") or ("/sbin/ldconfig" if os.path.exists("/sbin/ldconfig") else None)
        if ldconfig:
            try:
                out = subprocess.check_output([ldconfig, "-p"], text=True, stderr=subprocess.DEVNULL, timeout=5)
                for line in out.splitlines():
                    if "libgmp.so" in line and "=>" in line:
                        p = line.split("=>", 1)[1].strip()
                        if os.path.exists(p):
                            candidates.append(p)
                            break
            except Exception:
                pass
    return candidates[0] if candidates else None


def _run_startup_selftest(lib: ctypes.CDLL) -> tuple[bool, str]:
    """Verify GMP LP64 ABI, 160-bit signed integer arithmetic, positive BnB pass,
    and negative-vertex rejection before trusting the compiled accelerator."""
    if lib.bnb_gmp_abi_selftest() != 0:
        return False, "bnb_gmp_abi_selftest failed (GMP ABI/arithmetic mismatch)"

    axes_t = (ctypes.c_int * 3)(2, 0, 1)
    res = BnbResult()

    # 1) Positive BnB self-test with an always-active hinge that rescues a negative polynomial term:
    #    nt=2, nb=2, ny=2 (dt=1, db=1, dtdb=1), aa = [-2]*8, 1 hinge w=1, v=(3,3,3,3) -> folded aa = [+1]*8 -> PASS in 1 node!
    buf_pos = b"-2 -2 -2 -2 -2 -2 -2 -2 1 3 3 3 3"
    rc = lib.bnb_q9_norad_run(2, 2, 2, 1, axes_t, 3, 100, 10, buf_pos, ctypes.byref(res))
    if rc != 0 or res.status != 1 or res.nodes != 1 or res.depth != 0:
        return False, f"positive hinge-fold self-test failed: rc={rc} status={res.status} nodes={res.nodes} depth={res.depth}"

    # 2) Negative-vertex self-test:
    #    nt=2, nb=2, ny=2, corner (it=1, ib=0, iy=1) has index ((1*2 + 0)*2 + 1) = 5 set to -5,
    #    with crossing hinge w=1, v=(-2, 1, 3, -1) -> at corner c_idx=2 (it=1,ib=0), v2=+3, l_add=3, -5+3 = -2 < 0!
    #    Must reject immediately at node=1, depth=0, fail_corner=(1, 0, 1).
    buf_neg = b"4 4 4 4 4 -5 4 4 1 -2 1 3 -1"
    rc = lib.bnb_q9_norad_run(2, 2, 2, 1, axes_t, 3, 100, 10, buf_neg, ctypes.byref(res))
    if (
        rc != 0
        or res.status != 0
        or res.nodes != 1
        or res.depth != 0
        or tuple(res.fail_corner) != (1, 0, 1)
    ):
        return False, (
            f"negative-vertex self-test failed: rc={rc} status={res.status} nodes={res.nodes} "
            f"depth={res.depth} corner={tuple(res.fail_corner)}"
        )

    # 3) Non-trivial split self-test: quadratic in t (nt=3, nb=2, ny=1) with positive endpoints & negative middle coeff
    #    f(t) = (2t - 1)^2 + 1/16 > 0 on [0, 1] has Bernstein coeffs [17/16, -15/16, 17/16] (scaled: [17, -15, 17]) ->
    #    fails at root (min=-15 < 0, corners=+17 >= 0), splits on ax=0, both children become strictly positive!
    axes_1 = (ctypes.c_int * 1)(0)
    buf_sp = b"11 11 -f -f 11 11"  # hex: 17, 17, -15, -15, 17, 17
    rc = lib.bnb_q9_norad_run(3, 2, 1, 0, axes_1, 1, 100, 10, buf_sp, ctypes.byref(res))
    if rc != 0 or res.status != 1 or res.nodes != 3 or res.depth != 1:
        return False, f"de Casteljau split self-test failed: rc={rc} status={res.status} nodes={res.nodes} depth={res.depth}"

    return True, "OK"


def load_bnb_gmp() -> ctypes.CDLL | None:
    """Compile bnb_gmp.c on demand, run startup ABI + BnB self-tests, and return loaded CDLL
    (or None if gcc/libgmp is unavailable or self-test fails)."""
    global _LOADED_LIB, _LOAD_ATTEMPTED, _LOAD_STATUS
    if _LOAD_ATTEMPTED:
        return _LOADED_LIB
    _LOAD_ATTEMPTED = True

    if not C_SRC_PATH.exists():
        _LOAD_STATUS = f"missing source {C_SRC_PATH}"
        return None
    gcc = shutil.which("gcc")
    if not gcc:
        _LOAD_STATUS = "gcc not found in PATH (falling back to pure Python)"
        return None
    libgmp = _find_libgmp_path()
    if not libgmp:
        _LOAD_STATUS = "libgmp.so.10 not found (falling back to pure Python)"
        return None

    src_bytes = C_SRC_PATH.read_bytes()
    src_hash = hashlib.sha256(src_bytes).hexdigest()[:16]
    uid = os.getuid()
    cache_dir = Path(tempfile.gettempdir()) / f"q9_bnb_gmp_cache_{uid}"

    def _is_safe_dir(p: Path) -> bool:
        try:
            st = os.lstat(p)
        except OSError:
            return False
        return (
            stat.S_ISDIR(st.st_mode)
            and not stat.S_ISLNK(st.st_mode)
            and st.st_uid == uid
            and (st.st_mode & 0o022) == 0
        )

    def _is_safe_so(p: Path) -> bool:
        try:
            st = os.lstat(p)
        except OSError:
            return False
        return (
            stat.S_ISREG(st.st_mode)
            and not stat.S_ISLNK(st.st_mode)
            and st.st_uid == uid
            and (st.st_mode & 0o022) == 0
        )

    try:
        cache_dir.mkdir(mode=0o700, parents=True, exist_ok=True)
        st_dir = os.lstat(cache_dir)
        if stat.S_ISDIR(st_dir.st_mode) and not stat.S_ISLNK(st_dir.st_mode) and st_dir.st_uid == uid and (st_dir.st_mode & 0o077):
            os.chmod(cache_dir, 0o700)
    except OSError:
        pass
    if not _is_safe_dir(cache_dir):
        cache_dir = Path(tempfile.mkdtemp(prefix=f"q9_bnb_gmp_safe_{uid}_"))
        os.chmod(cache_dir, 0o700)
    so_path = cache_dir / f"libbnb_gmp_{src_hash}.so"

    if so_path.exists() and not _is_safe_so(so_path):
        cache_dir = Path(tempfile.mkdtemp(prefix=f"q9_bnb_gmp_safe_{uid}_"))
        os.chmod(cache_dir, 0o700)
        so_path = cache_dir / f"libbnb_gmp_{src_hash}.so"

    if not so_path.exists():
        tmp_so = cache_dir / f"libbnb_gmp_{src_hash}.{os.getpid()}.tmp.so"
        cmd = [gcc, "-O3", "-Wall", "-Wextra", "-shared", "-fPIC", str(C_SRC_PATH), "-o", str(tmp_so), libgmp]
        try:
            proc = subprocess.run(cmd, capture_output=True, text=True, timeout=30)
            if proc.returncode != 0:
                _LOAD_STATUS = f"gcc failed (rc={proc.returncode}): {proc.stderr.strip()[:200]}"
                if tmp_so.exists():
                    tmp_so.unlink()
                return None
            os.chmod(tmp_so, 0o700)
            os.replace(tmp_so, so_path)
        except Exception as exc:
            _LOAD_STATUS = f"compile error: {exc}"
            if tmp_so.exists():
                tmp_so.unlink()
            return None

    if not _is_safe_so(so_path):
        _LOAD_STATUS = f"unsafe shared library permissions/ownership: {so_path}"
        return None

    try:
        gmp_lib = ctypes.CDLL(libgmp, mode=ctypes.RTLD_GLOBAL)
        bits_per_limb = ctypes.c_int.in_dll(gmp_lib, "__gmp_bits_per_limb").value
        expected_bpl = 8 * ctypes.sizeof(ctypes.c_ulong)
        if bits_per_limb != expected_bpl:
            _LOAD_STATUS = f"GMP ABI mismatch: __gmp_bits_per_limb={bits_per_limb} != {expected_bpl}"
            return None
        lib = ctypes.CDLL(str(so_path))
        lib.bnb_gmp_abi_selftest.argtypes = []
        lib.bnb_gmp_abi_selftest.restype = ctypes.c_int
        lib.bnb_q9_norad_run.argtypes = [
            ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int,
            ctypes.POINTER(ctypes.c_int), ctypes.c_int,
            ctypes.c_int, ctypes.c_int,
            ctypes.c_char_p,
            ctypes.POINTER(BnbResult),
        ]
        lib.bnb_q9_norad_run.restype = ctypes.c_int
    except Exception as exc:
        _LOAD_STATUS = f"dlopen error: {exc}"
        return None

    ok, msg = _run_startup_selftest(lib)
    if not ok:
        _LOAD_STATUS = f"self-test failed: {msg}"
        return None

    _LOADED_LIB = lib
    _LOAD_STATUS = f"OK ({so_path.name}, sha256={src_hash}, gmp={libgmp})"
    return _LOADED_LIB


def gmp_status() -> str:
    load_bnb_gmp()
    return _LOAD_STATUS


def run_bnb_norad_gmp(
    aa_init: list[int],
    hng_init: list[tuple[int, int, int, int, int]],
    box_init,
    r0: Q,
    nt: int,
    nb: int,
    ny_cur: int,
    shape: tuple[int, int, int, int],
    axes_cur: tuple[int, ...],
    maxn: int,
    maxd: int,
) -> dict | None:
    """Invoke the C/GMP accelerator for the pure-integer (not has_rad) _run_bnb path.
    Returns None if the C/GMP library is unavailable or maxd > 63 (caller falls back to Python)."""
    if maxd > 63:
        return None
    lib = load_bnb_gmp()
    if lib is None:
        return None

    tokens = [f"{v:x}" for v in aa_init]
    for h in hng_init:
        tokens.extend(f"{v:x}" for v in h)
    hex_buf = " ".join(tokens).encode("ascii")

    n_ax = len(axes_cur)
    axes_c = (ctypes.c_int * max(1, n_ax))(*axes_cur) if n_ax else (ctypes.c_int * 1)(0)
    res = BnbResult()
    rc = lib.bnb_q9_norad_run(
        nt, nb, ny_cur, len(hng_init),
        axes_c, n_ax, maxn, maxd,
        hex_buf, ctypes.byref(res),
    )
    if rc != 0 or res.status < 0:
        raise ArithmeticError(f"bnb_q9_norad_run internal error (rc={rc}, status={res.status})")

    if res.status == 1:
        return {"pass": True, "depth": int(res.depth), "nodes": int(res.nodes), "shape": shape, "bnb_engine": "gmp"}

    def _sub_interval(j: int) -> tuple[Q, Q]:
        lo0, hi0 = box_init[j]
        w = hi0 - lo0
        den = 1 << int(res.bx_bits[j])
        idx = int(res.bx_idx[j])
        return lo0 + w * Q(idx, den), lo0 + w * Q(idx + 1, den)

    if res.status == 0:
        pt = [_sub_interval(j)[int(res.fail_corner[j])] for j in range(3)] + [r0]
        return {
            "pass": False,
            "reason": "negative vertex",
            "point": list(map(str, pt)),
            "nodes": int(res.nodes),
            "depth": int(res.depth),
            "bnb_engine": "gmp",
        }

    # status == 2: subdivision limit
    cand = [sum(_sub_interval(j)) / 2 for j in range(3)] + [r0]
    return {
        "pass": False,
        "reason": "subdivision limit",
        "nodes": int(res.nodes),
        "depth": int(res.depth),
        "candidate_point": list(map(str, cand)),
        "bnb_engine": "gmp",
    }


if __name__ == "__main__":
    lib = load_bnb_gmp()
    print("BNB_GMP_STATUS:", _LOAD_STATUS)
    if lib is None:
        raise SystemExit(1)
