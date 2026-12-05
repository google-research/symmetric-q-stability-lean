#!/usr/bin/env python3
# Copyright 2026 Google LLC
# Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
"""Check that the in-repository cross-check copies equal the frozen bundles up to license headers.

For every file listed in a frozen manifest (q9_audit_bundle/SHA256SUMS.v1.0, and the recorded
sha256 of qhalf/cert_yu_gm_arb.py), this reads the in-repository copy, removes the two-line
license header if present (it must be exactly the header below, directly after an optional
shebang line), and compares the sha256 with the frozen value.  Files that are not in git
(q9_cover.json.gz, a release asset) are reported as "release asset" unless present.

Usage (from the repository root or from crosscheck/):
  python3 crosscheck/check_frozen_equivalence.py
Exit status 0 iff every file present matches.
"""

import hashlib
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
LICENSE_NOTICE = (
    b'Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in '
    b'compliance with the License. You may obtain a copy of the License at '
    b'https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, '
    b'software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR '
    b'CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing '
    b'permissions and limitations under the License.'
)
HASH_HEADER = b"# Copyright 2026 Google LLC\n# " + LICENSE_NOTICE + b"\n"
C_HEADER = b"/* Copyright 2026 Google LLC */\n/* " + LICENSE_NOTICE + b" */\n"
GM_FROZEN_SHA256 = "d189228cc60213b6301e4e5cbe21208c47b88695d6deabd0ac1935c93c38fe64"
Q9_FROZEN_MANIFEST_SHA256 = "c0cd4cbfd4808cc601f33c6cbd073fa95acb0ff978f2d449b32331df4444f07f"


def strip_header(data: bytes):
    """Return (bytes without the license header, header_found)."""
    if data.startswith(C_HEADER):
        return data[len(C_HEADER):], True
    pos = 0
    if data.startswith(b"#!"):
        pos = data.find(b"\n") + 1
    if data[pos:pos + len(HASH_HEADER)] == HASH_HEADER:
        return data[:pos] + data[pos + len(HASH_HEADER):], True
    return data, False


def main() -> int:
    bad = 0
    bundle = os.path.join(HERE, "q9_audit_bundle")
    manifest = os.path.join(bundle, "SHA256SUMS.v1.0")
    raw = open(manifest, "rb").read()
    msha = hashlib.sha256(raw).hexdigest()
    print(f"q9_audit_bundle/SHA256SUMS.v1.0 sha256 {msha} "
          f"({'matches' if msha == Q9_FROZEN_MANIFEST_SHA256 else 'DOES NOT MATCH'} the digest cited in the paper)")
    bad += msha != Q9_FROZEN_MANIFEST_SHA256
    counts = {"identical": 0, "header-only": 0, "release asset (absent)": 0, "MISMATCH": 0}
    for line in raw.decode().splitlines():
        want, rel = line.split("  ", 1)
        p = os.path.join(bundle, rel)
        if not os.path.exists(p):
            counts["release asset (absent)"] += 1
            print(f"  release asset, not in git: {rel}")
            continue
        data = open(p, "rb").read()
        body, had = strip_header(data)
        ok = hashlib.sha256(body).hexdigest() == want
        if not ok:
            counts["MISMATCH"] += 1
            bad += 1
            print(f"  MISMATCH: {rel}")
        else:
            counts["header-only" if had else "identical"] += 1
    print(f"q9_audit_bundle: {counts}")
    gm = os.path.join(HERE, "qhalf", "cert_yu_gm_arb.py")
    body, had = strip_header(open(gm, "rb").read())
    ok = hashlib.sha256(body).hexdigest() == GM_FROZEN_SHA256
    print(f"qhalf/cert_yu_gm_arb.py: {'header-only difference' if ok and had else 'identical' if ok else 'MISMATCH'} "
          f"(frozen sha256 {GM_FROZEN_SHA256[:16]}...)")
    bad += not ok
    print("RESULT:", "OK" if not bad else "FAIL")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
