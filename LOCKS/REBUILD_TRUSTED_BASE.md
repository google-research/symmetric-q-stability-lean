# Rebuilding the trusted base: toolchain and Mathlib packages

The trusted base of this release is the Lean toolchain plus Mathlib and its dependencies at fixed revisions. Nothing
in this directory is a binary: you obtain both from upstream with the official tools and check them against the pins
below. Do not run `lake update` (it would move the pins).

## Pins

| item | value |
|---|---|
| toolchain | `leanprover/lean4:v4.33.1` (`LOCKS/lean-toolchain`), commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6` (`LOCKS/TOOLCHAIN_COMMIT`) |
| official toolchain archive | `https://github.com/leanprover/lean4/releases/download/v4.33.1/lean-4.33.1-linux.tar.zst`, 570,405,234 bytes, sha256 `890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235` |
| Mathlib | `https://github.com/leanprover-community/mathlib4.git` at rev `0df444a360eaa60ab8c11dca51a86af692955474` (`LOCKS/lakefile.toml`, `LOCKS/lake-manifest.json`) |
| Mathlib's dependencies | plausible `b7eb3304aeae834b12dda98993a37f6a41f6f0bb`, LeanSearchClient `5f4d51b81cbd3f6b32b156bfad9056621a040404`, importGraph `16f02aa7642864af59f1ff0e384a015994db9118`, proofwidgets `4be2e3d5087eeb272cf5a8853b8f9dd025ef5957`, aesop `3448c0bcc5ce01b2d1546e483ec3620e32df3d0e`, Qq `92c15be17b7caf78c2ad767ec40f89052d908d81`, batteries `4488d40d070b9700d4d5a6aa342f0d40c31b2a2d`, Cli `6130a47896ce867c6a4a55373441e59e565bad0f` (`LOCKS/lake-manifest.json`) |

`lakefile.toml`, `lake-manifest.json` and `lean-toolchain` at the repository root are working copies of the files in
`LOCKS/`. The manifest is the one the campaigns built against, reduced to Mathlib and the packages Mathlib pulls in
(the local path dependency between the two campaign trees is gone: QStab, YuHalf and YuQ9 are now three libraries of
the single package `symmetric_q_stability`).

`LOCKS/SPEC_GATE_DIGESTS.tsv` lists the statement, sanity and trust-gate files with their sha256 as verified by the
campaigns and as released (after the license header and the comment-only release edits).

## Toolchain

```bash
elan toolchain install leanprover/lean4:v4.33.1      # or let elan read lean-toolchain
# or the official archive:
curl -LO https://github.com/leanprover/lean4/releases/download/v4.33.1/lean-4.33.1-linux.tar.zst
echo "890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235  lean-4.33.1-linux.tar.zst" | sha256sum -c
tar --zstd -xf lean-4.33.1-linux.tar.zst            # -> lean-4.33.1-linux/bin/lean
```

Check: `lean --version` prints
`Lean (version 4.33.1, x86_64-unknown-linux-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release)`
(the build and gate scripts refuse any other version).

**Verified (2026-12-03).** We downloaded the archive above (sha256 as listed). Its 17,505 entries (17,493 files and
12 symlinks) are byte-identical to the elan toolchain `leanprover/lean4:v4.33.1` that ran the acceptance builds.

## Mathlib packages

From the repository root (or any directory holding copies of `LOCKS/lakefile.toml`, `LOCKS/lake-manifest.json` and
`LOCKS/lean-toolchain`):

```bash
lake exe cache get        # clones the packages at the manifest revisions, downloads Mathlib's prebuilt oleans
```

The package olean roots are then `.lake/packages/<pkg>/.lake/build/lib/lean` for the eight packages aesop,
batteries, importGraph, LeanSearchClient, mathlib, plausible, proofwidgets and Qq (Cli has no oleans and is not
needed). `BUILD/build_plain.sh --packages .lake/packages ...` takes this directory as it is.

Check the revisions against the manifest:

```bash
python3 - <<'EOF'
import json, subprocess
m = json.load(open("LOCKS/lake-manifest.json"))
for p in m["packages"]:
    head = subprocess.run(["git", "-C", ".lake/packages/" + p["name"], "rev-parse", "HEAD"],
                          capture_output=True, text=True).stdout.strip()
    print("%-17s %s %s" % (p["name"], head, "OK" if head == p["rev"] else "MISMATCH (want %s)" % p["rev"]))
EOF
```

Check the compiled artifacts (`.olean`, `.olean.server`, `.olean.private`, `.ir`, `.ir.sig`; the editor index `.ilean`
and Lake's `.hash`/`.trace` files are left out) against the per-package digests below. Each digest is the sha256 of
the sorted lines `<path relative to the olean root>\t<sha256>\n`:

```bash
python3 - <<'EOF'
import hashlib, os
EXT = (".olean", ".olean.server", ".olean.private", ".ir", ".ir.sig")
for pkg in ["aesop", "batteries", "importGraph", "LeanSearchClient", "mathlib", "plausible", "proofwidgets", "Qq"]:
    root = os.path.join(".lake/packages", pkg, ".lake/build/lib/lean")
    rows = []
    for dp, dn, fn in os.walk(root):
        for f in fn:
            if f.endswith(EXT):
                p = os.path.join(dp, f)
                rows.append("%s\t%s\n" % (os.path.relpath(p, root), hashlib.sha256(open(p, "rb").read()).hexdigest()))
    print(pkg, len(rows), hashlib.sha256("".join(sorted(rows)).encode()).hexdigest())
EOF
```

| package | files | digest |
|---|---:|---|
| aesop | 660 | `795514ca5e1ca6ae8276ac9d43b9ceabff3454e5062eb96ace839393f04f586d` |
| batteries | 960 | `f7bfa91922447ac91262d6e6c63f0623b97f091debfc3d8f15e2700513232d37` |
| importGraph | 50 | `36ece208093d395d2785ce830dd81528b3fa4e59a871beff664b85c9be1fdb25` |
| LeanSearchClient | 20 | `7379d0276484c4b90b73e0658ce42322e62d2220feec0d8aafe59921693a1c0b` |
| mathlib | 41,570 | `244388eab9d03bf1e97f76ea65331d666cfe7d3240f951a59a52b32616450b07` |
| plausible | 65 | `a335a5b595207432550ea4d91b4698c81c75aa80d66d48d79cbeccd63a4677dc` |
| proofwidgets | 65 | `eacfacc31d8ea56efcc52ada484bc9214438992014e33e1d17a1c6fead03eec2` |
| Qq | 70 | `b9ecd2b3862d52c2998d2aab7dcba3843ad681b77679f971ae7719bfa1df9340` |

**Verified (2026-12-03).** In an empty directory holding only the three `LOCKS/` files, `lake exe cache get` (Lake
5.0.0 of Lean 4.33.1) cloned all nine packages at the manifest revisions and produced package olean roots that are
byte-identical to the ones the acceptance builds used: of 113,020 files in the eight roots, 113,004 are identical,
including every `.olean`, `.olean.server`, `.olean.private`, `.ilean`, `.ir` and `.ir.sig`. The other 16 are Lake's
own bookkeeping files (11 `.trace`, 5 `.hash`), which `lean` does not read. The snippet above prints the digests in
the table for both trees.
