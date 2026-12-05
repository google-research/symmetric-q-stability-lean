# Third-party notices

**No third-party code or binaries are redistributed** in this repository or in its release assets. The release assets
contain only the sources of this project (`QStab`, `YuHalf`, `YuQ9`).

## Lean toolchain

The Lean toolchain (`leanprover/lean4:v4.33.1`, commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`) is not
redistributed. Readers install the official release, for example with `elan`.

## Mathlib and its dependencies

Mathlib and its dependencies are not included. Readers fetch them from their upstream repositories at the revisions
pinned in `LOCKS/lake-manifest.json`, with Lake (`lake exe cache get` downloads Mathlib's prebuilt files, or the
packages can be built from source). The copyright belongs to each package's authors; see the upstream repositories.

| package (Lake name) | upstream | pinned revision | license |
|---|---|---|---|
| Mathlib (`mathlib`) | https://github.com/leanprover-community/mathlib4 | `0df444a360eaa60ab8c11dca51a86af692955474` | Apache License 2.0 |
| Batteries (`batteries`) | https://github.com/leanprover-community/batteries | `4488d40d070b9700d4d5a6aa342f0d40c31b2a2d` | Apache License 2.0 |
| Aesop (`aesop`) | https://github.com/leanprover-community/aesop | `3448c0bcc5ce01b2d1546e483ec3620e32df3d0e` | Apache License 2.0 |
| Qq (`Qq`) | https://github.com/leanprover-community/quote4 | `92c15be17b7caf78c2ad767ec40f89052d908d81` | Apache License 2.0 |
| ProofWidgets (`proofwidgets`) | https://github.com/leanprover-community/ProofWidgets4 | `4be2e3d5087eeb272cf5a8853b8f9dd025ef5957` | Apache License 2.0 |
| import-graph (`importGraph`) | https://github.com/leanprover-community/import-graph | `16f02aa7642864af59f1ff0e384a015994db9118` | Apache License 2.0 |
| Plausible (`plausible`) | https://github.com/leanprover-community/plausible | `b7eb3304aeae834b12dda98993a37f6a41f6f0bb` | Apache License 2.0 |
| LeanSearchClient (`LeanSearchClient`) | https://github.com/leanprover-community/LeanSearchClient | `5f4d51b81cbd3f6b32b156bfad9056621a040404` | Apache License 2.0 |
| lean4-cli (`Cli`) | https://github.com/leanprover/lean4-cli | `6130a47896ce867c6a4a55373441e59e565bad0f` (input revision `v4.33.0`) | MIT License |

`Cli` is a build-tool dependency of import-graph (required there at `v4.33.0`).

## The cross-check bundle

The independent numerical cross-check in `crosscheck/` runs on CPython with `python-flint` (FLINT/Arb, which link
against GMP and MPFR), and its optional C accelerator is compiled at run time with a C compiler and loads GMP. These
libraries and tools are used at run time only; none of them is redistributed here. Readers install them from their
upstream distributions; `crosscheck/README.md` lists their licenses. The versions used for the paper's runs are
listed in Table 14 of the paper (Python 3.13.18, python-flint 0.9.0, GCC 15.2.0, GMP 6.3.0).
