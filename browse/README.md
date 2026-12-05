# browse/: the handwritten Lean sources, for reading

This directory holds read-only copies of the hand-written part of the Lean sources, so that the
definitions, statements and proof structure can be read on GitHub. It is not a build tree: many files
here import machine-generated certificate modules that are not copied here. To build or check anything,
use the full sources and `BUILD/` (see `BUILD/EXPECTED.md`).

Every file is a byte-identical copy of the corresponding file of the full sources (same relative path).

## What is included

| directory | files | size | selection |
|---|---:|---:|---|
| `QStab/` | 255 | 5.4 MB | all files |
| `YuHalf/` | 47 | 3.9 MB | all files except `YuHalf/Cert/Data/` |
| `YuHalf.lean`, `YuQ9.lean` | 2 | 0.1 KB | library root files |
| `YuQ9/*.lean` | 8 | 76 KB | `Spec`, `SpecSanity`, `Gate`, `GateCheck`, `GateCheckBackbone`, `GateCheckFull`, `Headline`, `HeadlineH0` |
| `YuQ9/Reduction/` | 2 | 95 KB | all files |
| `YuQ9/Bridge/` | 1 | 24 KB | all files |
| `YuQ9/Base97/` | 7 | 425 KB | all files |
| `YuQ9/HC/` | 2 | 121 KB | all files |
| `YuQ9/Tails/` | 6 | 310 KB | all files |
| `YuQ9/Fourier/` | 7 | 540 KB | all files (the Fourier engines) |
| `YuQ9/Cert/` | 41 | 3.5 MB | all files (the certificate checkers and their soundness proofs) |
| `YuQ9/Ell/` | 36 | 2.5 MB | the top-level engine files (see exclusions) |
| `YuQ9/Exterior/` | 25 | 573 KB | the top-level claim and assembly files (see exclusions) |
| `YuQ9/Interior/` | 77 | 730 KB | the assembly and soundness files (see below) |
| **total** | **516** | **18.2 MB** | |

`YuQ9/Interior/` contains:
- the 16 files that are not specific to one slab: `Assembly`, `AssemblyUncond`, `SlabSoundCore`,
  `DischargeFourier`, `EllAnchorBridge`, `EllAnchorEval`, `EllAnchorSound`, `EllLorenzAll`,
  `LorenzAdapterEval`, `LorenzAdapterSound`, `SmoothBridgeAux`, `SmoothBridgeEval`, `SmoothBridgeFastEval`,
  `SmoothBridgeFastSound`, `SmoothBridgeSound`, `SmoothBridgeTaylor`;
- the per-slab composition files that state and assemble each slab: `Slab03Uncond` .. `Slab31Uncond` (29; each
  proves `YuQ9.Interior.slabNN_strict_uncond`, the theorems that discharge the 29 hypotheses of
  `YuQ9.all13Headlines_of_remaining_slabs` in `YuQ9/GateCheckBackbone.lean`), `Slab03LorenzDischarged` ..
  `Slab31LorenzDischarged` (29), and `Slab02LorenzDischarge`, `Slab32LorenzDischarge`, `Slab33LorenzDischarge` (3).

## What is left out (machine-generated certificate data)

| excluded | files |
|---|---:|
| `YuHalf/Cert/Data/` (generated q = 1/2 certificate data, 34 MB) | 534 |
| `YuQ9/Interior/Fourier/` (generated Fourier-cut certificates) | 120,165 |
| `YuQ9/Interior/Slab*Poly3D/`, `YuQ9/Interior/Slab*LowBeta/` (generated positivity shards) | 32,095 |
| other per-slab files `YuQ9/Interior/SlabNN*.lean` (generated: `Data*`, `DataSmooth*`, `DataTables`, `DataGrid`, `EllU*`, `EllSummaries`, `EllLorenz`, `StdLorenz*`, `Lorenz{C,P,PW,Smooth,Summaries}*`, `Bridge`, `SmoothBridge`, `FourierExcl`, `Poly3D`, `LowBeta`, `SmoothCert`) | 19,062 |
| `YuQ9/Ell/TwoPtFast/`, `YuQ9/Ell/Hess/` (generated anchor shards) | 11,342 + 1,539 |
| `YuQ9/Ell/*Data*.lean` (`EllR0637HessData*`, `InteriorAnchors{High,Low}Data_*`) | 54 |
| `YuQ9/Ell/EllR0637TwoPt4DPilot0/1`, `EllR0637TwoPtCollar`, `EllR0637TwoPtSlab0/1` (numeric shards) | 5 |
| `YuQ9/Exterior/*Data*.lean` (`Claim4MidData`, `Claim4ScalarData*`, `Claim5aData*`; `Claim4MidDataBridge` is kept) | 37 |
| `YuQ9/Exterior/MidPoly3D/`, `HighRhoPoly3D/`, `HighRhoFourierCut/`, `HighRhoFourierExcl/` (generated shards) | 16 + 64 + 220 + 14 |

The rule used for `YuQ9/Ell/` and `YuQ9/Exterior/`: keep the top-level files, drop subdirectories, files whose
name contains `Data` (unless it ends in `Bridge`), and files that are mostly numerals (digits make up 35% or more
of the text). The counts above are from the campaign source trees this release was cut from.
