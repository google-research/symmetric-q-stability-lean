# Verification record: the 30 uniform clean-rebuild trust-gate runs

The YuQ9 trust gate (`YuQ9/Gate.lean`) inspects the elaborated kernel environment. `#yuq9_gate_check [roots]` walks
the dependency cone of the given declarations (`scope=decls`), and `#yuq9_gate_modules YuQ9 YuHalf QStab` walks the
cone of every constant of every project module in the import closure (`scope=modules`). A run passes when both report
`OK`, the axioms in the cone are among `propext`, `Classical.choice`, `Quot.sound`, and there are no error findings
(`sorryAx`, `native_decide`/`Lean.ofReduceBool`/`Lean.trustCompiler`, other axioms, missing constants, project
`@[extern]`/`@[implemented_by]`/`unsafe`) and no warning findings (`partial`, `opaque`). `#yuq9_gate_crosscheck`
compares the gate's axiom set with Lean's own `#print axioms` traversal (`Lean.CollectAxioms`).

The headline theorems follow from the backbone (run 1), whose theorem `YuQ9.all13Headlines_of_remaining_slabs` takes
the 29 middle-slab statements `SlabStrict a_k b_k` (k = 03 .. 31) as hypotheses, together with the 29 theorems
`YuQ9.Interior.slabNN_strict_uncond` that prove them (runs 2–30). `BUILD/check_assembly.py --lean-check` verifies
that all 29 elaborated hypotheses match both the released source statements and all 29 `#check` lines in `final/receipts/`.

All 30 runs were executed on a **clean from-scratch rebuild of all 656,221 released source files** using Lean v4.33.1
(commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`), Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`, and
`BUILD/run_gate.sh` (`BUILD/MODULE_OPTIONS.tsv`). Every run includes `#yuq9_gate_check`, `#yuq9_gate_modules`,
`#yuq9_gate_crosscheck`, `#print axioms`, and (for all 29 middle slabs) `#check @YuQ9.Interior.slabNN_strict_uncond`.
The receipts (`final/receipts/gate_*.log`) are the unmodified plain Lean outputs (zero edited lines, zero host names).

**Total gate wall time across all 30 runs:** 74,034 s (20.56 h single-host sum; ran in parallel across 6 hosts); **middle-slab range:** 606 s (`slab04`) to 14,773 s (`slab12`); **peak RSS:** 103.0 GiB (`slab12`).

## Summary

| run | component | receipt | roots | decls cone n | project | library | modules scope | modules cone n | axioms | errors | warnings | crosscheck | wall time | peak RSS |
|---:|---|---|---:|---:|---:|---:|---|---:|---|---:|---:|---|---:|---:|
| 1 | backbone | `gate_backbone.log` | 10 | 826,783 | 767,331 | 59,452 | `YuQ9,YuHalf,QStab(6345)` | 856,252 | [Classical.choice, Quot.sound, propext] | 0 | 0 | PASS | 1,135 s | 17.1 GiB |
| 2 | slab03 | `gate_slab03.log` | 1 | 2,250,454 | 2,191,653 | 58,801 | `YuQ9,YuHalf,QStab(48630)` | 2,814,396 | [Classical.choice, Quot.sound, propext] | 0 | 0 | PASS | 1,027 s | 46.2 GiB |
| 3 | slab04 | `gate_slab04.log` | 1 | 1,500,795 | 1,441,994 | 58,801 | `YuQ9,YuHalf,QStab(54372)` | 2,108,125 | [Classical.choice, Quot.sound, propext] | 0 | 0 | PASS | 606 s | 30.9 GiB |
| 4 | slab05 | `gate_slab05.log` | 1 | 1,880,868 | 1,822,067 | 58,801 | `YuQ9,YuHalf,QStab(60244)` | 2,518,959 | [Classical.choice, Quot.sound, propext] | 0 | 0 | PASS | 790 s | 33.3 GiB |
| 5 | slab06 | `gate_slab06.log` | 1 | 2,945,417 | 2,886,616 | 58,801 | `YuQ9,YuHalf,QStab(63751)` | 3,602,901 | [Classical.choice, Quot.sound, propext] | 0 | 0 | PASS | 1,125 s | 37.9 GiB |
| 6 | slab07 | `gate_slab07.log` | 1 | 6,232,035 | 6,173,234 | 58,801 | `YuQ9,YuHalf,QStab(64716)` | 6,910,533 | [Classical.choice, Quot.sound, propext] | 0 | 0 | PASS | 1,386 s | 43.9 GiB |
| 7 | slab08 | `gate_slab08.log` | 1 | 4,956,668 | 4,897,867 | 58,801 | `YuQ9,YuHalf,QStab(65539)` | 5,636,357 | [Classical.choice, Quot.sound, propext] | 0 | 0 | PASS | 1,672 s | 53.1 GiB |
| 8 | slab09 | `gate_slab09.log` | 1 | 6,691,027 | 6,632,226 | 58,801 | `YuQ9,YuHalf,QStab(68192)` | 7,384,722 | [Classical.choice, Quot.sound, propext] | 0 | 0 | PASS | 1,497 s | 46.9 GiB |
| 9 | slab10 | `gate_slab10.log` | 1 | 10,260,177 | 10,201,376 | 58,801 | `YuQ9,YuHalf,QStab(69967)` | 10,960,704 | [Classical.choice, Quot.sound, propext] | 0 | 0 | PASS | 2,198 s | 55.4 GiB |
| 10 | slab11 | `gate_slab11.log` | 1 | 20,277,351 | 20,218,550 | 58,801 | `YuQ9,YuHalf,QStab(77593)` | 21,012,067 | [Classical.choice, Quot.sound, propext] | 0 | 0 | PASS | 4,169 s | 77.0 GiB |
| 11 | slab12 | `gate_slab12.log` | 1 | 41,080,514 | 41,021,713 | 58,801 | `YuQ9,YuHalf,QStab(99134)` | 41,853,551 | [Classical.choice, Quot.sound, propext] | 0 | 0 | PASS | 14,773 s | 103.0 GiB |
| 12 | slab13 | `gate_slab13.log` | 1 | 19,777,413 | 19,718,612 | 58,801 | `YuQ9,YuHalf,QStab(94620)` | 20,554,145 | [Classical.choice, Quot.sound, propext] | 0 | 0 | PASS | 4,657 s | 95.8 GiB |
| 13 | slab14 | `gate_slab14.log` | 1 | 15,601,421 | 15,542,620 | 58,801 | `YuQ9,YuHalf,QStab(101773)` | 16,407,205 | [Classical.choice, Quot.sound, propext] | 0 | 0 | PASS | 4,544 s | 96.6 GiB |
| 14 | slab15 | `gate_slab15.log` | 1 | 20,120,674 | 20,061,873 | 58,801 | `YuQ9,YuHalf,QStab(109110)` | 20,946,100 | [Classical.choice, Quot.sound, propext] | 0 | 0 | PASS | 5,183 s | 102.5 GiB |
| 15 | slab16 | `gate_slab16.log` | 1 | 16,130,654 | 16,071,853 | 58,801 | `YuQ9,YuHalf,QStab(108907)` | 16,968,088 | [Classical.choice, Quot.sound, propext] | 0 | 0 | PASS | 4,610 s | 102.6 GiB |
| 16 | slab17 | `gate_slab17.log` | 1 | 5,280,078 | 5,221,277 | 58,801 | `YuQ9,YuHalf,QStab(80494)` | 5,978,806 | [Classical.choice, Quot.sound, propext] | 0 | 0 | PASS | 1,816 s | 64.8 GiB |
| 17 | slab18 | `gate_slab18.log` | 1 | 10,405,445 | 10,346,644 | 58,801 | `YuQ9,YuHalf,QStab(102702)` | 11,243,808 | [Classical.choice, Quot.sound, propext] | 0 | 0 | PASS | 3,719 s | 91.2 GiB |
| 18 | slab19 | `gate_slab19.log` | 1 | 6,211,731 | 6,152,930 | 58,801 | `YuQ9,YuHalf,QStab(84997)` | 6,939,154 | [Classical.choice, Quot.sound, propext] | 0 | 0 | PASS | 1,794 s | 70.5 GiB |
| 19 | slab20 | `gate_slab20.log` | 1 | 9,068,233 | 9,009,432 | 58,801 | `YuQ9,YuHalf,QStab(102542)` | 9,908,999 | [Classical.choice, Quot.sound, propext] | 0 | 0 | PASS | 3,320 s | 95.4 GiB |
| 20 | slab21 | `gate_slab21.log` | 1 | 4,563,443 | 4,504,642 | 58,801 | `YuQ9,YuHalf,QStab(85286)` | 5,324,822 | [Classical.choice, Quot.sound, propext] | 0 | 0 | PASS | 1,529 s | 65.9 GiB |
| 21 | slab22 | `gate_slab22.log` | 1 | 4,533,816 | 4,475,015 | 58,801 | `YuQ9,YuHalf,QStab(89265)` | 5,332,108 | [Classical.choice, Quot.sound, propext] | 0 | 0 | PASS | 1,653 s | 63.4 GiB |
| 22 | slab23 | `gate_slab23.log` | 1 | 2,975,863 | 2,917,062 | 58,801 | `YuQ9,YuHalf,QStab(76024)` | 3,683,217 | [Classical.choice, Quot.sound, propext] | 0 | 0 | PASS | 1,103 s | 51.8 GiB |
| 23 | slab24 | `gate_slab24.log` | 1 | 3,328,961 | 3,270,160 | 58,801 | `YuQ9,YuHalf,QStab(81518)` | 4,103,010 | [Classical.choice, Quot.sound, propext] | 0 | 0 | PASS | 1,105 s | 51.9 GiB |
| 24 | slab25 | `gate_slab25.log` | 1 | 3,676,368 | 3,617,567 | 58,801 | `YuQ9,YuHalf,QStab(81177)` | 4,437,192 | [Classical.choice, Quot.sound, propext] | 0 | 0 | PASS | 1,709 s | 56.2 GiB |
| 25 | slab26 | `gate_slab26.log` | 1 | 3,158,477 | 3,099,676 | 58,801 | `YuQ9,YuHalf,QStab(83063)` | 3,953,899 | [Classical.choice, Quot.sound, propext] | 0 | 0 | PASS | 1,380 s | 50.8 GiB |
| 26 | slab27 | `gate_slab27.log` | 1 | 2,904,613 | 2,845,812 | 58,801 | `YuQ9,YuHalf,QStab(71017)` | 3,603,858 | [Classical.choice, Quot.sound, propext] | 0 | 0 | PASS | 1,248 s | 47.3 GiB |
| 27 | slab28 | `gate_slab28.log` | 1 | 2,771,376 | 2,712,575 | 58,801 | `YuQ9,YuHalf,QStab(74952)` | 3,511,715 | [Classical.choice, Quot.sound, propext] | 0 | 0 | PASS | 1,157 s | 45.4 GiB |
| 28 | slab29 | `gate_slab29.log` | 1 | 2,546,106 | 2,487,305 | 58,801 | `YuQ9,YuHalf,QStab(72821)` | 3,296,601 | [Classical.choice, Quot.sound, propext] | 0 | 0 | PASS | 1,162 s | 44.3 GiB |
| 29 | slab30 | `gate_slab30.log` | 1 | 1,241,721 | 1,182,920 | 58,801 | `YuQ9,YuHalf,QStab(50659)` | 1,815,998 | [Classical.choice, Quot.sound, propext] | 0 | 0 | PASS | 662 s | 32.8 GiB |
| 30 | slab31 | `gate_slab31.log` | 1 | 2,183,794 | 2,124,993 | 58,801 | `YuQ9,YuHalf,QStab(64444)` | 2,903,864 | [Classical.choice, Quot.sound, propext] | 0 | 0 | PASS | 1,306 s | 48.5 GiB |

Every run: status `OK` on both scopes, axioms exactly `[Classical.choice, Quot.sound, propext]`, `errors=0`,
`warnings=0`, `#yuq9_gate_crosscheck` `PASS`, and every root `depends on axioms: [propext, Classical.choice, Quot.sound]`.

### Notes on elaboration options (`Elab.async`) and source restorations

- **Auxiliary `_proof_*` counts vs. the earlier development campaign:** the earlier development campaign compiled
  modules with `-DElab.async=false`, whereas this clean rebuild uses standard Lake-default elaboration (`Elab.async`
  enabled) except on the `LowBeta` shards and 167 unsplit `Slab13`/`Slab30` `Poly3D.S#` shards recorded in
  `BUILD/MODULE_OPTIONS.tsv` (for memory headroom). Changing `Elab.async` affects only the number and names of
  compiler-generated auxiliary `_proof_*` constants in `project` counts, never any theorem statement, module set,
  library constant count (`58,801` / `65,109` on every middle slab; `59,452` / `65,001` on the backbone), or axiom set.
- **Source files restored during the clean rebuild:** compiling the released tree from scratch caught four files
  where the working copy had diverged from the verified archive after compilation: `YuQ9/Interior/Fourier/Slab32SmallBReuse.lean`
  (in the backbone), `YuQ9/Interior/Slab11LowBeta/L788.lean`, `YuQ9/Interior/Slab14LowBeta/L795.lean`, and
  `YuQ9/Interior/Slab12LowBeta/L1059.lean`. All four were restored from the verified campaign archives before packing
  the v1.0.0 source release and are compiled and gated in the 30 uniform runs above.

## Type of each middle-slab theorem (from all 29/29 `#check` lines)

| slab | `#check @YuQ9.Interior.slabNN_strict_uncond` |
|---|---|
| 03 | `YuQ9.Interior.SlabStrict (2 / 5) (93 / 200)` |
| 04 | `YuQ9.Interior.SlabStrict (93 / 200) (99 / 200)` |
| 05 | `YuQ9.Interior.SlabStrict (99 / 200) (257 / 500)` |
| 06 | `YuQ9.Interior.SlabStrict (257 / 500) (53 / 100)` |
| 07 | `YuQ9.Interior.SlabStrict (53 / 100) (271 / 500)` |
| 08 | `YuQ9.Interior.SlabStrict (271 / 500) (137 / 250)` |
| 09 | `YuQ9.Interior.SlabStrict (137 / 250) (139 / 250)` |
| 10 | `YuQ9.Interior.SlabStrict (139 / 250) (141 / 250)` |
| 11 | `YuQ9.Interior.SlabStrict (141 / 250) (143 / 250)` |
| 12 | `YuQ9.Interior.SlabStrict (143 / 250) (29 / 50)` |
| 13 | `YuQ9.Interior.SlabStrict (29 / 50) (147 / 250)` |
| 14 | `YuQ9.Interior.SlabStrict (147 / 250) (149 / 250)` |
| 15 | `YuQ9.Interior.SlabStrict (149 / 250) (151 / 250)` |
| 16 | `YuQ9.Interior.SlabStrict (151 / 250) (153 / 250)` |
| 17 | `YuQ9.Interior.SlabStrict (153 / 250) (31 / 50)` |
| 18 | `YuQ9.Interior.SlabStrict (31 / 50) (629 / 1000)` |
| 19 | `YuQ9.Interior.SlabStrict (629 / 1000) (637 / 1000)` |
| 20 | `YuQ9.Interior.SlabStrict (637 / 1000) (129 / 200)` |
| 21 | `YuQ9.Interior.SlabStrict (129 / 200) (653 / 1000)` |
| 22 | `YuQ9.Interior.SlabStrict (653 / 1000) (661 / 1000)` |
| 23 | `YuQ9.Interior.SlabStrict (661 / 1000) (669 / 1000)` |
| 24 | `YuQ9.Interior.SlabStrict (669 / 1000) (169 / 250)` |
| 25 | `YuQ9.Interior.SlabStrict (169 / 250) (687 / 1000)` |
| 26 | `YuQ9.Interior.SlabStrict (687 / 1000) (349 / 500)` |
| 27 | `YuQ9.Interior.SlabStrict (349 / 500) (71 / 100)` |
| 28 | `YuQ9.Interior.SlabStrict (71 / 100) (723 / 1000)` |
| 29 | `YuQ9.Interior.SlabStrict (723 / 1000) (369 / 500)` |
| 30 | `YuQ9.Interior.SlabStrict (369 / 500) (189 / 250)` |
| 31 | `YuQ9.Interior.SlabStrict (189 / 250) (389 / 500)` |

## Receipt files

All 30 receipts are unmodified plain Lean outputs from `BUILD/run_gate.sh` (`0` edited lines; no host names or
internal paths appear in any receipt).

| receipt | bytes | sha256 |
|---|---:|---|
| `gate_backbone.log` | 4161 | `40d7cdc32d229c2ca1fb8a2ed3aacfb05130d84837061333713b878ec66d0516` |
| `gate_slab03.log` | 3287 | `16c49187e26d6deebc100e70d33f28be6131113bf27bde72610893497aac03ba` |
| `gate_slab04.log` | 3290 | `66525c75d84293b8ae18e1039b2a257e4af3d8e9bb5a9f6a2b982af9a1bf215f` |
| `gate_slab05.log` | 3291 | `0979f09de6d98d6f172a42caa2ce028ab4ff2f74cc07e0a3900af666e9a580cb` |
| `gate_slab06.log` | 3291 | `674848cec9c1c241758fff6a33d2c041e66717733969166ec744470eedda198c` |
| `gate_slab07.log` | 3291 | `e5da04d9050c024a2ce903cd4d28a98a905bc608100ab79f4c822903bd0e7136` |
| `gate_slab08.log` | 3292 | `88426c5b9b90912d421cacac47181cadff0d9722bc0bb68f67e52187ba999ba7` |
| `gate_slab09.log` | 3292 | `0fb1d7ddffc821d73e3e614d6bc5de026c491b9c2dfae0f277cac710e5afc00b` |
| `gate_slab10.log` | 3298 | `b865065ffe20807467203cdaa1dca3e1a008a5ac2e51f867fc684fb34bb301a5` |
| `gate_slab11.log` | 3298 | `b8502f1d86912a81c4957e04b5e62d73f57c9f7321fccd461fd7afe32b808fbb` |
| `gate_slab12.log` | 3296 | `247a988d74fe6ca98830dc25c89a927f0be3a4a44cbb4af72a7b334227b152e3` |
| `gate_slab13.log` | 3296 | `b69939503dd2bb4193548278f1ef9e0b105c691289edb935b9a2ad880bc37b1d` |
| `gate_slab14.log` | 3300 | `c8cd6f564fbffda01c13a67ca758b4f89f622dfe1c06d2332b064b094483152d` |
| `gate_slab15.log` | 3300 | `061271e72691fc84e0d5290235e4876a2f06aa4ae24b8608221f328b035449d9` |
| `gate_slab16.log` | 3300 | `4dcc5f0918e67ebdb7dc2e9d777724341ba0be3fae67f700a4121b7977d9a03b` |
| `gate_slab17.log` | 3290 | `ddbdf9f0d10297c859b65ff192f8c9d546d1511d6e150b99a6d83a3eed8ce7eb` |
| `gate_slab18.log` | 3299 | `4bb2a1d14ee1eda2cfbe1ed77bf7b8828a7d250bdded3541817df078b321a957` |
| `gate_slab19.log` | 3294 | `def63a1408583000eb2401694558e8d1d696f7d38d4306e541d269892b2a771b` |
| `gate_slab20.log` | 3295 | `26abc0e39ff6f7bd9f829f755fa252cf9fff239cf68dacf49d5bf7d8619752df` |
| `gate_slab21.log` | 3293 | `7375beb6e7e2efb52cf82dfc9e35cd12e0e3303670bd89e9c4f5894874b304bb` |
| `gate_slab22.log` | 3294 | `cdc03e1a7a13c71178837224d08ffd01a2c4c052c266069858c996a71fecf595` |
| `gate_slab23.log` | 3294 | `7c265c0c7d802dc863931898d49edb342177f09a603c17ea8d898f571dd1a6b3` |
| `gate_slab24.log` | 3293 | `b5a4dc4d9ac66cb2d8920f197d03d835d5e3f04b8e343718f6addd89982a8d71` |
| `gate_slab25.log` | 3293 | `fd323fb5bc36561bd7aea7dd1ce2cbfd4b5026155b497372f3777594dea3c78c` |
| `gate_slab26.log` | 3293 | `e0d57d7890d6a2a5c0de1015a6fcfd749a0624e0d4ca8b3cfd92edc2eaa91800` |
| `gate_slab27.log` | 3291 | `2d9387f3bc5489b691ee6eb6c41a676f3e638137ea42febe11053d269691f818` |
| `gate_slab28.log` | 3292 | `e7a937eb693099471008d66418f81831a8db28def05cd20f7efce06347c4a124` |
| `gate_slab29.log` | 3293 | `33b84cdfc9d8103bf7d9bdd5a620a325e331c6ecabd7bb7c2d7bc26b165a94c9` |
| `gate_slab30.log` | 3292 | `6a566233c0a9d04aaec0a740f45b5cf398cc2a6e260248787651165e0eb5bc1a` |
| `gate_slab31.log` | 3292 | `c2443603ee7b674b365b7461fff8b51f23cb6eefe373e4efbe8d72fe75798bf6` |
