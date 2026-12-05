# Verification record: the 23 archived trust-gate runs

The YuQ9 trust gate (`YuQ9/Gate.lean`) inspects the elaborated kernel environment. `#yuq9_gate_check [roots]` walks
the dependency cone of the given declarations (`scope=decls`), `#yuq9_gate_modules YuQ9 YuHalf QStab` the cone of
every constant of every project module in the import closure (`scope=modules`). A run passes when both report `OK`,
the axioms in the cone are among `propext`, `Classical.choice`, `Quot.sound`, and there are no error findings
(`sorryAx`, `native_decide`/`Lean.ofReduceBool`/`Lean.trustCompiler`, other axioms, missing constants, project
`@[extern]`/`@[implemented_by]`/`unsafe`) and no warning findings (`partial`, `opaque`). `#yuq9_gate_crosscheck`
compares the gate's axiom set with Lean's own `#print axioms` traversal (`Lean.CollectAxioms`).

The headline theorems follow from the backbone (run 1), whose theorem `YuQ9.all13Headlines_of_remaining_slabs` takes
the 29 middle-slab statements `SlabStrict a_k b_k` (k = 03 .. 31) as hypotheses, together with the 29 theorems
`YuQ9.Interior.slabNN_strict_uncond` that prove them (runs 2-23). `BUILD/check_assembly.py` checks that the 29
hypotheses are exactly the 29 slab statements.

All 23 runs used Lean v4.33.1 and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. The receipts are the plain
Lean output (`final/receipts/*.log`). Runs 2-23 fed a driver of the form of `final/GateSlabNN.lean` to `lean --stdin`
(hence `module=_stdin`); run 1 is the compilation of `YuQ9/GateCheckBackbone.lean` itself.

## Summary

| run | component | receipt | roots | decls cone n | project | library | modules scope | modules cone n | axioms | errors | warnings | crosscheck | recorded time |
|---:|---|---|---:|---:|---:|---:|---|---:|---|---:|---:|---|---:|
| 1 | backbone | `gate_NF0_backbone.log` | 10 | 825,566 | 766,114 | 59,452 | `YuQ9,YuHalf,QStab(6345)` | 855,035 | Classical.choice, Quot.sound, propext | 0 | 0 | PASS | - |
| 2 | slab03 | `gate_D_s03_06.log` | 1 | 2,241,041 | 2,182,240 | 58,801 | `YuQ9,YuHalf,QStab(48630)` | 2,721,842 | Classical.choice, Quot.sound, propext | 0 | 0 | PASS | 1290 s |
| 3 | slab04 | `gate_D_s03_06.log` | 1 | 1,481,126 | 1,422,325 | 58,801 | `YuQ9,YuHalf,QStab(54372)` | 2,003,990 | Classical.choice, Quot.sound, propext | 0 | 0 | PASS | 681 s |
| 4 | slab05 | `gate_D_s03_06.log` | 1 | 1,858,222 | 1,799,421 | 58,801 | `YuQ9,YuHalf,QStab(60244)` | 2,405,657 | Classical.choice, Quot.sound, propext | 0 | 0 | PASS | 734 s |
| 5 | slab06 | `gate_D_s03_06.log` | 1 | 2,916,306 | 2,857,505 | 58,801 | `YuQ9,YuHalf,QStab(63751)` | 3,478,067 | Classical.choice, Quot.sound, propext | 0 | 0 | PASS | 989 s |
| 6 | slab07 | `gate_D13_s07_10.log` | 1 | 6,204,746 | 6,145,945 | 58,801 | `YuQ9,YuHalf,QStab(64716)` | 6,781,452 | Classical.choice, Quot.sound, propext | 0 | 0 | PASS | 2049 s |
| 7 | slab08 | `gate_D13_s07_10.log` | 1 | 4,920,658 | 4,861,857 | 58,801 | `YuQ9,YuHalf,QStab(65539)` | 5,493,163 | Classical.choice, Quot.sound, propext | 0 | 0 | PASS | 1819 s |
| 8 | slab09 | `gate_D13_s07_10.log` | 1 | 6,654,740 | 6,595,939 | 58,801 | `YuQ9,YuHalf,QStab(68192)` | 7,245,585 | Classical.choice, Quot.sound, propext | 0 | 0 | PASS | 1864 s |
| 9 | slab10 | `gate_D13_s07_10.log` | 1 | 10,219,340 | 10,160,539 | 58,801 | `YuQ9,YuHalf,QStab(69967)` | 10,816,538 | Classical.choice, Quot.sound, propext | 0 | 0 | PASS | 2539 s |
| 10 | slab11 | `gate_DB_s11_15.log` | 1 | 20,225,575 | 20,166,774 | 58,801 | `YuQ9,YuHalf,QStab(77593)` | 20,854,494 | Classical.choice, Quot.sound, propext | 0 | 0 | not run | 4524 s |
| 11 | slab12 | `gate_D14_s12.log` | 1 | 40,979,885 | 40,921,084 | 58,801 | `YuQ9,YuHalf,QStab(99134)` | 41,650,919 | Classical.choice, Quot.sound, propext | 0 | 0 | not run | 24919 s |
| 12 | slab13, slab17 | `gate_DB_s13_17.log` (also `gate_DB_s13_17_task.log`) | 2 | 24,563,299 | 24,504,498 | 58,801 | `YuQ9,YuHalf,QStab(121468)` | 25,263,234 | Classical.choice, Quot.sound, propext | 0 | 0 | PASS | 21013 s |
| 13 | slab14 | `gate_D13_s14.log` | 1 | 15,500,445 | 15,441,644 | 58,801 | `YuQ9,YuHalf,QStab(101773)` | 16,191,309 | Classical.choice, Quot.sound, propext | 0 | 0 | PASS | - |
| 14 | slab15 | `gate_DB_s11_15.log` | 1 | 20,008,156 | 19,949,355 | 58,801 | `YuQ9,YuHalf,QStab(109110)` | 20,715,578 | Classical.choice, Quot.sound, propext | 0 | 0 | not run | 11523 s |
| 15 | slab16 | `gate_D_s16.log` | 1 | 16,016,573 | 15,957,772 | 58,801 | `YuQ9,YuHalf,QStab(108907)` | 16,733,820 | Classical.choice, Quot.sound, propext | 0 | 0 | PASS | - |
| 16 | slab18 | `gate_D13_s18.log` | 1 | 10,287,951 | 10,229,150 | 58,801 | `YuQ9,YuHalf,QStab(102702)` | 11,001,441 | Classical.choice, Quot.sound, propext | 0 | 0 | PASS | - |
| 17 | slab19 | `gate_D_s19_21.log` | 1 | 6,147,984 | 6,089,183 | 58,801 | `YuQ9,YuHalf,QStab(84997)` | 6,766,966 | Classical.choice, Quot.sound, propext | 0 | 0 | PASS | 2369 s |
| 18 | slab20 | `gate_D13_s20_21.log` | 1 | 8,936,655 | 8,877,854 | 58,801 | `YuQ9,YuHalf,QStab(102542)` | 9,653,839 | Classical.choice, Quot.sound, propext | 0 | 0 | PASS | 4999 s |
| 19 | slab21 | `gate_D_s21.log` | 1 | 4,485,258 | 4,426,457 | 58,801 | `YuQ9,YuHalf,QStab(85286)` | 5,134,308 | Classical.choice, Quot.sound, propext | 0 | 0 | PASS | 2017 s |
| 20 | slab22 | `gate_D14_s22_24.log` | 1 | 4,456,775 | 4,397,974 | 58,801 | `YuQ9,YuHalf,QStab(89265)` | 5,129,228 | Classical.choice, Quot.sound, propext | 0 | 0 | PASS | 3227 s |
| 21 | slab23 | `gate_D14_s22_24.log` | 1 | 2,926,295 | 2,867,494 | 58,801 | `YuQ9,YuHalf,QStab(76024)` | 3,525,859 | Classical.choice, Quot.sound, propext | 0 | 0 | PASS | 1550 s |
| 22 | slab24 | `gate_D14_s22_24.log` | 1 | 3,266,685 | 3,207,884 | 58,801 | `YuQ9,YuHalf,QStab(81518)` | 3,919,387 | Classical.choice, Quot.sound, propext | 0 | 0 | PASS | 1583 s |
| 23 | slab25, slab26, slab27, slab28, slab29, slab30, slab31 | `gate_D2A_s25_31.log` | 7 | 16,223,229 | 16,164,428 | 58,801 | `YuQ9,YuHalf,QStab(185342)` | 16,929,063 | Classical.choice, Quot.sound, propext | 0 | 0 | PASS | - |

Every run: status `OK` on both scopes, axioms exactly `[Classical.choice, Quot.sound, propext]`, `errors=0`,
`warnings=0`. Roots over runs 2-23: 29 slab theorems (slab03 .. slab31, each exactly once). Wherever the receipt
contains `#print axioms` output, every root `depends on axioms: [propext, Classical.choice, Quot.sound]`.

Notes:
- Runs on slabs 11, 12 and 15 used a shorter driver (only `#yuq9_gate_check` and `#yuq9_gate_modules`; same four
  imports), so their receipts have no `#check`, crosscheck or `#print axioms` lines.
- Slabs 13+17 and 25..31 were checked in two combined runs (2 and 7 roots). The per-slab drivers in `final/` check one
  slab each, so their cone sizes are smaller than the combined numbers above (see `final/EXPECTED_GATE_LINES.tsv`,
  column `exact`).
- `gate_D14_s12.log`, `gate_D_s19_21.log` and `gate_D13_s20_21.log` end with the start banner of a further slab
  (16, 20, 21) whose run is recorded in another receipt (`gate_D_s16.log`, `gate_D13_s20_21.log`, `gate_D_s21.log`).
- The recorded times are wall-clock times printed by the run scripts (not every script printed one).

## Type of each middle-slab theorem (from the receipts' `#check` lines)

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
| 11 | (not printed by that run) |
| 12 | (not printed by that run) |
| 13 | `YuQ9.Interior.SlabStrict (29 / 50) (147 / 250)` |
| 14 | `YuQ9.Interior.SlabStrict (147 / 250) (149 / 250)` |
| 15 | (not printed by that run) |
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

The receipts are copies of the original logs with host names and one storage-system name replaced by neutral
labels. Every `YUQ9_GATE` line (summary, finding and test lines) is byte-identical to the original, and line endings
are unchanged. Edits (line numbers of the receipt file; the original text is not published):

| receipt | bytes | sha256 (published copy) | edited lines | edits |
|---|---:|---|---|---|
| `gate_D13_s07_10.log` | 13546 | `dd9e4864b27fb97ec0bd6a2ab5a0c638f22e258e4f89aff0a4ea1fb8673e725b` | 1, 13, 14, 26, 27, 39, 40, 52, 53 | host name -> `host-B` |
| `gate_D13_s14.log` | 3300 | `eaab05cccfa936fcdb167d1ac5f8152196dfb010fdf0e655461d21e321c8c531` | none | none |
| `gate_D13_s18.log` | 3299 | `9dbe1a22c7116458bad285559965adde4a0232dc56be8788cad13e6905cbd13b` | none | none |
| `gate_D13_s20_21.log` | 3419 | `eb8c3b8ec88b7ceda6bd80494c418feb0763867f3ab075b3ff4623b1ceefc5e3` | 1, 13, 14 | host name -> `host-B` |
| `gate_D14_s12.log` | 3158 | `068ceb6c4c1ea409cbdc8c30d98f625b93d4ee46bbc770fddaa3444b610f34c6` | 1, 10, 11 | host name -> `host-C` |
| `gate_D14_s22_24.log` | 10170 | `d75956470e3a283e000ec41097a70aa6e158b51bcd2c2b860542938d459e3561` | 1, 13, 14, 26, 27, 39, 40 | host name -> `host-C` |
| `gate_D2A_s25_31.log` | 4690 | `cbb349e38c493e5ac5f9756ea92ee97429c7e36ec54f925a6185762600553f10` | none | none |
| `gate_DB_s11_15.log` | 6151 | `b4797483e07c8088f1796bcd2acd28693e953a0882d05a8954e2b850b063ac13` | 1, 10, 11, 20 | host name -> `host-D` |
| `gate_DB_s13_17.log` | 3584 | `934fdb3e05ab25353bce2f6a8840acc96c2286e047b45389277c7037a2a40adc` | none | none |
| `gate_DB_s13_17_task.log` | 3957 | `8161791c49d3f88624808189be1a12e08b11a9e6ad2bca4b575e85c83adae57e` | 1, 2, 3, 17 | host name -> `host-D`; host name -> `host-E`; storage-system name -> `network storage` |
| `gate_D_s03_06.log` | 13529 | `3ef64ff5154352228b1fc06f66df883875091519e2bea22bd7352dc3f6e54aad` | 1, 13, 14, 26, 27, 39, 40, 52, 53 | host name -> `host-A` |
| `gate_D_s16.log` | 3300 | `c874dd914c319cc3bfe45e8c5afa86087fc2eb0fa219534ff98d6617e93adb00` | none | none |
| `gate_D_s19_21.log` | 3418 | `6b81817e274c8cdf9cfcb52163b03e177f800f953a3196f9e1a10282482454de` | 1, 13, 14 | host name -> `host-A` |
| `gate_D_s21.log` | 3377 | `dd34954e29f2c0741de7ca3ddcf4f837442e21ec1855c984a0ccf2cbd01e0d43` | 1, 13 | host name -> `host-A` |
| `gate_NF0_backbone.log` | 4161 | `7ae335f710003629e4bcda49a909a24d927bcae94cf30f28af8829209bd4c8e8` | none | none |

Total: 44 edited lines in 9 files; the labels `host-A`, `host-B`, `host-C`, `host-D`, `host-E` stand for 5 different build machines.

