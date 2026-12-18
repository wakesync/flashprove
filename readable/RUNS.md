# Runs

These runs, on the listed keys and on proofs made with them, aren't part of check.sh. Each ran once, unless said. The keys' files and the proofs aren't included. Digests are given by their first digits; pins were compared whole (emit reads none).

Programs (SHA-256), by Lean's clang, from C files equal to those of the checked build: conform f425d944, conforms d831565d, emit 99631e47, lower 06704923, klv 106367c5, klo b78af4f9. They wrote the listed files of all 61 keys and their twins, once, called by a script that isn't included, with pins from the list. The calls on proofs below ran on these files, and conforms and conform check said yes again on all keys and twins, and 37 of the controls below, on fastest and bf16, were refused again. All else is of builds ahead of small mends (../lean/RUNS.md; not included), whose files differ in the marks alone (plans also in two sums): gcc's builds of two close states wrote these and the labels, and one by clang (emit 6818b3cd, klv f705b6bd) wrote them again, equal, for 23 keys and made the other calls, those on proofs too.

- kept, plan: what emit and lower write, as ../run/lean.sums and ../proved/programs.sums list it (for length keys the file own, which klv splits off); cost: minutes and GiB of emit (on crowded machines up to 150 and 200). Only the yes of emit or conforms shows that a key's circuits pass, so that the fast verifier is the listed one. All calls printed one digest for each number of a file (163 numbers, 206 calls, and the same by the 61 above). Twins (pin, kept, plan): fastest's eight sets 0e2ac1fa, 6f0e4f03, 8971b938; paired bf16's six 741afe9d, 23216f59, 488b1f61; bf16-16K-128K 741afe9d, 41f9c286, a0b7b5e2; the alone pair c008a211, 2564f2e7, 79067976; hidden 2c33a195, 1e2f86b1, 4c757648; hidden-8K 8fef1547, 23fda90f, 8afdab5f; hidden-128K d8e70290, 8f7a63d8, 90139601; hidden-bf16's two dec9411e, 12990a77, ff6284ca.
- conform check and conforms (8 to 236 minutes, 12 to 92 GiB) said yes on all keys, in one call for the key and another for the twin beside it. A call with a twin's file doesn't compare the key's batch or safeguard programs, nor in integer classes a circuit's law. A yes counts only beside the validity check of the same files (../lean/RUNS.md; for twins extra-check equality, which ran beside all keys but long bf16's four first ones). check doesn't test the circuits' files; at bf16-16K-128K it ran on choices joined by hand (README.md), and under V's keys said no on the folder as it is. The set's totals are the keys of bf16-16K-128K-totals.
- honest: calls of klv, klo and six builds of fv on these files, with full batches of the GPU prover, by hand (packed keys past 1K with one request a slot, classes on both models), served homes and twins' proofs. klv and klo answered as on keep's files, and fv as they.
- changed: calls, none accepted, with one flipped bit of a proof, other safeguard bits, another request's opening or another key's batch. Most probably fall at a hash. check.py's calls aren't counted (../proved/README.md). For false proofs see ../spec/LIMITS.md.

| Set | Key | Pin | kept | plan | Cost | honest | changed |
|-|-|-|-|-|-|-|-|
| fastest | - | 0d9a65c4fcd65f8b | e62304055dbeefd3 | 0e65772edc5d246c | 14, 22 | 111 | 454 |
| fastest-8K | to1K | bf5a49466af752ba | eb1a9a3a9427cb41 | 634b471e0a4d2c9f | 15, 22 | 81 | 206 |
| fastest-8K | to2K | 4ea01436217f69fc | 13d49cdbf2b8041c | 34467e797787c064 | 15, 30 | 61 | 187 |
| fastest-8K | to4K | aa8b5dc7e409d7d3 | ab4867f1d7bda6a7 | 3f8708e61e4ed3a5 | 15, 25 | 61 | 187 |
| fastest-8K | to8K | 3123298b9bc7eacb | 42a10faeed7162b1 | 0309ef016284cb97 | 20, 40 | 61 | 187 |
| fastest-256K | to16K | 82927b99d844b837 | 84e90dc2a0faea2d | ee7f459c90ce89f9 | 22, 34 | 57 | 183 |
| fastest-256K | to32K | 21b4b3df5071b851 | 8672532e0a1dc049 | 131eb3b8918f189b | 27, 36 | 54 | 180 |
| fastest-256K | to64K | 103281395f330883 | 4f9513f316f13f4c | e1a2c2e396773883 | 30, 43 | 54 | 181 |
| fastest-256K | to128K | 55d9f24c07a4203e | 711fd25085cd92e1 | 2f34a5dcd5ba8766 | 34, 63 | 44 | 175 |
| fastest-256K | to256K | 4a3ba4fb0f6e23a6 | 7aadca5ef0a2946f | cc0b97dbc82f7804 | 49, 98 | 44 | 175 |
| fastest-quiet | - | 2a1348a462fa9222 | 82d1d058ee806371 | 8823643add18949a | 18, 26 | 66 | 320 |
| fastest-packed | - | 518b7be98b6b1247 | 6c6784f50384b978 | 781f8ce21fc32dec | 19, 27 | 64 | 198 |
| fastest-8K-packed | to1K | 24b43833699fcc5e | 7e2dc5f948bfba26 | e96875e56d7f9089 | 19, 30 | 54 | 180 |
| fastest-8K-packed | to2K | 01794602d9b713f2 | 77a4afa96bc1a287 | 49fb8cdc5c72c2cb | 24, 31 | 54 | 180 |
| fastest-8K-packed | to4K | a44a60acfbe195db | 5725619598a0a3b6 | b282d21cbd0f13b0 | 19, 30 | 54 | 180 |
| fastest-8K-packed | to8K | 9513404ba41f284c | 52446b3b7b3d58b8 | 283e356a9e250820 | 28, 38 | 54 | 180 |
| fastest-classifier | - | f30140fd62cbe190 | 0e41f8f3821093bf | fd6bf6a1e2aa23f3 | 17, 32 | 66 | 320 |
| fastest-8K-classifier | to1K | aab91bd5708d59ec | 13251c9a01049eb3 | 953fa922e3618339 | 17, 28 | 54 | 180 |
| fastest-8K-classifier | to2K | 68b050ea222911cb | ec76b07ae83bf554 | e6091a68c53818b5 | 18, 31 | 54 | 180 |
| fastest-8K-classifier | to4K | e79fd7fe1c1317b1 | c8f92530c677c288 | b9ad79c8cafbe743 | 18, 31 | 54 | 180 |
| fastest-8K-classifier | to8K | e7eff304db1aa681 | 6306d3baa58b5aec | e716608b6c2a4672 | 22, 32 | 54 | 180 |
| bf16 | - | 4a3c8b41dbd3b7b1 | ebd2f6259139da05 | c92b044fc96eb8ea | 38, 66 | 104 | 431 |
| bf16-8K | to1K | 11aa0e339542acf6 | c71dda6244653c65 | 88aa844b22e062b3 | 35, 66 | 61 | 185 |
| bf16-8K | to2K | 7c510605644ae096 | 4b2dc273962dc7e8 | b8f8ee58b163ac62 | 36, 67 | 57 | 182 |
| bf16-8K | to4K | a3a4913fd47b25ef | a9db5581756c89aa | 96d04faf0ec86b17 | 36, 66 | 57 | 182 |
| bf16-8K | to8K | 8abbc5786ba9ee2a | 83790ca800827f3a | b7f851b877da5d81 | 36, 66 | 57 | 182 |
| bf16-alone | - | 5343084e1039dde5 | 03a23362a69bc17b | 60a98d2898177b76 | 36, 55 | 104 | 432 |
| bf16-packed | - | 5a6e3e02e49425aa | 17c1fbafb953e077 | 252c376034bc7c14 | 41, 66 | 52 | 173 |
| bf16-16K-128K | bf16-16K | d33ba9532fb42387 | 213fc4954082ba51 | 12f2898b352a8a91 | 41, 67 | 71 | 326 |
| bf16-16K-128K | bf16-16K-total | 4b8ed9d63f85c382 | 6890bcd78e240912 | d87e3e07d1d78a8a | 46, 68 | 68 | 323 |
| bf16-16K-128K | bf16-32K | c25d0d974a5ee5b1 | 2ebc2f10d70721b4 | 8c4a987304b3c99d | 41, 67 | 68 | 323 |
| bf16-16K-128K | bf16-32K-total | 7c9430cfe2f4a2bb | 952811dbdf40f3a9 | 656b2e0d94bd7eb7 | 44, 67 | 68 | 323 |
| bf16-16K-128K | bf16-64K | c4cdadf025fdcece | bdd665e9e187c753 | f491cbf6e2e4fd23 | 42, 67 | 62 | 324 |
| bf16-16K-128K | bf16-64K-total | 6bb631a5f8efc5d8 | fde91dd3c5ea8cfc | c022139b03aaa545 | 46, 68 | 62 | 324 |
| bf16-16K-128K | bf16-128K | 0cbbf5d65659d0f2 | 09198143e2928fee | 4cc94e52e0fe768e | 41, 67 | 58 | 318 |
| bf16-16K-128K | bf16-128K-total | 80a15f31a53b1442 | 7a633ff812455a98 | 0bcfff99e3f29386 | 51, 69 | 58 | 318 |
| bf16-8K-alone | to1K | 64d15dfce91d7fd4 | 544da51fc05aa1da | 9358ad8a614d2584 | 25, 50 | 55 | 180 |
| bf16-8K-alone | to2K | 42936cdb9afadb1a | 05acb83741e96b79 | 164a74d3ff60151a | 24, 47 | 54 | 180 |
| bf16-8K-alone | to4K | abf04025feb42bfa | ba5ac5441e302ffa | c364a2cd5ada896b | 24, 53 | 54 | 180 |
| bf16-8K-alone | to8K | 6d8a70fea760f63a | d10c03310259991d | 7f806f00110c8834 | 25, 55 | 54 | 180 |
| bf16-8K-packed | to1K | c220aa0d9d3cf942 | 66fd98d379a4eb75 | da6b6db498f29c81 | 40, 66 | 53 | 177 |
| bf16-8K-packed | to2K | db0b1e5f899b7e40 | 0665e46fbdc734dc | 685b1c063b82f4af | 41, 66 | 52 | 177 |
| bf16-8K-packed | to4K | 245b25545db05880 | e2a31a17fe0e87ec | 5ca2b906994747e7 | 38, 66 | 52 | 177 |
| bf16-8K-packed | to8K | db0c93c21b42c241 | 17bbd8f6731238ad | 2a9c916eedddbcd1 | 40, 66 | 52 | 177 |
| bf16-classifier | - | 318170e31368bbf1 | 99d8ff49ddc06b0b | df11e53802d02feb | 41, 66 | 94 | 357 |
| bf16-4K-classifier | to1K | 050b6f07ef83c64c | c1c6eee62e3d1c3c | 9de819f5a87fd882 | 36, 66 | 52 | 177 |
| bf16-4K-classifier | to2K | c4a756dc0cd3c7df | 9723fd5d51e923b3 | 60f8751af33feeba | 35, 66 | 52 | 177 |
| bf16-4K-classifier | to4K | de441880ecdd3e2c | 8aae5dd5eb80e1a6 | d0dbf4003c728a52 | 36, 66 | 52 | 177 |
| hidden | - | 38ddf3e91ade9a2d | df5bd7da641736aa | 2eaf3d9355eaef91 | 72, 115 | 116 | 460 |
| hidden-8K | to1K | fbefd07312f3fd67 | 10efa3c4a3da5509 | b26b4c2c1e49366b | 81, 120 | 119 | 461 |
| hidden-8K | to4K | 121a44e1b08b0914 | ff630a298d6cfb8e | 57f41d58ddc8646b | 78, 157 | 73 | 274 |
| hidden-8K | to8K | d3fe1460b8436d86 | dfe5ba6bb49f2f97 | 27c52bc44a86446d | 92, 146 | 73 | 274 |
| hidden-128K | to16K | f543661a61354b3e | 41fc60b59932c386 | f258805a4f6e8ff0 | 72, 126 | 100 | 455 |
| hidden-128K | to32K | b29b18fb870b85ba | 4e3d947948de05e7 | 50203431edeefd2a | 66, 151 | 63 | 271 |
| hidden-128K | to64K | 8922db6ed6a65577 | cd21fcb2beb9c2c5 | 415100ae46243910 | 67, 170 | 63 | 273 |
| hidden-128K | to128K | 7a625a3fdde79ab4 | 9871d1a1adf3b7c4 | 0de3732f554f3fdb | 91, 172 | 58 | 266 |
| hidden-bf16 | - | cfe6db1ba072318c | 4081b2d1e1bbf022 | 6846620e8d35b06e | 41, 45 | 101 | 457 |
| hidden-bf16-8K | to1K | 057e6ecce5f9b2c8 | 7c517bae98f5b88c | c7828e262c14e7c4 | 45, 49 | 57 | 199 |
| hidden-bf16-8K | to2K | 49a4afb884e1059b | 9eed7d5f72699bf9 | 59149b066b427506 | 44, 51 | 63 | 199 |
| hidden-bf16-8K | to4K | 43ebf8bb40ad71b9 | 9409c95a138b239c | c23c2a851615a9a8 | 43, 41 | 100 | 383 |
| hidden-bf16-8K | to8K | 4e5c9f935766ff4b | b6642d56e463f5f0 | 4cfb22aebe12bdc5 | 44, 52 | 63 | 199 |

**Further.** With calls on commit proofs, links and sides, klv and klo made 890 honest calls with 8,767 requests, 19 served homes among them, as on keep's files, and took none of 1,067 changed ones (fewer kinds than on keep's; about 50 without an answer). Links passed at 13 sets, with a batch behind them at 10; none ran at the four packed sets, fastest-256K, -8K-classifier, bf16-8K, -4K-classifier and -8K-alone. klv took about the same time on emit's files as on kept ones. Controls on honest files, mostly a set's first key: conforms said no to a changed end of a label (17 of 17), a flipped bit of a circuit under its own pin (7 of 7), another key's files or swapped ones (20 of 20; other keys fall at the circuit, ahead of the comparison); emit to a changed circuit or index record (8 of 8; it tests no ends); conform to more work or a changed choice (88 of 88, four of them moved runs of a class's words); a program that isn't included to a changed term, text, number, setting or layout (53 of 53; the term falls at the circuit's law, and in five families at its compilation; yes without a change in these). Seven fell because the text didn't expand. Of 15 calls with one changed line of advised operands eight said no, one yes (a number on an empty line), and six were ended after 30 minutes. Eleven starts were ended by hand for memory, order or machines and run again, three machines were lost with their running calls, which ran again, and four calls were worded wrongly at first.

**Digests of classes.** kld whole, on the texts in ../examples, printed the page's digest for all 11 classes, and klv keep that of its class on each of the 61 keys.

**check.sh in parts.** The parts stand on two states of this folder (sums 314500f5 and 1250f910), the last call ran check.sh e2536845. Ten starts were lost with their machines and eleven ended by us, ten to move them, none for a failure; processes were paused for memory, and one replay was killed for it and run again (its build's log is lost). Builds took about 1,000 thread-hours, replays by estimate 700. Two rounds on earlier sources were dropped. In the first all parts passed, but a trial of the last call failed: two files under the runs made the same name, since mended. The second was ended early for an edit in ../lean. In trials with stand-ins for the runs it refused a page without a build, one with an earlier form of a theorem, and a pinned row without its file; in V tools/Back.lean refused two controls and shown.py three slips. On these sources Doors named four planted ways in, Again a theorem with a false premise, and in the first round an earlier script refused a changed compiled file of a part. No control met Back's later test or the tests on imports and opaque names.

## V's keys

These runs had earlier texts, programs, labels and circuits (../HISTORY.md), and claim nothing here. conform, conforms and emit said yes on all 61 keys (conform in long bf16 on joined choices). Thousands of honest calls answered as the listed klv did, and over 10,000 changed ones were all refused, most probably at a hash; no lying prover ran on emit's files; at packed keys past 1K a slot had one request, and seven sets had no link. An earlier klv took 1.3 to 8 times as long on emit's files in short and hidden bf16, once 19 times. A program for controls, now gone, said no to 133 of 133 keys with one changed label, setting, layout, choice, work, text or term. Of 17 calls with one changed line of advised operands eight said no, two that change no step yes, and seven were ended without an answer. A batch read each of the classes' 902 forms of labels, and a batch or a commit proof each of their 21,542 runs of words. check.sh passed in parts alone, and nanoda in 709 passes; a form without the integer classes passed from nothing in one call; of three single calls on all sets two were ended early, and one had passed all but its replay when this was written.
