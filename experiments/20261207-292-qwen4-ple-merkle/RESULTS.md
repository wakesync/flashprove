# PASS: two independent CPU readers bind the 8-token Qwen4 PLE trace to the same 128 rows and open them against a 2^28 sparse Merkle root

Verdict **PASS** on every registered check in all five fresh processes on the A3 full gate. The arbitrary-precision flat-table reference (A) and the separately written fixed-width reader and verifier (B) gave identical 128 row IDs (8 positions x 16 heads), identical 128 synthetic row vectors and identical continuation caches for the one-shot call and for each of the seven split points. All valid transcripts were accepted. Each one included the exact two loader-boundary rows. Every required negative control was refused. The fixture is 191,200 bytes (limit 1,048,576) and holds 262 synthetic rows. The 2^28-slot tree was never built in full. Measured, unreplicated. The logical shape is the pinned Qwen4-35B-A3B shape. The leaves and root are synthetic, not Qwen weights.

Source: `runs/a3-summary.json` and `runs/a3-run-1.json` through `runs/a3-run-5.json` (commit `fef6dd4bb9ce95556420ae5ec4b51b51a5a5e4fd`). Registration: `PREREG.md` (commit `e72b3f5d87f92b329dbd81fae4ea19599242e8b3`, committed alone before any code). Amendments A1, A2 and A3 are at the end of `PREREG.md`. A3 (commit `63f656dda49edcb7042f4db9145884a01f69e744`) was made after an independent review. It hardens the gate so that both loader-boundary rows are required with exact identities, and it corrects the A2 account (see Deviations). The pre-A3 receipts `runs/run-1..5.json`, `runs/summary.json` (commit `308810191c442eff61e2728eb7c4b772d3f899f2`) and `runs/smoke-run-0.json` are kept unchanged.

## Registered items

| Item | Verdict | Evidence |
|---|---|---|
| Constants | PASS. A and B derived the same values independently: multipliers `[23703573157769, 20109073645365, 8052911324071]`, 16 primes from 10,000,019 to 10,000,339, offsets, used rows 160,003,086 and padded rows 160,003,584 = 128 x 1,250,028. B used wrapping uint64 SplitMix64 and Miller-Rabin; A used Python ints and trial division. Both match the 35 buffers in the fixture. | `a3-run-1.json`: `checks.constants` |
| A/B agreement, 8 modes | PASS. In each mode, 128/128 row IDs, 128/128 row vectors and caches agree, and every split matches one-shot. The one-shot row-ID digest and row-byte digest are in `a3-summary.json`. Final cache is `[13, 248319]` in every mode. After the first call, the cache is the last two raw IDs, for example `[7, 248044]` at `split_at=4`. | `a3-run-1.json`: `checks.agreement` |
| Loader controls | PASS. B resolved 1,250,027 to (part 0, row 1,250,027) and 1,250,028 to (part 1, row 0). Bytes match A and both openings were accepted. Under A3 the full gate also requires exactly these two rows, in this order, in every transcript (see C9). | `a3-summary.json`: `loader_controls` |
| Root | PASS. A's level-by-level root and its separately coded recursive root both equal the verifier-held root `e2b97300...f687` (`runs/root.json`). | `a3-run-1.json`: `checks.root` |
| Valid transcripts | PASS. 8/8 valid transcripts were accepted by the full gate, each with the exact loader section. All 131 fixture-carried openings of used rows were also accepted. | `a3-run-1.json`: `checks.valid_accepted` |
| Size and sparsity | PASS. Fixture 191,200 bytes, byte-identical to the committed `runs/fixture.bin` in every process. 262 populated rows, all payloads distinct. Process peak RSS (VmHWM) was 35,312 to 35,364 KiB, limit 524,288 KiB. | `a3-summary.json` |
| C1, wrong EOS 248046 | PASS: refused in 8/8 modes. One-shot first failure: index 3,178,620 instead of 2,302,223. | `controls.C1_wrong_eos_248046` |
| C2, trigram heads before bigram | PASS: refused in 8/8 modes. | `controls.C2_trigram_before_bigram` |
| C3, wrong part order | PASS. The registered unit (one-shot transcript plus both loader rows, all read through the wrong order) is refused by the full gate for both orders. Parts 0 and 1 swapped: refused (root mismatch). Lexicographic shard order (`shard_0, shard_1, shard_10, ...`): refused (root mismatch). | `controls.C3a`, `C3b` |
| C4, stale lookback | PASS: refused at `split_at` = 1, 2, 3, 5, 6 and 7. At `split_at=4`, as predicted in the registration, the stale transcript is identical to the valid one and is accepted. Accepting it is not a false acceptance. | `controls.C4_stale_lookback` |
| C5, single-bit flip | PASS: 130/130 refused (128 one-shot rows plus 2 loader rows). | `controls.C5_single_bit_flip` |
| C6, same bytes under another index | PASS. With its own opening: 128/128 refused. With the other row's opening: 128/128 refused. | `controls.C6a`, `C6b` |
| C7, wrong root | PASS. Flipped root bit: refused. Root of a tree with one changed non-target row: refused. | `controls.C7a`, `C7b` |
| C8, range | PASS. Padding slots 160,003,086 and 160,003,583 and slots 160,003,584 and 2^28-1 past the padded table were all refused by range. Their fixture openings are genuine empty-leaf paths that would reproduce the root, so the range check alone did the refusing. 2^28 and -1 were refused as out of range. | `controls.C8_range` |
| C9, loader-boundary identity (A3) | PASS: 15/15 refused. The 15 cases are: section missing, empty section, each boundary row omitted, each row duplicated, the two rows reordered, an extra third row, another valid index substituted in slot 0 (last used row) and in slot 1 (a one-shot target), both with and without a forged (part, row) label, each row given the other slot's label, and a non-integer index. Every substitute row has a valid opening against the held root. The pre-A3 gate refused 1/15 (only the non-integer index). The honest section is accepted. | `controls.C9_loader_identity` |
| Five fresh processes | PASS. 5/5 identical content hashes `dc8d7a25...564c`, computed excluding run number, timestamps, elapsed time and RSS. `record_sha256` in each receipt includes the run number by construction. Elapsed time: median 2.355 s, sample SD 0.064 s, range 2.266 to 2.422 s. Shared host, 2 cores, descriptive only. | `a3-summary.json` |

## What the controls show and do not show

- C9 is what the review found missing before A3. The pre-A3 gate checked each loader entry it was given against that entry's own index. A transcript could drop a boundary row or put another authenticated row in its place, and that section would still pass. Under A3 that is refused. The 128 target entries per mode were already bound to B's computed indices before A3. That part of the pre-A3 result is unchanged.
- C3 partial checks are diagnostics only (`diagnostics` in each A3 receipt), not gate paths and not counted. With lexicographic order, only the target section fails: 126 of 128 targets move. The two loader rows sit in parts 0 and 1, which keep their position under string sort, so the loader section alone passes. With parts 0 and 1 swapped, both sections fail on their own (2 targets and both loader rows move).
- C4 at `split_at=4` cannot be detected with this trace. The first chunk ends with text EOS, and the EOS reset makes a fresh `[EOS, EOS]` context address the same rows. This is a property of the model's semantics. It is not a gap in the verifier.
- In this trace, 248046 (the generation stop) is an ordinary ID to the PLE hash. Treating it as the PLE EOS changes the addresses already at position 0, because EOS also fills the empty lookback.

## Deviations

- A1: one harness smoke process (`runs/smoke-run-0.json`) ran before the five pre-A3 registered runs. C3 is counted per wrong order.
- A2, corrected account (A3). The preserved smoke receipt recorded `ru_maxrss` = 640,484 KiB with `rss_under_512mib` = false, and still emitted `verdict` = "PASS". That is because the verdict at that commit did not include the RSS check. A2 made two changes: it switched the RSS measurement to `VmHWM` from `/proc/self/status`, and it made the verdict enforce the 512 MiB check. Pre-exec `ru_maxrss` contamination from the forking parent is plausible. An independent fork/exec probe in review showed it can happen. But the smoke process's own `VmHWM` was never measured. The "32 MiB" in A2 came from a separate probe process. The threshold never moved. The mathematical checks in the smoke run were all true. The smoke receipt is kept as written.
- A3: the full gate now requires the exact loader-boundary section. Partial C3 checks moved to diagnostics. Control C9 was added. The A3 runs were written to new files, and the pre-A3 receipts were kept. Before the A3 commit, one development process and one five-process set were run on the A3 code. All passed, with the same content hash as the counted runs. Their receipts were deleted, and the counted runs were made after the commit.
- `run.py` is not production code. No prover, verifier or scale file changed.

## NOT established

- PLE output values, the 16x128 concatenation into 2048, the key and value projections, the dilated convolution, or injection into the four residual streams.
- Anything about the real 41 GB table. Its rows, a real commitment root, or the one-time cost of hashing 160M rows into a tree.
- Proof size or time, or a circuit for the multiply, XOR and modulo addressing. Whether a production verifier should take the stream-reset rule exactly as written here.
- Whether a production loader should pin more than these two boundary rows (for example every part boundary). A3 pins the two rows that were registered.
- Batched or packed sequences (`seq_idx`), batch sizes above 1, or other traces. This is one fixed 8-ID trace and its 8 call patterns.
- Independent replication. The five processes share code and inputs and test determinism only.

A PASS licenses only a real-row follow-up and a circuit cost study.
