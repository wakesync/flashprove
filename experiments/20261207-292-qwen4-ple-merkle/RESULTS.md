# PASS: two independent CPU readers bind the 8-token Qwen4 PLE trace to the same 128 rows and open them against a 2^28 sparse Merkle root

Verdict **PASS** on every registered check in all five fresh processes. The arbitrary-precision flat-table reference (A) and the separately written fixed-width reader and verifier (B) gave identical 128 row IDs (8 positions x 16 heads), identical 128 synthetic row vectors and identical continuation caches for the one-shot call and for each of the seven split points. All valid openings were accepted, and every required negative control was refused. The fixture is 191,200 bytes (limit 1,048,576) and holds 262 synthetic rows. The 2^28-slot tree was never built in full. Measured, unreplicated. The logical shape is the pinned Qwen4-35B-A3B shape. The leaves and root are synthetic, not Qwen weights.

Source: `runs/summary.json` and `runs/run-1.json` through `runs/run-5.json`. Registration: `PREREG.md` (commit `e72b3f5d87f92b329dbd81fae4ea19599242e8b3`, committed alone before any code). Amendments A1 and A2 are at the end of `PREREG.md`.

## Registered items

| Item | Verdict | Evidence |
|---|---|---|
| Constants | PASS. A and B derived the same values independently: multipliers `[23703573157769, 20109073645365, 8052911324071]`, 16 primes from 10,000,019 to 10,000,339, offsets, used rows 160,003,086 and padded rows 160,003,584 = 128 x 1,250,028. B used wrapping uint64 SplitMix64 and Miller-Rabin; A used Python ints and trial division. Both match the 35 buffers in the fixture. | `run-1.json`: `checks.constants` |
| A/B agreement, 8 modes | PASS. In each mode, 128/128 row IDs, 128/128 row vectors and caches agree, and every split matches one-shot. The one-shot row-ID digest and row-byte digest are in `summary.json`. Final cache is `[13, 248319]` in every mode. After the first call, the cache is the last two raw IDs, for example `[7, 248044]` at `split_at=4`. | `run-1.json`: `checks.agreement` |
| Loader controls | PASS. B resolved 1,250,027 to (part 0, row 1,250,027) and 1,250,028 to (part 1, row 0). Bytes match A and both openings were accepted. | `summary.json`: `loader_controls` |
| Root | PASS. A's level-by-level root and its separately coded recursive root both equal the verifier-held root `e2b97300...f687` (`runs/root.json`). | `run-1.json`: `checks.root` |
| Valid openings | PASS. 8/8 valid transcripts accepted, plus all 131 fixture-carried openings of used rows. | `run-1.json`: `checks.valid_accepted` |
| Size and sparsity | PASS. Fixture 191,200 bytes, byte-identical to the committed `runs/fixture.bin` in every process. 262 populated rows, all payloads distinct. Process peak RSS (VmHWM) was 35,032 to 35,076 KiB. | `summary.json` |
| C1, wrong EOS 248046 | PASS: refused in 8/8 modes. One-shot first failure: index 3,178,620 instead of 2,302,223. | `controls.C1_wrong_eos_248046` |
| C2, trigram heads before bigram | PASS: refused in 8/8 modes. | `controls.C2_trigram_before_bigram` |
| C3, wrong part order | PASS. Parts 0 and 1 swapped: refused (root mismatch). Lexicographic shard order (`shard_0, shard_1, shard_10, ...`): refused (root mismatch). | `summary.json`: `controls.C3_info` |
| C4, stale lookback | PASS: refused at `split_at` = 1, 2, 3, 5, 6 and 7. At `split_at=4`, as predicted in the registration, the stale transcript is identical to the valid one and is accepted. Accepting it is not a false acceptance. | `controls.C4_stale_lookback` |
| C5, single-bit flip | PASS: 130/130 refused (128 one-shot rows plus 2 loader rows). | `controls.C5_single_bit_flip` |
| C6, same bytes under another index | PASS. With its own opening: 128/128 refused. With the other row's opening: 128/128 refused. | `controls.C6a`, `C6b` |
| C7, wrong root | PASS. Flipped root bit: refused. Root of a tree with one changed non-target row: refused. | `controls.C7a`, `C7b` |
| C8, range | PASS. Padding slots 160,003,086 and 160,003,583 and slots 160,003,584 and 2^28-1 past the padded table were all refused by range. Their fixture openings are genuine empty-leaf paths that would reproduce the root, so the range check alone did the refusing. 2^28 and -1 were refused as out of range. | `controls.C8_range` |
| Five fresh processes | PASS. 5/5 identical content hashes `eb5ef086...fb44`, computed excluding run number, timestamps, elapsed time and RSS. `record_sha256` in each receipt includes the run number by construction. Elapsed time: median 2.133 s, sample SD 0.067 s, range 2.001 to 2.173 s. Shared host, 2 cores, descriptive only. | `summary.json` |

## What the controls show and do not show

- C3 with lexicographic order only fails through the target rows. The two loader-control rows sit in parts 0 and 1, which keep their position under string sort, so on their own they would have passed. The swap-0/1 order is caught by those same rows. Each wrong order is refused through at least one registered path. The single-path sub-results are recorded as information (amendment A1).
- C4 at `split_at=4` cannot be detected with this trace. The first chunk ends with text EOS, and the EOS reset makes a fresh `[EOS, EOS]` context address the same rows. This is a property of the model's semantics. It is not a gap in the verifier.
- In this trace, 248046 (the generation stop) is an ordinary ID to the PLE hash. Treating it as the PLE EOS changes the addresses already at position 0, because EOS also fills the empty lookback.

## Deviations

- A1: one harness smoke process (`runs/smoke-run-0.json`) ran before the five registered runs. C3 is counted per wrong order.
- A2: the smoke run reported `ru_maxrss` of 640,484 KiB. Linux carries the forking parent's high-water mark in that field. The process's own VmHWM was 32 to 35 MiB. The harness now records VmHWM. No check, input or threshold changed, and the smoke run's checks were all true.
- `run.py` is not production code. No prover, verifier or scale file changed.

## NOT established

- PLE output values, the 16x128 concatenation into 2048, the key and value projections, the dilated convolution, or injection into the four residual streams.
- Anything about the real 41 GB table. Its rows, a real commitment root, or the one-time cost of hashing 160M rows into a tree.
- Proof size or time, or a circuit for the multiply, XOR and modulo addressing. Whether a production verifier should take the stream-reset rule exactly as written here.
- Batched or packed sequences (`seq_idx`), batch sizes above 1, or other traces. This is one fixed 8-ID trace and its 8 call patterns.
- Independent replication. The five processes share code and inputs and test determinism only.

A PASS licenses only a real-row follow-up and a circuit cost study.
