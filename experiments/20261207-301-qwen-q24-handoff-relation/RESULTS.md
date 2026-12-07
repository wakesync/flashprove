STOP (registered rule, proof size varies with the coin seed): the synthetic Qwen3.8-27B layer-0 head-0 shaped Q24 lookup, RNE and packed four-byte handoff relation verified on all 512 + 14 coordinates in 5 of 5 fresh processes and rejected all 13 registered controls in each, but the registered STOP fired because proof bytes differed across the five seeds. [Summary](runs/summary.json) · [run 1](runs/run-1.json) · [build](runs/build.json) · [registration](PREREG.md) · [diagnostic, not registered](diagnostic/same-seed.json).

**Why STOP.** The PREREG listed "nondeterminism of relation counts/proof bytes across runs" as STOP, while also fixing a different toy-coin seed (1..5) per run. Proof bytes depend on the coins: the 512-coordinate proof was 1,602,304 to 1,602,624 bytes and the boundary proof 42,176 to 42,720 bytes across seeds 1..5. Columns and relations were identical in every run. The rule as written fired, so the verdict is STOP, not PASS. The wording was a registration error: it should have compared same-seed repeats. A disclosed, not-registered diagnostic re-ran seed 1 twice in fresh processes: every receipt field except timing and memory, including both proof sizes (1,602,400 and 42,720 bytes), was identical to registered run 1. That indicates seed dependence, not process nondeterminism. It does not change the verdict. A continuation (re-registering the rule as same-seed byte identity) is a coordinator decision.

**Everything else held, in every run.**

| | F512 (4 tokens x 128 channels) | Boundary (14 rows) |
|---|---:|---:|
| Honest proofs verified | 5/5 | 5/5 |
| Product-oracle columns | 73,958 (18,489.5 per token, 144.4 per coordinate) | 1,931 |
| Affine relations | 147,404 | 3,848 |
| Padded table length | 2^17 = 131,072 | 2^11 = 2,048 |
| Proof bytes (seed 1; range over seeds) | 1,602,400 (1,602,304 to 1,602,624) | 42,720 (42,176 to 42,720) |
| Prove s, median (min/max) | 1.631 (1.608/1.683) | 0.0225 (0.0218/0.0266) |
| Verify s, median (min/max) | 0.383 (0.368/0.411) | 0.0277 (0.0264/0.0332) |

Peak `VmHWM` 266,968 to 266,972 KiB per process; whole process 5.26 to 5.41 s on one pinned core; compile 29.8 s, 0 warnings (g++ 13.3.0, `-std=c++17 -O2`). Before proving, the C++ `__int128` outputs equalled the Python reference on all 526 coordinates in every run; the reference itself matched PR #294 `finite.py` word for word on all 518 sub-table addresses (80- and 160-digit certificates agreed at each).

**Controls (each 5/5 rejected).** Complete hostile proofs (every product gate true, locally true linear targets), with the count of violated verifier relations: N1 wrong word `P + 1` (1), N2 odd coefficient `C - 1` at the positive odd-floor tie `(1, 0x4b00, 1)` (1), N3 truncation `y = 0, r = -6` on the PR #294 hand vector (1), N4b altered `b0` digit with matching public byte (1), N5 digit `d0 + 256, d1 - 1` (raw bytes unchanged) (3), N6b output computed with two channels' gains exchanged (2). Statement-level: N4a one output byte changed under the honest proof, N6a two channels' gain bits exchanged, N1c sub-table word changed (digest pin refuses), one flipped proof byte, a truncated proof, and admission of `z = -131073` and `z = 131072` (both refused, never clipped).

**What the relation proves.** Per coordinate: a lookup gate pinning `P` to the sub-table word at the public address `z + 131072`; the exact product `N = z P sig`; `C = RNE(N / 2^k)` with ties to even, via two ranged slack cells using the parity bit of `C`; `C w = 4096 y + r`, `0 <= r < 4096`, and `y` as four balanced digits in `[-128, 127]` pinned to the public bytes, with no leftover high digit. Registered no-wrap bounds: `|N| < 2^53`, `|2^k C| < 2^55`, slack `< 2^54`, `|C w| < 2^62`, all below the Goldilocks modulus. Observed maxima: `z` 18 bits, `P` 28, `N` 53 (the signed domain edge `z = 131071`, `|sig| = 255`), `C` 33, `y` 21 bits.

**Not established.** Research harness at a low research setting (target 10 bits, toy coins), not production soundness. Synthetic fixture with exact BF16 decoding, not stock Qwen activations or weights; no model fidelity. Only the 518 sub-table rows used are certified, not all 262,144. The lookup is at public addresses with the sub-table pinned by SHA-256 outside the arithmetic proof, not a hidden-address lookup argument. No M3 handoff, other heads or layers, performance or cost comparison. Measured, unreplicated.
