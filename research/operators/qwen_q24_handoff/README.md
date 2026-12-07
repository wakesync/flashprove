# Q24 lookup, gain-fused RNE and packed four-byte handoff (issue #301, research only)

Registration and results: [`experiments/20261207-301-qwen-q24-handoff-relation`](../../../experiments/20261207-301-qwen-q24-handoff-relation/). CPU research harness, not a serving protocol. No existing file changes: the code includes `blocks/`, `research/operators/qwen_deltanet/product.h` and `research/operators/qwen_handoff/sha256.h` as they are on main.

## The rule

PR #294 (`experiments/20261207-291-qwen-head-fused-q24/finite.py`): word `P = RNE(2^24 sqrt(128) / (1 + exp(-z/4096)))` at address `z + 131072`, `z` in `[-131072, 131071]`; BF16 gain decoded exactly to `sig * 2^e`; `C = RNE(z P sig / 2^k)`, `k = 24 - e`; `(y, r) = divmod(C w, 4096)`; `y` as four balanced signed bytes.

## What is proved, per coordinate

- Lookup gate `(z, P, zP)`: `z` pinned to the public value, `P` pinned to the word of a public sub-table at the public address. The sub-table's SHA-256 (domain `fp-q24-subtable-v1`) is pinned in `q24_handoff.cpp` and checked at admission, outside the arithmetic proof.
- Gain gate `(zP, sig, N)` with the public signed significand.
- RNE with ties to even: `C + 2^(B-1)` ranged to `B = 56 - k` bits, its bit 0 `c0` is the parity; slacks `A = t - c0` and `D = 2^k - c0 - t` with `t = N - 2^k C + 2^(k-1)`, each ranged to `k + 1` bits.
- Floor and packing: gate `(C, w, Cw)`, `r` ranged 12 bits, digits `d_j + 128` ranged 8 bits and pinned to the public bytes, `Cw - r - 4096 sum 2^(8j) d_j = 0`.
- No-wrap: admission bounds `E` to `[105, 157]` (`k` in `[1, 53]`) and `|w| <= 2^min(7+k, 24)`, so every relation's integer magnitude is below `2^63 < p`.

## Files

- `reference.py`: independent exact (`int`/`Fraction`, 80/160-digit `Decimal` certificates) reference; `freeze` wrote `fixture.txt`, `subtable.txt`, `fixture.json`; `check` re-derives them and cross-checks PR #294 `finite.py`.
- `q24_handoff.cpp`: circuit, prover, witness-free verifier, controls. `run_registered.py`: build and the five registered processes. `same_seed_diagnostic.py`: the post-hoc, not registered, same-seed repeat.

## Not covered

Low research setting with toy coins; synthetic inputs; only the 518 sub-table rows used are certified; public addresses, not a hidden-address lookup argument; no model fidelity, M3 handoff or other heads.
