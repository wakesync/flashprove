# RESULTS: 20261129-214-fold-constants

Issue #214 (CPU part). Base `cdf78449d390a1f62dc77d28c5cf6cb8c0bb1b02`. Runs at code commit `92e1dc1b1609a92d35c594b72ffb8cd79af6bae9`. CPU only, no weights, no GPU, no CUDA file changed or compiled.

## In plain words

The two numbers that fold a norm's gains into the next matrix were typed into `weight_sums` as literals that are right only for width 5,120 and head size 128. Both programs (`weight_sums.py` and `bin/weight_sums`) now compute them with `fold_constants(width, head)`. For widths from 4,096 to 16,383 the function gives the constant the documents state, sqrt(d) / 64; for other widths it uses a rule chosen in this PR, which no document on main states (see "The answer to the issue's first question"). The function gives exactly the old literals at (5,120, 128), and every sums file of the existing test suite is byte-for-byte the same as before. At Qwen's shape (5,120, 256) the norm constant stays 0x3F8F1BBD and the query constant becomes 0x3D8F1BBD. The shapes the programs accept did not change, and the GPU side still uses the literals and refuses every other shape.

## Verdicts (PREREG "Acceptance threshold")

| item | verdict | evidence |
|---|---|---|
| P1 Python and C++ `fold_constants(5120, 128)` = (0x3F8F1BBD, 0x3DCA62C2) | PASS | `weight_sums/tests/fold_constants_test.py` (step `fold-constants.py`), the C++ `static_assert` in `weight_sums/weight_sums.cpp` and `test_fold_constants` in `weight_sums/tests/unit_test.cpp` (step `unit`); `runs/run_tests.head.txt` |
| P2 independent computation agrees, (5,120, 128) and (5,120, 256) | PASS | `values.json` from `independent_values.py`: mpmath at 256 bits and exact integer square roots agree with each other and with both programs |
| P3 sums files byte-identical, base vs head, both programs; no step lost | PASS | `runs/compare.json`: 19 of 19 comparisons byte-identical to the base and to the expected file of oracle.py / make_model; `runs/run_tests.base.txt` 26 of 26 steps passed, `runs/run_tests.head.txt` 27 of 27 (the base's 26 plus `fold-constants.py`), 0 skipped |
| P4 new unit tests pass | PASS | `fold_constants_test.py`: 0 failed checks (23 shapes against an independent Fraction bisection, plus 6 refused arguments); `unit_test`: 0 of 20,066,032 checks failed (includes 7 `fold_constants` shapes) |

The registered negative result (the rule does not reproduce the literals, or a byte moves at (5,120, 128)) did not occur.

## The answer to the issue's first question

What the documents state: `docs/model.md`, section 11.3, gives the two constants as RN32(sqrt(d)/64) and, for the query matrix, RN32(sqrt(d)/64/sqrt(dh)), and says they are right for d = 5,120 and dh = 128 only. `scales/README.md` line 542 gives the conversion's constant as sqrt(d) / 64 too. Its lines 594 to 600 define t and c = sqrt(d / 4^t) = sqrt(d) / 2^t for the exponents of the fit's norm sites, not as the conversion's constant, and say that sqrt(d) / 64 cancels c only where t = 6.

sqrt(d) / 64 equals c exactly when t = 6, that is for 4,096 <= d < 16,384. So `sqrt(d) / 64` is the t = 6 case of c, and at every width in that range, Qwen's 5,120 included, `fold_constants` returns what the documents state.

For t != 6 the function uses c_0 = RN32(c) and c_q = RN32(c / sqrt(dh)) with c = sqrt(d) / 2^t, each one rounding of the exact real. That is a choice made in this PR, argued in PREREG ("The rule, quoted from main"). `docs/model.md` section 11.3 does not state it, no document on main does, and it is not tested against the scales of `scales/`. For those widths the function does not return RN32(sqrt(d) / 64). The review's example (PR comment 7249850873): at d = 2,048 and dh = 64 the function gives 0x3FB504F3 for c_0 (c = sqrt(2), pinned in `weight_sums/tests/unit_test.cpp`), while sqrt(2,048) / 64 is half of that and rounds to 0x3F3504F3. Which of the two is right for a width outside 4,096 to 16,383 is open. No such width is admitted by any gate. The tests of this PR check the arithmetic of the formula (two programs and a second exact computation of the same formula give the same words); they do not test the choice of c.

## Values (from `values.json`)

| d | dh | t | c_0 word | c_q word | c_q exact, 40 digits |
|---|---|---|---|---|---|
| 5,120 | 128 | 6 | 0x3F8F1BBD | 0x3DCA62C2 | 0.09882117688026185412496542326352245417874 |
| 5,120 | 256 | 6 | 0x3F8F1BBD | 0x3D8F1BBD | 0.06987712429686842801278667714785238235752 |

At dh = 256, c / sqrt(dh) = c / 16, a power of two, so c_q is c_0 with the exponent lowered by 4 (0x3F8F1BBD - 4 * 2^23 = 0x3D8F1BBD), as the PREREG predicted before any computation.

## Commands (from the repository root)

- `python3 weight_sums/tests/fold_constants_test.py` (needs numpy and gguf 0.19.0)
- `weight_sums/tests/run_tests.sh` (builds `bin/weight_sums`, runs `unit`, `fold-constants.py` and every older step)
- `python3 experiments/20261129-214-fold-constants/independent_values.py --check` (needs mpmath; compares with `values.json`, writes nothing)
- `python3 experiments/20261129-214-fold-constants/compare_base_head.py <checkout at the base> <checkout at the head> <new folder> <new json> [<make_model>]`, each checkout with its own `bin/weight_sums` built by `weight_sums/build.sh`; `make_model` from `cd prover && OUT=<dir> ./build.sh make_model`

## Open item: the CUDA side (NOT made, NOT compiled)

This host has no GPU, so none of this was edited or built. What a GPU lane would need to change for the prover to fold Qwen's query weights by the rule:

1. `prover/weights_commitment/fold_weights.cuh` lines 174 to 188 (comment, `struct Reads`, `reads(const std::string &kind)`): give `reads` the shape, `inline Reads reads(const std::string &kind, uint32_t d, uint32_t dh)`, and replace the literal `0x3DCA62C2u` (attn_q) by `fold_constants(d, dh).query` and each `0x3F8F1BBDu` (attn_k, attn_v, the seven ffn kinds, output) by `fold_constants(d, dh).norm`, where `fold_constants` / `rn32_sqrt_word` are the host functions of `weight_sums/weight_sums.cpp` (they use `unsigned __int128`, which nvcc accepts in host code; to be checked). The comment at lines 174 and 175 changes accordingly. Moving them into a small shared header (for example `common/fold_constants.h`) that both `weight_sums.cpp` and `fold_weights.cuh` include would keep one copy; this PR did not do that, so that no file the CUDA build includes changes.
2. Callers of `reads()` pass the file's shape: `prover/hash_commitment/hf_commit_weights.cuh` line 283 (`::fold::reads(kind)`, `source.file.embedding_length`, `source.file.key_length`) and `prover/weights_blocks/gguf_source.cuh` line 120 (`fold::reads(kind(stream, layer))`, `file_.embedding_length`, `file_.key_length`).
3. Shape gates: `prover/weights_commitment/fold_source.cuh` line 136 (`if (file.embedding_length != 5120 || file.key_length != 128)`) and `prover/weights_blocks/gguf_source.cuh` line 29 (same test). The issue asks for "positive whole shape that matches the policy": replace with `embedding_length >= 1 && embedding_length < 2^32 && key_length >= 1 && key_length < 2^32` AND the shape equal to the parameter file's (`gguf_source.cuh` lines 30 to 32 already compare with `shape.d`, `shape.dh`). This lifts an admission gate, so it is a separate decision; this PR does not take it.
4. The same literals also sit in `prover/tests/weights_blocks/make_model.cpp` line 504 (`C`, `C_Q`), which writes the suite's synthetic model at (5,120, 128), and in `integrations/vllm/integer_model/integer_model/block_weights.py` lines 306 and 307 (`_C0`, `_C0_QUERY`). At (5,120, 128) they are right; a model of another shape needs them computed too.
5. The gates in `weight_sums.py` (`model_layers`, `select`) and `weight_sums.cpp` (`plan()`, lines with `kWidth` and `kHeadDimension`) also stay at (5,120, 128) in this PR, so `weight_sums` and the prover keep refusing the same shapes. When the gates open, the per-shape constants must come from `fold_constants(width, head)` at run time instead of `NORM_CONSTANT` / `kNormConstant` for (5,120, 128), and the matrix-width and norm-length checks must use the file's width.

## What is NOT established

- No Qwen commit was made and no Qwen weight was read; no sums file was written for any shape other than (5,120, 128).
- No admission gate was opened: `weight_sums.py`, `bin/weight_sums` and the prover still accept only width 5,120 and head size 128.
- No GPU build, no CUDA change; the prover still uses its literals.
- Partial rotary and the dh = 256 no-wrap barrier are untouched, as is every other Qwen admission condition of `docs/qwen-port.md`.
- Whether c = sqrt(d) / 2^t (rather than sqrt(d) / 64) is right for the integer norm's other constants and the shifts of `scales/` at widths outside 4,096 to 16,383 is not tested here; at Qwen's width t = 6 and the two agree.
- The words at shapes other than (5,120, 128) and (5,120, 256) are checked only between three computations written in this PR (the Python function, the C++ twin, an independent Fraction bisection), not against any external source.
- Not checked: the public fork the issue names; nothing was read or copied from it.

## Deviations

None from the registered thresholds. Implementation choices are listed in PREREG Amendment A1, committed before the runs.

## Changed after review (PREREG Amendment A2, 2026-11-29; text only)

A review of head 111b104d (PR comment 7249850873) found that this file and the code comments presented c = sqrt(d) / 2^t as a rule stated by `scales/README.md` and `docs/model.md` section 11.3. They state sqrt(d) / 64. Reworded for that reason: one sentence of "In plain words" and the section "The answer to the issue's first question" here, the `fold_constants` docstring in `weight_sums/weight_sums.py`, the matching comment in `weight_sums/weight_sums.cpp`, one passage of `weight_sums/README.md` and the ledger row's summary. No code line, test, run file, verdict, count or threshold changed, no run was repeated, and nothing was built for this step.
