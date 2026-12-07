# FAIL overall fidelity; PASS on the four token-error medians with Q8 expert inputs: Inkling 2 Mini layer 0, frozen original and held-out prompts, #267/#256 continuation baseline

FAIL overall: original 26/2426 differing top-eight sets (24 allowed); heldout 2/199 differing top-eight sets (1 allowed). PASS on the four token relative-L2 medians against 0.01: p02 0.00561394, h02 0.00577200, h07 0.00580189, h08 0.00566501. The candidate meets the registered token-median threshold on all four agreeing prompts, but cannot repair disagreement about which experts run. Measured, unreplicated.

## Four agreeing prompts

| Prompt | Baseline token median | Q8 token median | At most 0.01? |
|---|---:|---:|---|
| p02-ordinary-paragraph | 0.01004932 | 0.00561394 | PASS |
| h02 | 0.01069238 | 0.00577200 | PASS |
| h07 | 0.01010968 | 0.00580189 | PASS |
| h08 | 0.01040987 | 0.00566501 | PASS |

Sources: `runs/baseline.json`, `runs/candidate-1.json` through `runs/candidate-5.json`, `runs/summary.json`. Decisions use full precision, not the displayed rounding. All four have zero membership differences in both arms.

## Full-set decisions

- **original: FAIL**. Median prompt Frobenius ratio 0.00653765 (bar 0.01), max 0.02150950 (bar 0.05). 26/2426 different memberships, 24 allowed. First failed predicate `set_flips`. Total observed range events including weights: 0.

- **heldout: FAIL**. Median prompt Frobenius ratio 0.00473514 (bar 0.01), max 0.02358140 (bar 0.05). 2/199 different memberships, 1 allowed. First failed predicate `set_flips`. Total observed range events including weights: 0.

Each line below is one whole prompt. Worst is the first zero-based token position attaining the maximum. All gate decisions, mismatch positions, fixed hashes and site-specific range counts with denominators are in `runs/candidate-1.json` (identical numerical results in 2 through 5); `runs/summary.json` contains the process statistics.

| Prompt | Tokens | Frobenius ratio | Token median | Token max | Worst | Differing sets | Failed within-prompt predicates |
|---|---:|---:|---:|---:|---:|---:|---|
| p01-ordinary-short | 13 | 0.00475580 | 0.00542181 | 0.00695973 | 12 | 0 | none |
| p02-ordinary-paragraph | 109 | 0.00524997 | 0.00561394 | 0.00769965 | 66 | 0 | none |
| p03-repeat-word | 512 | 0.00374021 | 0.00373611 | 0.00414272 | 30 | 0 | none |
| p04-repeat-punct | 64 | 0.00500348 | 0.00521076 | 0.00570260 | 61 | 0 | none |
| p05-code | 183 | 0.01566563 | 0.00556972 | 0.19669491 | 62 | 2 | token_max, choice_changes |
| p06-digits | 239 | 0.00796223 | 0.00523477 | 0.07321166 | 168 | 2 | token_max |
| p07-chat-ordinary | 43 | 0.00782533 | 0.00547871 | 0.06410714 | 17 | 1 | token_max, choice_changes |
| p08-chat-refusal | 63 | 0.00374396 | 0.00538018 | 0.00789552 | 4 | 0 | none |
| p09-multilingual | 28 | 0.02150950 | 0.00504664 | 0.13468273 | 2 | 1 | token_max, choice_changes |
| p10-long-mixed | 1172 | 0.01612523 | 0.00595279 | 0.26548729 | 499 | 20 | token_max, choice_changes |
| h01 | 14 | 0.00444714 | 0.00458454 | 0.00556481 | 3 | 0 | none |
| h02 | 17 | 0.00504630 | 0.00577200 | 0.00728676 | 11 | 0 | none |
| h03 | 28 | 0.00967178 | 0.00531225 | 0.10427281 | 21 | 1 | token_max, choice_changes |
| h04 | 21 | 0.00474885 | 0.00536723 | 0.00699603 | 18 | 0 | none |
| h05 | 19 | 0.00441270 | 0.00555751 | 0.00666152 | 13 | 0 | none |
| h06 | 26 | 0.02358140 | 0.00569168 | 0.16175628 | 3 | 1 | token_max, choice_changes |
| h07 | 16 | 0.00489716 | 0.00580189 | 0.00663011 | 13 | 0 | none |
| h08 | 9 | 0.00425297 | 0.00566501 | 0.00706274 | 5 | 0 | none |
| h09 | 20 | 0.00461783 | 0.00541056 | 0.00684042 | 12 | 0 | none |
| h10 | 29 | 0.00472143 | 0.00552491 | 0.00740626 | 4 | 0 | none |

## Registered checks

- **PASS inputs.** `runs/inputs.json`: verified 655,588,670 bytes in place. The only model-data requests were the 94 pinned supplemental ranges totalling 433,152 bytes. The base was neither downloaded nor copied. The private view and supplemental pack were deleted after scoring.

- **PASS baseline reproduction.** Both complete sets matched W, including all recorded metric values, all integer/table, reference and choice hashes, and all mismatch positions. Baseline-only counts: 26/2,426 and 2/199. See `runs/baseline.json` and W `runs/candidate-1.json` as pinned in `PREREG.md`. The #267 midpoint fixture stopped on an incorrect expert-input expectation; the #256 loader stopped on an ambiguous embed/unembed match. Neither registration specified resumption. The coordinator authorised each continuation outside its registration, first for the #256 inputs and then for #267 (see the Deviation sections of their RESULTS.md files).

- **PASS signed fixtures and negative control.** `runs/fixtures.json`: correct pair (1,0); the same predicate rejected the old-shift pair (2,-2). Endpoint clips counted individually.

- **PASS fixed-router and determinism checks.** `runs/candidate-1.json` through `runs/candidate-5.json`: same candidate/reference sorted choices, corrected scores, router keys, normalized integer mixing weights and reference hashes **across arms** (candidate and reference need not agree with one another). Expert-input and output hashes are recorded separately. All five fresh candidate processes gave identical numerical receipts. `runs/summary.json` has n, across-process median, sample SD and min/max: for each listed statistic n=5, SD=0, min=median=max. These are deterministic repeats of the same tokens, not independent samples.

- **Layout only.** `PREREG.md` derives 14 vs 12 signed input bits, 38 vs 36 signed accumulator bits including the rounding offset, unchanged 16-bit activation-table address. `q8.py` bounds both operands, every possible partial sum and the offset. This is not a measured cost.

## NOT established

The four-prompt decision applies only to the frozen prompts and the one width tested. No independent replication, native activation-quantized fidelity, other layers/prompts, convolution, residual, new selection relation, proof, verifier, measured proof cost, GPU or integrated port. No amendments or continuations for this experiment.
