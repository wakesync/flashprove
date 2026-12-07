# STOP (structural) under the registered rule; all three widened routers clear both membership limits: Inkling 2 Mini layer 0, frozen original and held-out prompts, router membership diagnostic, #267/#256 continuation baseline

**Verdict: STOP (structural), by the fixed precedence in `PREREG.md`.** The BF16 context arm R0_bf16 (BF16 operands, BF16-rounded router logit) disagrees with the float64 top-eight reference on **77/2,426** original tokens (24 allowed) and **7/199** held-out tokens (1 allowed). That is about three times the fixed router's 26/2,426 and 2/199. So the float64 1% membership bar, as registered, is stricter than an emulated BF16 router can meet. A native-runtime reference is needed before the bar means anything for a native port.

**At the same time, the precision ladder clears.** R1 (Q10 input, 13-bit weight) gives 17/2,426 and 1/199. R2 (Q10, 15-bit) gives 7/2,426 and 0/199. R3 (Q12, 15-bit) gives 3/2,426 and 1/199. All three have zero input-clip, weight-range and key-domain events, and their exact accumulators stay below 2^53. Under the registered rule these do not turn the verdict into GO, because the structural STOP takes precedence. The wall against the float64 bar is router precision, and two extra input bits remove it. Whether that bar is the right target is the open question.

Measured, unreplicated. Five deterministic processes, SD = 0.

## Inherited baseline (disclosure)

The fixed router is the router from W (`experiments/20261202-262-inkling-router-input`, PR #267), carried unchanged into PR #289: Q8 input, 13-bit folded weight (exponent 14), Q12 key (shift 10), R's Q20 sigmoid table and Q20 bias. It sits on the #267/#256 continuation baseline. #267 stopped at an erroneous expert midpoint expectation and #256 at an ambiguous embed/unembed loader match. Neither registration specified resumption, and the coordinator authorised both continuations outside those registrations. Every comparison here is against that baseline. This experiment has no amendments or continuations.

## Step 1: baseline reproduction: PASS

This step was router-only, with no expert tensors read. Both sets matched W `runs/candidate-1.json` exactly:
- hashes `m_router`, `router_key`, `sel_i`, `w_i`, `bias_i`, `corrected_scores`, `table`;
- float choice hash;
- router exponent 14 and shift 10;
- flip counts **26/2,426** and **2/199**;
- every mismatch position (original 760 ... 2421; held-out 52 and 102; full lists in `runs/run-1.json`, `sets.*.baseline.positions`).

The 13-bit exponent depends only on `max|fold(wr, g)|`, so dropping the experts does not change it.

## Step 2: where the 28 flips come from

The table shows the router-logit error against float64 `(U*g)@wr.T`. The decomposition closes to 1e-9.

| Component (logit units) | original RMS | original max abs | held-out RMS | held-out max abs |
|---|---:|---:|---:|---:|
| gain fold (F32 rounding of wr·g) | 2.9e-16 | 1.8e-15 | 3.4e-16 | 2.7e-15 |
| 13-bit weight quantization | 8.35e-4 | 3.58e-3 | 8.39e-4 | 3.49e-3 |
| Q8 input quantization | 1.17e-3 | 5.58e-3 | 1.16e-3 | 4.83e-3 |
| Q12 key requantization | 7.06e-5 | 1.22e-4 | 7.05e-5 | 1.22e-4 |
| total | 1.44e-3 | 6.62e-3 | 1.43e-3 | 5.72e-3 |

- **Sigmoid table** (Q12 input on [-64, 64), Q20 output): max error 4.77e-7. **Bias rounding** to Q20: max error 4.67e-7. Both are negligible next to the logit error.
- **Final corrected-score error**: max 1.47e-3 (original) and 9.5e-4 (held-out).
- **Ranking**: input quantization > weight quantization >> key requantization >> table and bias.
- **Flip margins**: the float64 eighth-minus-ninth score gap on the 26 original flips ranges from 5.7e-6 to 6.4e-4 (median 9.8e-5). On the two held-out flips it is 1.06e-7 (h06 token 3) and 1.35e-5 (h03 token 21).
- **Near-ties across all tokens**: 312/2,426 original tokens have a float64 gap below 1e-3, and 37 have a gap below 1e-4. On the held-out set the counts are 27/199 and 2.
- **Per-flip detail** is in `runs/run-1.json` under `sets.*.flips`: swapped expert IDs, integer gap, per-expert component errors and table error.

Per-prompt flip counts for the baseline:
- original: p05 2, p06 2, p07 1, p09 1, p10 20;
- held-out: h03 1, h06 1.

## BF16 context (not candidates)

| Arm | original flips (≤24) | held-out flips (≤1) | logit RMS vs float64 | overlap with baseline flips |
|---|---:|---:|---:|---:|
| R0_bf16: bf16(bf16(U*g) @ wr.T) | **77** | **7** | 4.31e-3 / 5.05e-3 | 9 / 2 |
| R0_bf16_acc: same, logit not rounded | 10 | 0 | 7.27e-4 / 7.42e-4 | 5 / 0 |

- **Where the BF16 disagreements fall.** R0_bf16 spreads its disagreements over 9 of 10 original prompts (p02 alone has 8, against 0 for the fixed router) and over 5 of 10 held-out prompts.
- **What drives R0_bf16.** Most of its error comes from rounding the 128 router logits to BF16 (about 8 significant bits). When the logits keep full precision, membership disagreement drops to 10 and 0, inside both limits. Whether the native runtime rounds router logits to BF16 before the sigmoid is not known from these files. The rule registered R0_bf16 as the structural trigger, and its result decides the verdict.

## Step 3: fixed ladder

| Config | input Q / max bits | weight bits (exp) | shift | accumulator bits incl. offset | original flips | held-out flips | events | clears |
|---|---|---|---:|---:|---:|---:|---:|---|
| baseline (W) | Q8 / 14 (limit) | 13 (14) | 10 | 38 (W static bound) | 26 | 2 | 0 | no |
| R1 | Q10 / 16 | 13 (14) | 12 | 39 | 17 | 1 | 0 | yes |
| R2 | Q10 / 16 | 15 (16) | 14 | 41 | 7 | 0 | 0 | yes |
| R3 | Q12 / 18 | 15 (16) | 16 | 43 | 3 | 1 | 0 | yes |

- **Transitions against the 26 original baseline flips** (recovered / introduced / retained): R1 14/5/12, R2 24/5/2, R3 25/2/1.
- **Held-out transitions:** R1 1/0/1, R2 2/0/0, R3 1/0/1. R3's held-out flip is h06 token 3, where the float64 gap is 1.06e-7. That is below the resolution of a Q20 sigmoid score, so no fixed-point router at this table width separates it reliably.
- **R1 meets the held-out limit with no margin** (1 allowed, 1 observed). R2 has the most margin on both sets.
- **Accumulator bits for R1 to R3** come from the measured maximum operands; the baseline row uses W's static limit.
- **Bounds.** The accumulator bound `2304·max|r|·max|w| + 2^(k-1)` is at most 2.72e12 < 2^53 for every point, so the float64-BLAS integer matmul is exact.
- **Not proof cost.** The widths in the table are layout arithmetic, not a measured proof cost.

## Registered checks

- **PASS: inputs.** `runs/acquisition.json` records 434 pinned 206 requests, 82,711,862 bytes in total:
  - both header ranges and the tokenizer;
  - 20 non-expert layer-0 tensors, each matching the F manifest and W SHA-256;
  - 317 original embedding rows, fetched one per request and packed to the F digest;
  - 94 held-out rows, each matching the R digest, packed to the W held-out digest.

  **Zero expert bytes were requested.** The private cache was read-only during scoring and deleted after the five runs.
- **First acquisition attempt stopped at its own fixed budget.** `runs/acquisition-attempt-1.json`: the 80 MB budget did not cover the tokenizer (26.2 MB) plus the attention tensors (53.7 MB). The attempt fetched nothing from the expert tensors. Its partial cache was deleted. The budget was raised to 100 MB before any scoring code ran, and acquisition was rerun from scratch. This is a deviation in acquisition plumbing only: it changes no registered metric or rule.
- **PASS: determinism.** `runs/run-1.json` to `runs/run-5.json` come from five fresh sequential processes. Their receipt bodies, excluding timestamps, are byte-identical (sha256 `676b9f43...`). `runs/summary.json` gives n=5, SD=0 for every count. These are deterministic repeats, not independent samples.

## Provenance timeline (deviation disclosure)

Times are UTC, from `git log` and the `utc_start`/`utc_end` fields of the receipts.

- `bc78a922` (10:18:20): `PREREG.md` registered.
- `runs/acquisition-attempt-1.json` (10:19:56 to 10:20:00): stopped at its 80 MB byte budget. `runs/acquisition.json` (10:20:09 to 10:20:31): rerun from scratch at a 100 MB budget, finished before any scoring. This budget increase is the only change to the acquisition plumbing and changes no registered metric or rule.
- `794901f8` (10:22:47): `acquire.py`, `diag.py`, `summary.py`. Runs 1 to 5 span 10:22:47 to 10:24:52 (run 5: 10:24:28 to 10:24:52).
- `7203f70c` (10:24:36): a duplicate lane in the same worktree committed a rewritten `PREREG.md`. This landed **during run 5**, after runs 1 to 4 had finished, not after all five runs. It touched only `PREREG.md`, which `diag.py` does not read, and `diag.py` never changed.
- `1f82fef2` (10:27:04): receipts and this file; the duplicate lane's rewritten `acquire.py` was swept into this commit, after acquisition had already completed at 10:20:31. No receipt was produced by it.
- `0596488f` (10:28:28): restores `PREREG.md` and `acquire.py` byte-identically to `bc78a922` and `794901f8`. `git diff bc78a922 HEAD -- PREREG.md` and `git diff 794901f8 HEAD -- acquire.py diag.py summary.py` are empty.

## NOT established

- **No GO.** The registered rule returns STOP (structural). The ladder points clearing the float64 bar is reported, not acted on.
- **R0_bf16 is an emulation**, not a native kernel. Accumulation order, fused sigmoid and whether logits are rounded may differ in the publisher runtime. Without a native-runtime reference, "BF16 disagrees 77 times" means disagreement with this float64 interpretation of transformers PR 51050, not with the model as served.
- **Narrow scope.** Only layer 0 and only the frozen 2,625 tokens. No expert output, token-error or Frobenius metric was recomputed (routing-only). No other layers, prompts, independent replication, proof, verifier, measured cost, GPU or integrated port.
