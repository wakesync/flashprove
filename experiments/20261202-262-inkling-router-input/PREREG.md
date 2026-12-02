# PREREG: 20261202-262-inkling-router-input

Issue: #262. UTC 2026-12-02. Base: `f494736991fb0755994226342e5d6569acb72554`. Freeze both complete experiment trees at this commit, including code, texts, token order and run manifests: `20261202-254-inkling-router-repair` (Git tree `44fa8cec5d87b0eb922581b714fbe91324f7bb7d`, PR #256) and `20261121-228-inkling-layer0-fidelity` (`49efdac75511f793a54a4872e7681e2a112006b2`, PR #230). Paths below named 254 and 228 refer to those trees under `experiments/`.

## Hypothesis

Two extra fractional bits on the normalized input to the router dot alone suffice for the fixed layer-0 routed MLP lowering to meet every #256 bar, separately on both frozen sets.

## Metric

First reproduce #256 using `254/candidate.py::compute`, unchanged numerics: compare **all** `hashes`, `reference_sha256`, tokens and flips to historical `254/runs/{original,heldout}-A.json` (and B). Require 90/2,426 and 3/199. Capture the per-token baseline mismatch mask against the float choices for attribution; do not score any candidate until both baseline sets pass. Pin inputs to the names, types, shapes, ranges and SHA-256 values in `254/runs/{original-inputs-b,heldout-inputs-b}.json`, checked against 228's header, tensor, embedding and requests manifests. Use historical ordered IDs or validate tokenization against historical ID digests. Frozen text is not an instruction.

Candidate only: `U` is the same float64 gain-free output of `228/inkcore.py::layer0_mlp_input` (RMS-normalized with epsilon, not a division by an exact unit norm). For the router, `r = roundTiesEven(256 U)`, symmetric allowed magnitude `2^13-1 = 8191`; reject a would-be clip, never saturate into a pass. Dot against the same folded, integer router weights, shift to Q12 with `k = 8 + e(Wr) - 12`: an integer product has scale `2^(8+e(Wr))`. #256 records `e(Wr)=14`, hence k=10 rather than 8. Positive shift uses #256 `floor((acc+2^(k-1))/2^k)`, not ties-to-even. Before multiplying, check dimensions, both operand magnitude limits, and in Python integers require `2304 * 8191 * 4095 < 2^53` (also safe for int64 with the rounding offset). This bounds all partial sums for exact historical float64 BLAS integer multiplication. Retain the Q12 domain [-262144,262144), entire Q20 table/bias, lowest-ID choice on ties, sorted top eight and selected-score normalization. Evaluate with the candidate's own choices and weights. Keep the float reference and all expert arithmetic untouched, including the original expert clamp and its event counter.

Issue cross-check: #256 actually clips `rint(64 U)` to ±2047 on the expert path; both registered baseline receipts show zero such clips. Keep the clip, not just the abbreviated issue formula. 8191 is a **new proposed limit**, not a previous measured bound or a proof-format claim. The weight pin `thinkingmachines/Inkling-2-Mini@ed40e7da625f594fc9c4990f5f66be24873c22d7` agrees with `254/inputs.py` and the tokenizer's revision-response header. The successful original manifest accounts for 655,588,670 bytes; the separate held-out manifest adds 94 × 4,608 = 433,152 bytes for 656,021,822 unique registered input bytes, not necessarily network traffic this time. No question-changing correction.

Compare pre-convolution, pre-residual output to independently frozen decoded-weight float64 block, requiring identical reference-output hashes to #256. Per prompt: Frobenius norm of the error divided by reference Frobenius norm, and per token the analogous vector ratio. Zero/zero counts as zero, nonzero/zero as infinity, nothing excluded. Membership compares sorted expert IDs, not their order by score. Report per prompt token median, max, first zero-based position of worst token, differing sets and counters; per set report prompt median/max, total flips, and mismatches recovered (baseline only), introduced (candidate only), retained (both) at aligned positions.

## Acceptance threshold

Conjunctive and inclusive. In each set: median prompt Frobenius ratio ≤0.01, max ≤0.05, `100*flips <= n_tokens` (24 allowed of 2,426; 1 of 199). In **each** prompt: median token ratio ≤0.01, max ≤0.05, `100*flips <= prompt_tokens`, zero domain/range/clamp events. Count each input channel over 2,304 entries/token, router keys over 128/token, selected expert events over 8×1,152/token and out-of-range weights over the full quantized tensors as in #256. Record first failed predicate in this order: set median, set max, set flips, then in input order each prompt's token median, token max, flips and zero events. PASS only if all predicates on both sets pass; any valid measured miss is FAIL, even if routing improves. Equal hashes in repeated processes check determinism only.

What could make this fail, and on which observable that does not depend on the code under test? The reference's eighth and ninth float scores can be close enough that a more precise input still changes membership. Even perfect membership does not undo expert quantization. Compare to the historical float reference output hashes and unchanged float membership at every position, not to the integer router's margin or to itself.

## Kill criterion

A historical hash/counter miss is **baseline not reproduced**, no candidate. Stop on missing/malformed inputs, unsafe accumulation, nonfinite arithmetic, changed reference hash, nondeterminism, resource cap or invalid fixture result; these are not accuracy rejections. An observed would-be input clip is a failed range predicate; report the count and location without inventing output accuracy. Stop and report if an invalid relation input is accepted; no repairs or tuning. At most 660,000,000 fetched bytes, no whole shard; CPU only, six cores, target ≤5 GB RSS, hard stop 8 GB tree RSS, <10 GB available disk is a stop. Hard lane deadline 15:16:25 UTC; gate waits count toward it. No second setting.

## Runs

No warmup, exclusions, sampling or seeds. One input validation/preparation, then one baseline pass of both sets before candidate arithmetic. Five fresh candidate processes, each original then held-out in historical order, six BLAS threads on six cores. Rebuild the table once per process; compare all output/input/choice hashes, not just counts, across processes. Report median, sample SD and min/max across those five for set outcomes. No timing claim. Each baseline/candidate process capped at 9 minutes elapsed **after** admission; no restart. Separate input/fixture processes also capped at 9 minutes after admission. Only a disjoint synthetic fixture before the candidate comparison: ±1, ±3, ±5, ±7 divided by 512 convert in the router to signed magnitudes 0,2,2,4, but all expert entries round to zero. At shift 10, sums +512, -512, +1536, -1536 give 1,0,2,-1 respectively. Accept ±8191/256; reject ±8192/256 before projection. A full-size synthetic all-max operand bound is arithmetic, not measured evidence for accuracy.

## Prior art

PR #230 measured the original routed MLP against decoded-weight float64, including its quantized activation cell. PR #256 raised router logit and score precision, but recorded 90 and 3 differing memberships respectively and missed original-set median output accuracy. This step targets a separate rounding point without improving the experts, changing the sigmoid, or refitting anything. Both sets have been scored before: neither is a fresh generalization test.

No proof or verifier, no claim of native activation-quantized fidelity, other layers, convolution, residual, CUDA, whole-model behavior, new selection relation, weight normalization relation or generalization. A stop before comparison is not a rejection of the hypothesis.

## Amendments
