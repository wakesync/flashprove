# PREREG: Inkling 2 Mini layer 0, frozen original and held-out prompts, router membership diagnostic (fixed three-point precision ladder)

Issue #302. UTC 2026-12-07. Base: `12ad76966881b9a74424fac1844f7c3f6b1f3958`. Under `experiments/`, F = `20261121-228-inkling-layer0-fidelity` (PR #230), R = `20261202-254-inkling-router-repair` (PR #256), W = `20261202-262-inkling-router-input` (PR #267), X = `20261203-287-inkling-expert-input-q8` (PR #289). All four are read-only, including imported code.

Provenance disclosure, carried on every surface. The router under test is the #267 router (W `widened.py`: Q8 router input, 13-bit folded router weight, Q12 key, Q20 sigmoid table). PR #289 kept that router unchanged, so its 26/2,426 and 2/199 membership misses are the #267 numbers. #267 and #256 each stopped at a fixture or loader check; neither registration specified resumption, and their coordinators authorised continuations outside those registrations. This diagnostic inherits that continuation baseline. Both prompt sets have been scored before; neither is a fresh generalization test.

## Question

Is the layer-0 top-8 membership wall a property of the integer router's precision (fixable by a bounded, pre-listed widening) or of near-ties in the float64 reference that native BF16 inference does not reproduce either? Output: one GO / STOP decision for Inkling 2 Mini layer-0 routing.

## Inputs (non-expert only)

Pinned `thinkingmachines/Inkling-2-Mini@ed40e7da625f594fc9c4990f5f66be24873c22d7`, `model-00001-of-00001.safetensors`, `tokenizer.json`. Fetch by HTTP 206 range only: the 8-byte header length, the header JSON, every non-expert tensor in F `runs/manifest-tensors.json` needed by F `run.load_attn` plus `embed_norm.weight`, `mlp_norm.weight`, `mlp.gate.weight`, `mlp.gate.bias` (and the unused `mlp_sconv.weight` is skipped), the embedding rows (original: F `runs/requests.jsonl` coalesced ranges tiled exactly by F `runs/embed_rows.json` IDs, each range checked against its logged SHA-256; held-out: the 94 row ranges in R `runs/heldout-inputs-b.json`), and the tokenizer (needed only to encode the ten held-out texts of R `PREREG.md`, checked against R's ID digests). Every file is checked by exact size and SHA-256 against W `runs/inputs.json` (and F/R manifests). **No `mlp.experts.*` byte is fetched**; the acquisition receipt lists every range and must contain no range intersecting any expert tensor. Expected volume is about 83 MB (about 55 MB attention weights, 26 MB tokenizer, 2 MB embeddings and header); the issue brief's 15-30 MB estimate omitted the attention weights and tokenizer. Private directory under the system temp root, deleted before the lane exits, absence verified. At least 18 GB disk free throughout. No checkpoint bytes are published.

## Baseline reproduction (gate)

Recompute the float router exactly as W `widened.compute`: `U` from F `inkcore.layer0_mlp_input`, `mf = U*g`, `fscore = sigmoid(mf @ wr.T) + bias`, `fsel = topk_lowest(fscore, 8)`. Recompute the #267 integer router: `r = rint(256 U)` (|r| <= 8191), `wr_i = rint(2^e * rn32_gain(wr, g))` with `e = exponent_of(max|.|, 4095)`, `key = rq(r @ wr_i.T, 8 + e - 12)`, `route(key, bias, t)` with R's Q20 table. Require, on both sets, equality with W `runs/candidate-1.json` of: hashes `m_router`, `router_key`, `sel_i`, `w_i`, `bias_i`, `corrected_scores`, `table`; `float_choice_sha256`; `weight_exponents.r = 14`; `shifts.router = 10`; token counts 2,426 / 199; flips 26 / 2; and the exact mismatch position lists. The same lists must equal X `runs/candidate-1.json`. Any miss: STOP, "baseline not reproduced", no ladder. Expert hashes (`m_i`, `out_i`, reference output) are out of scope because no expert weight is read.

## Measurements

1. **Flip decomposition (all 28 baseline flips).** For each flipped token: float64 rank-8 and rank-9 experts, `gap_f64 = fscore[rank8] - fscore[rank9]` and the corresponding pre-sigmoid logit gap; the expert dropped and the expert admitted by the integer router; for each of those two experts the exact telescoping split of the logit error `key/2^12 - (U*g) @ wr.T` into (a) router-input quantization `(r/2^8 - U) . wr_i/2^e`, (b) router-weight quantization `U . (wr_i/2^e - wrp)`, (c) FP32 gain folding `U . (wrp - g*wr)`, (d) Q12 key rounding `key/2^12 - acc/2^(8+e)`; and the score error split into (e) table rounding `t[key]/2^20 - sigmoid(key/2^12)`, (f) propagated logit error `sigmoid(key/2^12) - sigmoid(L)`, (g) bias rounding. Report the differential (admitted minus dropped) of each term against `gap_f64`. The sigmoid table is R `router.table` (Q12 key in, Q20 score out), not the coarse F `SIG`. Also report the rank of each flip's `gap_f64` among all tokens of its set. Descriptive only, no bar.
2. **R0_bf16 (context, not a candidate).** `xb = bf16(U*g)` (round to nearest even), logits = `bf16(float32(xb) @ float32(wr).T)` with float32 accumulation, score = `sigmoid(logits) + bias` in float64, `topk_lowest(score, 8)`. Count tokens whose sorted set differs from `fsel`, per set, and which of the 28 baseline flips also flip under R0_bf16. This approximates a native BF16 router matmul on CPU, not any specific serving kernel.
3. **Fixed ladder, three points, evaluated in full regardless of outcome:**
   - `R1`: input Q10 (`r = rint(1024 U)`, |r| <= 32767), weight 13-bit (|wr_i| <= 4095).
   - `R2`: input Q10 (|r| <= 32767), weight 15-bit (|wr_i| <= 16383, exponent from `exponent_of(max, 16383)`).
   - `R3`: input Q12 (`r = rint(4096 U)`, |r| <= 131071), weight 15-bit.
   All rungs keep the same real input range (±32 at each width, matching #267's 8191/256), shift `k = Ein + e - 12` to the unchanged Q12 key with #256 round-half-up `rq`, the unchanged Q20 table `t`, key domain [-262144, 262144), Q20 bias, lowest-ID tie rule and sorted top 8. Before multiplying, check in Python integers `2304 * Lin * Lw + 2^(k-1) < 2^53`. A would-be input clip, a weight outside its width, or a key outside the table domain is counted as a range event (never saturated) and fails the rung; scoring of that rung's membership is then not reported as a pass.

## Gates and decision

Per rung, per set: membership flips vs `fsel` at most 24/2,426 (original) and at most 1/199 (held-out), inclusive, zero range events, accumulation bound satisfied. A rung PASSES only if both sets pass.

- **GO**: at least one of R1, R2, R3 passes, AND R0_bf16 is within both membership limits.
- **STOP (ladder)**: none of R1, R2, R3 passes.
- **STOP (reference)**: R0_bf16 exceeds either membership limit (>24/2,426 or >1/199), meaning the float64 1% membership bar is stricter than a native BF16 router itself meets on these prompts. Reported even if a rung passes; in that case the passing rung is named alongside the STOP.
If both STOP conditions hold, both are reported. No other rung, width, table or threshold is tried.

What could make this fail on an observable independent of the code under test: float64 rank-8/rank-9 near-ties (from `fscore`, computed without any integer arithmetic) smaller than the residual error of every rung; the R0_bf16 count is computed from the same float operands only.

## Runs

No warmup, seeds, exclusions or retries. One acquisition process (receipt `runs/acquisition.json`). Then five fresh sequential processes, each computing baseline reproduction, decomposition, R0_bf16 and R1-R3 on original then held-out, writing `runs/run-{1..5}.json` once (never overwritten). All five must agree exactly on every hash, count and position list (SD = 0), else STOP (nondeterminism). `runs/summary.json` collects medians/min/max/SD across processes. CPU only, six BLAS threads, Python 3.12.3, NumPy 2.3.5, tokenizers 0.22.1 (held-out encoding only). Each process capped at 9 minutes; 8 GB RSS hard stop. Pure Python/NumPy, no GPU, no spend.

## NOT claimed

No proof or verifier, no expert or output fidelity (no expert weight is read), no claim about other layers, convolution, residual, whole model, native serving kernels, speed or proof cost. Widths are layout arithmetic. Repeated processes measure determinism, not uncertainty over new prompts.
