# PREREG: Inkling 2 Mini layer 0, frozen original and held-out prompts, router membership diagnostic against the #267/#256 continuation baseline

Issue #302. UTC 2026-12-07. Base: `12ad76966881b9a74424fac1844f7c3f6b1f3958` (main after #289). Under `experiments/`, F = `20261121-228-inkling-layer0-fidelity`, R = `20261202-254-inkling-router-repair`, W = `20261202-262-inkling-router-input`, X = `20261203-287-inkling-expert-input-q8`. All four are read-only, including imported code. This file is committed alone, before any code is written or any byte is fetched.

## Inherited baseline (disclosure)

The fixed router under study is W's candidate router (Q8 router input, 13-bit folded router weight, Q12 key, R's Q20 sigmoid table, Q20 bias), carried unchanged into X. Its membership disagreements against the float64 reference are 26/2,426 (original) and 2/199 (held-out), mismatch positions in W `runs/candidate-1.json`. It sits on the #267/#256 continuation baseline: #267 stopped at an erroneous expert midpoint expectation and #256 at an ambiguous embed/unembed loader match. Neither registration specified resumption; the coordinator authorised both continuations outside those registrations. Every number below is relative to that baseline.

## Question

Is the remaining layer-0 wall (top-eight membership, limits 24/2,426 and 1/199) a router-precision problem that a bounded widening fixes, or is the float64 membership bar structurally mismatched to native BF16 routing? Hard GO / STOP.

## Scope and inputs

Only router membership. No expert weights are read: never request `mlp.experts.w13*` or `mlp.experts.w2*` byte ranges. Router membership needs only the layer-0 MLP input `U` (embeddings, embed norm, layer-0 attention, short convolutions, attention-residual query), `mlp_norm.weight` (g), `mlp.gate.weight` (wr, 128 x 2304 BF16) and `mlp.gate.bias` (128 F32). The W router exponent depends only on `max|fold(wr,g)|`, so it is computable without experts.

Model bytes come from stock `thinkingmachines/Inkling-2-Mini@ed40e7da625f594fc9c4990f5f66be24873c22d7`, `model-00001-of-00001.safetensors`, plus `tokenizer.json`, as exact HTTP 206 ranges whose offsets come from the pinned header and whose SHA-256 must equal F `runs/manifest-tensors.json` / W `runs/inputs.json` per tensor, F `runs/embed_rows.json` for the packed original rows (fetched per row, concatenated, one digest), and R `runs/heldout-inputs-b.json` per held-out row (94 rows) plus W's packed held-out digest. Any mismatch, non-206 response or wrong Content-Range stops. Private cache on the root volume only, deleted before exit; free space must stay at least 18 GB. NumPy 2.3.5, tokenizers 0.22.1, no torch/transformers, no model code executed. CPU only.

## Step 1: baseline reproduction (stop gate)

Recompute U with F `inkcore.layer0_mlp_input`, the float router (`sigmoid((U*g)@wr.T)+bias`, F `topk_lowest`) and W's integer router (W `widened.router_input`, `project`, R `route`, R `table`, R `candidate.convert`, F `run.rn32_gain`, F `exponent_of`). Must match W `runs/candidate-1.json` exactly for both sets: hashes `m_router`, `router_key`, `sel_i`, `w_i`, `bias_i`, `corrected_scores`, `table`, `float_choice_sha256`, flip counts 26 and 2, and every mismatch position. Any difference: STOP before step 2, no ladder.

## Step 2: decomposition (descriptive, all 2,625 tokens, detail for the 28 flips)

For each flipped token: float64 eighth-minus-ninth score gap `gap_f64`, the integer gap, the swapped expert IDs, and the logit error `key/2^12 - (U*g)@wr.T` on the swapped experts split exactly into
(f) gain-fold rounding `U@fold.T - (U*g)@wr.T`, (w) weight quantization `U@(wr_i/2^e - fold).T`, (a) input quantization `(r/2^8 - U)@(wr_i/2^e).T`, (s) key requantization `key/2^12 - r@wr_i.T/2^(8+e)`; plus sigmoid table error `t[key]/2^20 - sigmoid(key/2^12)` and bias rounding `bias_i/2^20 - bias`. Pooled per-component RMS over all logits per set. Table input is Q12 over [-64, 64), output Q20 (R `router.py`), not Q16.

## Step 3: fixed three-point ladder (not a sweep)

Table t, bias rounding, key format Q12, key domain [-262144, 262144) and top-k rule unchanged. Weight exponent e chosen by F `exponent_of(max|fold|, L)`; shift k = q_in + e - 12.

- R1: router input Q10, |r| <= 32767 (16-bit signed); weight 13-bit (L = 4095).
- R2: router input Q10, |r| <= 32767; weight 15-bit (L = 16383).
- R3: router input Q12, |r| <= 131071 (18-bit signed); weight 15-bit (L = 16383).

Each counts input clip events, weight range events, key-domain events and checks `2304*max|r|*max|w| + 2^(k-1) < 2^53` before the exact float64-BLAS integer matmul. A config clears iff original flips <= 24 AND held-out flips <= 1 AND all event counts are 0 AND the bound holds. Event counts are reported, never silently clamped (a clip is computed with saturation and counted).

Context, not candidates: R0_bf16 = `top8(sigmoid(bf16(bf16(U*g) @ wr.T)) + bias)` with float64 accumulation of BF16 operands and round-to-nearest-even to BF16 on the logit; R0_bf16_acc = the same without the final logit rounding. Their membership differences from the float64 reference are reported per set.

## Decision rule (fixed)

- STOP (structural): R0_bf16 itself exceeds either limit (> 24/2,426 or > 1/199): native BF16 routing disagrees with the float64 bar at least as often as allowed, so the membership bar cannot be met against a native runtime without a native-runtime reference. Takes precedence.
- GO: otherwise, at least one of R1, R2, R3 clears both limits with zero events and the bound.
- STOP (precision): otherwise (R3 still misses).

Positions recovered/introduced/retained against the baseline mismatch set are reported for each ladder point.

## Determinism and receipts

Five fresh sequential processes over the same cache; all hashes and counts must be identical (SD = 0). Receipts `runs/acquisition.json`, `runs/run-{1..5}.json`, `runs/summary.json`. These are repeats of a deterministic computation, not independent samples.

## What could make this misleading

Flips depend on near-ties; a config that passes these 2,625 tokens may not pass others. The float64 reference is F's interpretation of transformers PR 51050, not the publisher runtime; R0_bf16 is an emulation, not a native kernel (accumulation order and fused kernels may differ). No widths here are measured proof cost. One layer, frozen prompts only.
