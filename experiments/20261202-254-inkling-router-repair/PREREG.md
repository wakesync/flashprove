# PREREG: 20261202-254-inkling-router-repair

Issue #254, CPU only. Base `ac66e434d1fb1bbf4e8ea60bbffce3483f5592a1`. Registration time is the time of this commit. No weight or tokenizer bytes have been read for this step.

## Hypothesis

Changing only the router logit, sigmoid and selection-bias grids will suffice for the layer-0 routed MLP to pass **both** sets, using its own selected experts and its own normalized weights.

## Inputs fixed before code

Baseline directory `experiments/20261121-228-inkling-layer0-fidelity/` (hereafter 228). Reference = exactly its local float64 `run.py` and `inkcore.py` interpretation of transformers PR 51050 at `6173a2f6`, not the publisher runtime. Use its arithmetic for BF16, NVFP4, float attention through norm, expert conversions/tables, shifts and weighted output before post-MLP convolution and residual. Use stock `thinkingmachines/Inkling-2-Mini@ed40e7da625f594fc9c4990f5f66be24873c22d7` and tokenizer SHA-256 `7f332727f9a3f093dd452a39cc978e6757627e5dad1b0673aa4e75174f236dd6`. No other Hub model is used or named by issue #254. We use 228's local implementation as the reference; we make no new claim about external source line numbers, profiles or any other model. The issue's numerical description agrees with 228 RESULTS; in particular 0.00789 used both float choices AND float weights. The manifest contains 28 non-embedding tensors, not the pre-correction ENV count of 29.

Original set: all ten texts, order and all positions of `experiments/20261109-8-qwen-real-weights/prompts.json`, re-encode and check 228's `prompts-inkling.json` including IDs and hashes. No added special tokens, templates, padding, exclusions or truncation (including the 1172-token text). Held-out set: the following literal JSON strings in order, decoded as JSON and encoded with the same tokenizer and policy; lengths are the resulting numbers of tokens, with all positions scored. No tuning on either set. Distinct texts, not a population sample.

```json
[
  "Three small boats crossed the harbor before the last bell rang.",
  "Please label each box by color, then put the empty boxes on the shelf.",
  "Notebook entry: 06:17, clear sky; 07:04, low cloud; 07:52, light rain.",
  "If the north window is open and the south window is shut, which way does the curtain move?",
  "def middle(xs):\n    return xs[len(xs) // 2]",
  "1, 1, 2, 3, 5, 8, 13; what number follows 21?",
  "Un train bleu arrive à midi. Le quai reste silencieux.",
  "tap tap pause tap tap pause tap tap stop",
  "Copper is a good conductor. Dry wood is not. Compare the two samples without changing their temperature.",
  "The map has no legend. A dotted line runs from the old mill to the bend in the river, and a square marks the end."
]
```

## One candidate

Freeze integer m at Em=6 even on the held-out set. Use identical RN32 gain folding and the same 13-bit weight conversion for Wr, Wg, Wu, Wd, the same expert hidden keys, TA/TB, down shift, expert output scale and final weighted sum. Replace the old router path ONLY: from identical integer dot product, `key = rq(acc, Em + e(Wr) - 12)`, with `docs/model.md` §1 ties up. Keys must be in [-262144,262144); reject and count a miss before indexing. No clip or rescaling. At increasing integer keys store `round_half_up(1048576 / (1 + exp(-key/4096)))` in little-endian uint32, raw C order, 524288 entries, SHA-256 over 2097152 bytes. Compute with Python Decimal precision 50, round final value half up; require monotone, in [0,1048576], zero key 524288, endpoints 0 and 1048576. Bias = exact binary32 promoted to binary64 times 1048576 rounded ties-to-even. Reject nonfinite or unsafe signed integer conversion; bounds checked before arithmetic, no wrap. Top eight by descending (score + bias) with lower ID breaking ties; normalize only the selected *unbiased* scores s. For S=sum(s)>0, w=(2*8*8192*s+S)//(2*S). S<=8*1048576, w<=65536. For each matmul prove the absolute partial-sum bound below 2^53 as in 228. Before accumulating the selected down outputs require 8*65536*max_abs_y < 2^53. Nonfinite, zero mass or violated bound: failure, no epsilon or wrap on the integer arm.

## Metric

Score sets separately. **Historical B1:** per prompt Frobenius norm of the output error / reference norm; median and max over prompts, equal prompt weight. **Historical B2:** number of tokens whose top-eight *membership* differs, over all tokens of this set. **Historical B3:** range, clamp and domain counts with per-site denominators, descriptive in 228. **New per-prompt gates, stricter than 228:** median and max over the per-token vector L2 ratios, top-eight set differences as count / that prompt's token count, and zero range/clamp/domain violations for each prompt. Record first zero-based argmax position and both 8th-minus-9th corrected score margins there (normalized to real units); denominators per site are m entries, router logits, and selected integer expert units, respectively. Weight-range counts separately over converted tensor entries. For zero reference and zero error assign zero; nonzero error over zero reference fails, not dropped. Pooled Frobenius error and float-set/float-weight attribution are descriptive only.

## Acceptance threshold

Baseline BEFORE candidate on any real set: unmodified 228 decode D1-D4 agrees with stored decode check; separate fresh unmodified A/B processes on the original slice. Check every published integer hash (`m_i,lr,sel_i,w_i,out_i`) vs both originals, per-prompt `rel_y` at five decimals, 91/2426 differing sets, median 0.02181 > 0.01, max 0.03042 <= 0.05, all range event counts zero and Em=6. Fail to reproduce: STOP at first different stage, no candidate run. Do not equate float BLAS byte identity with integer determinism.

Candidate historical B1 median <=0.01 AND max <=0.05; historical B2 `100*flips <= tokens`; B3 reported separately. New per-prompt gates: EVERY prompt's token median <=0.01, token max <=0.05, `100*flips <= prompt_tokens`, and all range counts zero. PASS only if all these gates hold separately on both sets, baseline reproduces and independent candidate processes produce identical integer-array hashes. Otherwise report exact failing predicate/site/prompt, count or error and bar. A negative bars integrated CUDA work on this candidate; no second configuration or refit.

## Kill criterion

Lane hard stop 2026-12-02T06:21:44Z, including gate waits. Per compute subprocess budget 9 minutes after heavy gate admits it. CPU cores 4-9 only, six BLAS threads, no spend. No process tree over 10 GB RSS; stop writing below 10 GB free on the home filesystem. Read only digest-verified 228 data, else pinned HTTP byte ranges; independently parse safetensors header, validate byte offsets, shapes, dtype and response lengths/ranges. Fetch only missing registered embedding rows, log them separately. Under 4,000,000,000 total bytes including reused data and both sets; stop on invalid response, denied access, missing required bytes, or cap. No outside code installation/execution. Stop on acceptance of a registered invalid fixture: report the relation and input rather than fix in this step.

## Runs

Deterministic, no seeds, no warmup or performance claim. Two separate processes per baseline and per candidate set for hash identity, not estimates of run-to-run variance. Spread is across the ten prompts in each set. Order: input integrity, baseline decode and A/B reproduction, synthetic fixtures, candidate original A, original B, held-out A, held-out B. Complete both panels even on a fidelity miss unless a stop/guard fires. Debug only on synthetic exact ties (equal logits and bias, IDs 0..7 win), weak margin (eight tied at zero except expert 8 one Q20 bias unit higher, it displaces ID 7, no change to the equal unbiased weights), and domain-edge rows (endpoints accepted as keys, one key beyond either end rejected; all minimum keys yield zero selected mass and must reject). No rehearsal using real prompts or subset. All run files write-once with UTC start recorded in filenames or envelopes. Fail closed if input validation, arithmetic, or determinism fails.

## Prior art

228 `RESULTS.md`, `runs/result-{A,B}.json` and `inkcore.py` document range-safe but inaccurate original routing, stable set sorting and the coarse `16*rha(4096*sigmoid(logit))` format. This step tests one alternative on the same relation and adds a second text set and stricter per-prompt checks. No change to the float64 path's conventions, including its sliding-window edge; this is a controlled comparison, not independent validation of that reference.

Not in this step: other layers, closed-loop generation, native activation-quantized parity, a proved router, GPU code, a universal error guarantee, or authorization to rent hardware.

## Amendments

2026-12-02T03:46:36Z. The first attempt stopped during input integrity, before baseline decode: its suffix lookup for the embedding tensor matched both the embedding and unembedding names, and the uniqueness guard rejected them. At amendment time no baseline, candidate, tokenizer, prompt or embedding-row data had been read or scored in a model run; neither tokenizer nor prompts nor embedding rows had been read by the loader. Only headers and the 28 non-embedding tensors had been checked. The one change is to bind the complete tensor name `model.llm.embed.weight`, require dtype BF16 and shape [201024, 2304], and require the file offset of row ID 1 to equal the start of PR 230's first recorded embedding request (1144416), in addition to the existing SHA-256 check of reused embedding rows. Nothing else changes: the candidate, both prompt sets, every bar and gate, the run order, and all kill criteria remain as registered.
