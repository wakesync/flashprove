# RESULTS: 20261202-253-inkling-contract

**PASS on the registered fixtures.** We wrote down a versioned contract for one Inkling 2 Mini text request (`inkling2-mini-text-contract/v1`) and checked seven tiny synthetic fixtures against it. For every fixture, a separate reader written in plain Python (the oracle) fixed the expected values first; the candidate (PR #230's code on main, unchanged, plus small numpy readers) then ran and was compared. All 131 compared sites (4,088 compared entries) matched: every discrete or rounded field exactly, every float field within 1e-12 relative (largest 2.0e-14). All 30 control checks of the six registered controls were detected, including gate and up swapped in **both** #230 arms. Five separate runs gave identical results.

Measured, unreplicated, CPU, synthetic inputs only. This is not a proof and not a model port. The oracle's gate/up labels come from a second external implementation (llama.cpp at a pinned commit), not from the model's publisher. The checkpoint's native activation quantisation is not implemented by either side.

## 1 Numbers against the bars

Data: `runs/run-1.json` .. `runs/run-5.json` (registered, `variant=0`, each written once with its UTC start), `runs/summary.json` (`summarise.py`).

| bar (PREREG + Amendment 1) | measured | verdict |
|---|---|---|
| All pinned inputs resolve, hashes recorded | 7 files x 2 revisions fetched at the pins; sha256 in `runs/summary.json` `expected_values.F0_pinned_file_sha256` | PASS |
| Discrete and rounded fields exact | 40 exact sites, 0 mismatching entries | PASS |
| Float fields: max relative error <= 1e-12 | 91 float sites, largest 2.0095e-14 (F1 `A.y`) | PASS |
| Every registered control detected | 30 of 30 control checks (C1-C6) | PASS |
| Preconditions (Amendment 1: exact ties, rounding rules distinguishable) | 6 of 6 true | PASS |
| Determinism, 5 separate processes | `fixtures_sha256` = `5d5bec32b2f9c291fd30e1e89c1cc2169fa90dc9bd19b4da11395ac85db4cf4e` in all five | holds |

Per fixture (`runs/summary.json` `per_fixture`; sites, compared entries, mismatches):

| fixture | contract exercised | sites | entries | mismatches | largest float rel |
|---|---|---|---|---|---|
| F0 text and IDs (both revisions) | rendering + tokenizer | 9 | 63 | 0 | n/a |
| F1 w13 row order, both #230 arms | D (float64 decode) and I (#230 integer) | 16 | 229 | 0 | 2.0e-14 |
| F2 routing tie (integer and float) | I (router) and D (router) | 10 | 104 | 0 | 0 |
| F3 rounding rules | I | 5 | 44 | 0 | n/a |
| F4 conv traces, layer 0 and layer 5 | D (float64) | 80 | 3,200 | 0 | 0 |
| F5 loop and cache schedule | discrete schedule + toy layer | 7 | 442 | 0 | 0 |
| F6 head and stop | D | 4 | 6 | 0 | n/a |

Run time 3.8 to 4.0 s per run (`runs/summary.json` `seconds`).

## 2 Expected values the oracle fixed (from `runs/summary.json` `expected_values`)

- **F0.** Rendered request, 163 bytes, sha256 `dbbddc111ebca93ed448dc0900c854957f4901bc670e15f16d4347d6ea444806` (`runs/summary.json` `F0_rendered_bytes`, `F0_rendered_sha256`). 19 token IDs, identical for both revisions: `[200002, 200004, 34182, 279, 154554, 150628, 25, 220, 15, 200010, 200000, 200004, 1353, 150396, 152354, 160200, 13, 200010, 200001]`. First ID is `<|message_system|>` (200,002), not `<|begin_of_text|>`; the last is the generation prefix `<|message_model|>` (200,001). Decoding gives back the rendered string. Of the seven pinned files, six are byte-identical across the two revisions; `config.json` differs (the stock file has a top-level `"dtype": "bfloat16"` line the edit lacks; everything else read the same, compared as text by this lane, not by the run).
- **F1.** Attempt 0 met the input condition (smallest |g - u| over the 16 rows: 3.90). With the gate/up roles swapped in both #230 arms (control C1), the float arm's g differs from the oracle on 16 of 16 rows and the integer arm's gw on 16 of 16.
- **F2.** Tie between experts 3 and 10 (corrected scores exactly equal, unbiased scores 1/2 and 1). Lowest-index rule: experts [0..7], integer weights at 2^13 `[0, 18765, 18623, 9383, 0, 0, 18765, 0]` (some are 0 because the fixture's other unbiased scores are near 0). The highest-index rule (control C2) picks 10 instead of 3 and changes 6 of 8 integer weights and all 8 float weights.
- **F3.** Exponent e = 10. Scaled values 1/2, 3/2, 5/2, 7/2, their negatives and 8001/2: RNE and round-half-away differ on 5 of 9, rq (ties up) and RNE differ on 5 of 9 accumulators. #230's `rn32_gain` equals the float32 rounding of the exact product on 16 of 16 pairs that need rounding.
- **F5.** 48 visits, 48 cache slots (24 + 2 x 12). Passes 1 and 2 start from layer 5's output with completed blocks [embedding] and use slots 24..35 and 36..47; messages come from the previous pass's blocks after its first core block (one block, layer 11's input) and its final stream. Layer 18 reads pass 2's output.
- **F6.** F6a: ID 5 (lowest of two IDs that both cap to exactly 30.0); without the cap the reader picks 17. F6b: ID 123; without the unpad it picks the padded ID 200,500. Stop rule: stop after the 6th emitted token (EOS) and after 4 tokens at the length limit.

## 3 Controls (all detected; counts from `runs/run-1.json` `controls`)

- C1 gate/up swapped in both #230 arms: arm A g 16/16, arm B gw 16/16 mismatching.
- C2 highest-index tie: integer set 5/8 entries, integer weights 6/8, float set 5/8, float weights 8/8.
- C3 stale cache: for each of the 8 convs, the fresh-history check (22 to 24 of 24 entries non-zero) and the fresh output against the oracle's from-zero run (23 or 24 of 56); for the loop, 48 slots non-empty before the second request and 3/3 outputs differ.
- C4 later pass starts from the previous pass's final stream: 60 of 384 schedule tags and 3/3 toy outputs differ.
- C5 pass 1 and 2 reuse pass 0's slots: 24 of 384 schedule tags differ, slot count 24 instead of 48.
- C6 no unpad (F6b) and no cap (F6a): 1/1 each.

## 4 What the issue got right and wrong
The PREREG's section "What the issue got right and wrong" lists it. In short: the issue's description of llama.cpp's `_repack_nvfp4_expert`, of `build_layer` passing the fused tensor to `build_moe_ffn`, and of `llama-graph.cpp:2581-2585` is correct; the SITU case spans `:2642-2655` (the issue says `:2642-2654`; 2655 is the callback). Neither reading fixes the order among tied corrected scores (`torch.topk(..., sorted=False)`, `ggml_argsort_top_k`): ties to the lowest index is our contract choice. The chat template has no generation-prompt branch, so the generation prefix `<|message_model|>` is our choice too. The issue's "Inkling profile constants" beyond `config.json` were not checked.

## 5 NOT established
- **Publisher semantics.** Both external readings (transformers PR 51050 and llama.cpp) are third-party implementations, and they may share a reading. Their agreement on "even stored rows = gate" is not a publisher trace; no publisher trace was found or used.
- **Native runtime.** The per-token NVFP4 activation quantisation (layers 0-19) and MXFP8 (layers 20-23) required by `hf_quant_config.json` are not implemented by the oracle or the candidate. F1 checks the decoded-float64 contract and #230's integer conversion only.
- **Real weights.** No weight byte was fetched. Every fixture is synthetic and tiny. Nothing here says the real checkpoint's rows, scales or routing behave like the fixtures.
- **Tokenizer independence.** F0's oracle uses the same pinned tokenizer for the plain spans; it checks special-token handling and merges across markers, not the BPE itself.
- **The toy layer of F5** is a stand-in that makes the schedule observable; it is not Inkling's layer. The schedule's agreement is between our two readings of two external sources.
- The gate/up controls show the named check notices a swap in the candidate; they do not show the oracle's label is right. Whole-model fidelity, the effect of the edit, generation, vision, MTP, CUDA and any proof property are out of scope.

## 6 Deviations from the PREREG
- Amendment 1 (committed before any `variant=0` run) changed fixture details: F6 split into F6a/F6b (the registered F6 could not detect the no-unpad control), exact-tie construction for F2 with kr = 10, F1 ff = 16, explicit F3/F4/F5/F0 contents, determinism compared on `fixtures_sha256`. No bar changed.
- PREREG header time is 03:51Z; its commit `7f8efb4` has commit time 03:53:37Z. The commit time is the record.
- `summarise.py` was written after the five runs existed. It only reads them and applies the registered bars.
- Peak RSS was measured once afterwards, on a `variant=1` debug run (482 MiB), not on the registered runs.
- The "first divergent value" metric has no entry because no site diverged; the run files carry a `first` field per site (all null).

## 7 Reproduce
From a checkout of this branch with numpy 2.3.5 and tokenizers 0.22.1 in a venv (no torch, no transformers):
1. Fetch the seven pinned files of each revision into `<hub>/stock/` and `<hub>/edit/` (`research/operators/inkling_contract/contract.py` `REVISIONS`, `PINNED_FILES`) and check their sha256 against `runs/summary.json`.
2. `python experiments/20261202-253-inkling-contract/run.py 0 <hub> <new file>` five times; each prints the verdict and `fixtures_sha256`.
3. `python experiments/20261202-253-inkling-contract/summarise.py <dir with run-*.json>`.
