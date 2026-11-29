# RESULTS: 20261129-240-qwen-packed-trace-ref

Issue #240. PREREG: `PREREG.md` (first commit 838c388, alone; amendment A1 in 3b3a2e3, before the registered run). Base main 02d62eb6.

**Verdict: PASS on both registered criteria.** Measured, unreplicated. One head, one layer, 4 tokens.

| item | registered bar | result | file |
|---|---|---|---|
| 1. count | 0.9 <= built / 85,861.33 <= 1.1 | 88,703.33 limbs per V head per token, ratio **1.0331**: PASS | `runs/real-head0-T4.json` `summary` |
| 2. classes | every limb in class, every remainder in its exact class, every value recomposes exactly, S', o, y equal run_int | 0 values out of class, 0 remainders out of class, 0 recomposition mismatches, harness equal at all 4 tokens: PASS | `runs/real-head0-T4.json` `arrays`, `harness_checks` |
| repeats | n = 5 identical | 5 of 5 identical in every field but the start time | `runs/repeats.json` |
| checker controls | all must behave | all ok (32,640 and -32,897 out of the 2-limb class, 8,355,712 and -8,421,505 out of the 3-limb class, remainder = divisor refused, a changed limb recomposes unequal) | `runs/controls.json` |

## The count, array group by group (limbs per V head per token)

| group | design (count_m3) | built | note |
|---|---|---|---|
| state S' (16,384 x 3) | 49,152 | 49,152 | same widths |
| floor remainder of S' (16,384 x 2) | 32,768 | 32,768 | same widths |
| per-channel vectors (conv out, v, M, delta, o, w, s, t, y) | 3,328 | 3,328 | same widths |
| q/k path / 3 (conv out q, k; SiLU q, k; q^, k^) | 597.33 | 597.33 | same widths |
| scalars | 16 (flat, unlisted) | 42 | the registered list: a, beta, the output norm's sigma, Rc, e1, e2, rr, gap, the q and k norms' sigma, e1, e2 |
| floor remainders the design does not list | 0 | 2,816 | per channel M (4), delta, o, conv v, t, y (2 each), w (4) = 2,304; q/k path / 3: conv q, k (2 each), L2-norm remainder q (5), k (3) = 512 |
| **total** | **85,861.33** | **88,703.33** | ratio 1.0331; the design's own arrays alone 85,845.33 (0.9998, the difference is its flat 16 scalars) |

Every array the design lists was produced, value for value, from the harness head, at exactly the design's limb count (so the agreement of that part, 0.9998, is by construction: what the run tests there is that the values fit). The 3.3% excess is the remainders the head's relations need (DESIGN 5.0 to 5.4 give each floor an exact remainder class) that 7.3's packed count omits, plus 26 more scalar limbs.

**Full model, COUNTED, not built:** with the built per-head figure in count_m3's formula (48 V heads x 48 DeltaNet layers / 3 limbs per entry x the planner overhead 1.2696, the dense parts unchanged) the per-token figure is **97,828,892** entries instead of 95,057,841 (ratio 1.0292). The overhead factor and the dense parts are the design's, not built (`runs/real-head0-T4.json` `summary.entries_per_token_with_built_head_COUNTED`).

## Ranges on the registered input (max over 4 tokens; balanced signed-byte digits are in [-128, 127] by construction, so max |limb| is 128 or less for every array and says nothing by itself)

| array | limbs | min .. max value | limbs needed | headroom note |
|---|---|---|---|---|
| S' | 3 | -6,482 .. 17,375 | 2 | |
| conv out v, v | 3 | -697 .. 122,142 | 3 | the only design vectors that need their third limb here |
| M | 3 | -3,007 .. 1,707 | 2 | |
| delta | 3 | -66 .. 29,057 | 2 | |
| o | 3 | -1 .. 93 | 1 | |
| w | 2 | -68 .. 3,662 | 2 | |
| s = SiLU(z) | 2 | -1,141 .. 20,264 | 2 | 62% of 32,639; see below |
| t | 3 | -258 .. 14 | 2 | |
| y | 4 | -2,384 .. 147 | 2 | |
| conv out q, k | 3 | -23,973 .. 11,311 | 2 | |
| SiLU q, k | 2 | -1,141 .. 10,639 | 2 | |
| q^, k^ | 2 | -627 .. 2,585 | 2 | |
| k-norm e1 (scalar) | 3 | 0 .. 36,794 | 3 | |
| Rc of the output norm | 5 | 0 .. 1,126,548,798 | 4 | |
| L2 remainder of q | 5 | 0 .. 930,894,677 | 4 | |

All rows: `runs/real-head0-T4.json` `arrays` (fields `min_value`, `max_value`, `min_limbs_needed`, `max_abs_limb`).

## Findings to carry

1. **The design's 2 limbs for s = SiLU(z) do not hold the pinned SiLU table's image.** DESIGN 5.4 says |s| <= 32,741 by the table; two signed-byte limbs end at 32,639 (`docs/model.md`). On the registered input the maximum was 20,264 (in class). On the synthetic debug input (Gaussian in_proj outputs at scale 4) 16 of 512 values were out of class, max 48,986 (`runs/debug-synthetic.json`; recorded in amendment A1 before the registered run). With a SiLU computed as IntHead does (no table clamp) s is unbounded above; with the table it is at most 32,741. Either way s needs 3 limbs, or a table whose top row is <= 32,639: about +128 limbs per V head per token if widened (+0.15%).
2. **The packed count omits the floor remainders other than S's.** 2,816 limbs per V head per token (3.3%). Whether the GPU prover would commit them or use them as lookup keys is a design choice (count_m3 counts S's remainder both ways); as committed cells they are part of the count.
3. **Issue #240 text vs what main holds** (checked, PREREG "Input"): the fixture prompt `FIXTURE` is defined in `experiments/20261110-8-qwen-q1-deep-fidelity/q1_forward.py` (PR #88) and used by PR #124's `e2e.py fixture`; "the M2 reference" `research/operators/qwen_deltanet_m2_build/reference_m2.py` runs on synthetic inputs only, so the real-weight integer head is PR #68's `real_head.py` IntHead (same M2 contract, checked bit for bit by its own selfcheck); PR #231's data has no embedding rows and no input norm, so "no other fetch" could not hold: 40,960 + 10,240 bytes (4 rows, one norm vector) were fetched and hash-checked (`runs/inputs.json`). The issue's figures (95,057,841, 88%) are what main's count_m3 produces (checked).

## Deviations

- The fetch above (51,200 bytes) beyond "reuse PR #231's data, no other fetch". Every byte is SHA-256 checked against merged manifests.
- None in the registered runs, widths or threshold.

## NOT established

- Any proof, CUDA kernel, relation, sumcheck or lookup array, or the factor 1.27 from cells to committed entries: the full-model 97.8M is a count with that factor taken unchanged.
- That the design's widths hold on other inputs, other heads, deeper layers or longer windows: 4 tokens from sequence start on one head bound nothing (PR #68 saw larger M and S on longer prompts).
- The M3 arithmetic (362-scaled q, cA decay, table lookups keyed on cells): the arrays hold M2 harness values. s, t, y are formed here, not harness values.
- The low-rank form and the chunk-boundary handoff.
- Accuracy (F = 12 misses the fidelity bar on layer 0, PR #68).
- Replication by another lane.
