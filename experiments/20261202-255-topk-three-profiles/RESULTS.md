# RESULTS: 20261202-255-topk-three-profiles

## Verdict: PASS (all three profiles, 5 of 5 serial passes, no kill criterion triggered)

Issue #255, draft PR #257. Synthetic CPU public top-k IDs and routing weights across the Inkling, DeepSeek and GLM research profiles. Measured, unreplicated, research security settings (target 10 bits), shared CPU VM. One public synthetic token per proof. Dispatch excluded.

Commit order on the branch: PREREG `f9a24868` (2026-12-02), merge of `origin/main` `91ea6241` (`7a0089cb`), Amendment A1 alone (`561cbd2a`), independent rational reference + expected outputs (`da1bea74`, before any verifier run), relation + runner (`25efa811`), registered suite records (`26054aef`).

| profile (E,k,a,b,q,half,M) | valid statements accepted, exact reference outputs | controls refused (and wrong-claim table violates the relation) | allocated columns per token | padded table | bounds |
|---|---|---|---|---|---|
| Inkling (128,8,8,1,13,1,65536) | 35 / 35 (7 fixtures x 5 passes) | 20 / 20 | 3,524 | 4,096 | all hold |
| DeepSeek (384,6,3,2,12,0,65535) | 35 / 35 | 20 / 20 | 10,620 | 16,384 | all hold |
| GLM (288,8,5,2,12,0,65535) | 35 / 35 | 20 / 20 | 8,114 | 8,192 | all hold |

All three are at or below the registered 32,768 (2^15) allocated product columns per token. Column counts are identical in every pass (n = 35 per profile, sample SD 0, min = max).

## Column allocation by purpose (per token, exact)

| purpose | Inkling | DeepSeek | GLM |
|---|---|---|---|
| profile tag (tag, version) | 1 | 1 | 1 |
| input bindings (s_i, bias_i), one cell each | 128 | 384 | 288 |
| order bits, (k-1) x width_order | 168 = 7 x 24 | 130 = 5 x 26 | 182 = 7 x 26 |
| threshold bits, (E-k) x width_order | 2,880 = 120 x 24 | 9,828 = 378 x 26 | 7,280 = 280 x 26 |
| positive mass bits (S-1) | 19 | 19 | 19 |
| division products (w_m, 2D), one per slot | 8 | 6 | 8 |
| remainder bits, k x width_r | 160 = 8 x 20 | 126 = 6 x 21 | 168 = 8 x 21 |
| slack bits, k x width_r | 160 | 126 | 168 |
| additional allocated columns | 0 | 0 | 0 |
| **total** | **3,524** | **10,620** | **8,114** |

Output bindings have no dedicated columns: each public weight is bound by a one-term relation on the a-wire of its slot's division product column, and the public IDs are bound by index-specialized wiring (each order, threshold, mass and division relation references the claimed ID's public input cell directly; no one-hot gather, no private selection cells). Relations / terms: Inkling 7,192 / 18,093; DeepSeek 21,636 / 53,711; GLM 16,532 / 41,211.

Not comparable with T11 (`experiments/20261105-11-moe-topk-routing/`, 24,689 / 20,537 selection columns): T11 has private one-hot gathers; here IDs are public, so the wiring can be specialized to them. This is not a cost for private routing.

## Bounds (from admission and relation structure, checked in `test.cpp::bounds`)

| | Inkling | DeepSeek | GLM |
|---|---|---|---|
| U = E(M+65535)+E-1 | 16,777,215 | 50,331,263 | 37,748,447 |
| order/threshold width bit_length(U) | 24 | 26 | 26 |
| S-1 width bit_length(kM-1) | 19 | 19 | 19 |
| r / slack width bit_length(2bkM-1) | 20 | 21 | 21 |
| C = 2^q a / b | 65,536 | 6,144 | 10,240 |
| max 2Dw = 2bkMC | 68,719,476,736 | 9,663,528,960 | 21,474,508,800 |
| max 2N + half*D | 8,590,458,880 | 1,610,588,160 | 2,684,313,600 |

All below the Goldilocks prime p = 2^64 - 2^32 + 1 in magnitude, including the bit-reconstruction side of each equality (14 named checks per profile, all true). Negative lifts (strict difference minus one down to -U-1, S-1 = -1, negative r or slack) reduce to field elements at least p - 2^36, outside every bit interval used (at most 2^24 to 2^26 wide).

## Fixtures and reference

Expected outputs from `research/operators/topk_profiles/reference.py` (Python `fractions.Fraction`, sort on `(-(score+bias), id)`, half-up adds exactly 1/2 then floor, rejects S = 0), committed in `fixtures/expected.json` before the verifier ran. The C++ prover computes its own order and weights (integer `(2N + half*D) div 2D`); the runner compares them to the reference. All 105 valid runs match exactly. Fixture intent checked by the reference: `bias` puts ID k in place of k-1; `below`, `half`, `above` put the last slot's fraction below, exactly at, and above one half; `dominant` gives ID E-1 the full C (Inkling: score 65,536 and weight 65,536 together).

## Controls (same admission + verification path; ordinary valid proof of the named baseline)

| control | baseline | admitted | verifier on the changed statement | relations violated by the wrong-claim table (Inkling / DeepSeek / GLM) |
|---|---|---|---|---|
| c1 last ID replaced by k (same original score) | straddle | yes | refused, 5/5 per profile | 1 / 1 / 1 |
| c2 weights from corrected scores | bias | yes | refused | 9 / 7 / 9 |
| c3 last weight flipped to the other rounding (one quantum) | half | yes | refused | 1 / 2 / 2 |
| c4 zero selected mass (s[E-1]=1, bias[E-1]=-2, IDs 0..k-1, weights 0) | uniform | yes | refused | 9 / 7 / 9 |

All four controls pass public admission (their entries are in range), so refusal comes from the relation: the baseline proof does not verify against the changed statement (transcript-bound relations), and a table built for the wrong claim, with out-of-range bit decompositions masked to width, violates the registered relation. The reference rejects c4 (S = 0); the prover's own S is also 0. c1 to c3 differ from the reference answer (checked in `expected.json` and by the runner).

## Diagnostics (not claims)

Prove / verify seconds, median of 35 (min / max): Inkling 0.050 (0.047 / 0.066) / 0.012 (0.011 / 0.016); DeepSeek 0.195 (0.187 / 0.223) / 0.037 (0.035 / 0.060); GLM 0.106 (0.101 / 0.144) / 0.028 (0.025 / 0.036). Proof bytes median: 67,952 / 223,440 / 117,888. Peak RSS per process under 40 MiB; suite wall 35.7 s. Shared VM, indicative only. Full candidate-table evaluation (products and every relation) was 0 violations for every valid run; it is a diagnostic, not a substitute for proof verification.

## Not claimed

Gate projection, score nonlinearity or representability, checkpoint fidelity or repair, real expert weights, lookup, dispatch or output aggregation, GPU, production verifier or security, production cost. Private routing at this cost is not shown (public IDs enable the index-specialized wiring). The bias range is a synthetic input restriction, not a range claim for real Inkling bias. These are research profiles, not publisher contracts. Five deterministic passes with deterministic research coins, not independent replications. Controls are the four registered ones, not exhaustive testing.

Disclosure: before the registered suite, the compiled binary was smoke-tested once per profile on one throwaway pseudo-random input (not a registered fixture, not committed, outputs not compared to `expected.json`) to check that it ran. No registered fixture was run before the suite, and no code changed between that check and the suite commit `25efa811`.

Raw: `runs/pass-{1..5}.jsonl`, `runs/summary.json`. Reproduce: `python3 research/operators/topk_profiles/run_registered.py` (about 40 s CPU, under 1 GB).
