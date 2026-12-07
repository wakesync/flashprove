# FAIL against the registered conjunction on both sets: two extra router-input bits miss the 1% membership limit

FAIL against the registered conjunction on both sets (measured, unreplicated). The candidate's top-eight expert sets differed from the float reference at 26 of 2,426 original tokens (24 allowed) and 2 of 199 held-out tokens (1 allowed). The reproduced baseline had 90 and 3 disagreements, respectively. The candidate introduced new differing sets at 16 original token positions and 1 held-out position where that baseline had agreed with the reference. Both sets pass the prompt-level Frobenius summary bars, including the 0.01 median limit, but several prompts also miss their token-level error limits. A `PASS` status in a scoring receipt denotes execution integrity, not fidelity.

## Set decisions

Source: `runs/candidate-1.json`, `sets.<set>.historical`, `transitions`, `first_failure`, and `runs/baseline.json`. Ratios below are rounded; decisions use unrounded ratios and integer counts. Each set has ten prompts. Counts compare sets of sorted expert IDs against the same float choices. Recovered means baseline-only mismatches, introduced means candidate-only and retained means both, counting aligned token positions.

| Set | Prompt Frobenius median (≤0.01) | Max (≤0.05) | Differing tokens (≤1%) | Reproduced baseline | Recovered / introduced / retained | First failure |
|---|---:|---:|---:|---:|---:|---|
| original | 0.00969409 PASS | 0.02217859 PASS | 26/2426 (limit 24, FAIL) | 90/2426 | 80 / 16 / 10 | `set_flips` |
| heldout | 0.00827545 PASS | 0.02466403 PASS | 2/199 (limit 1, FAIL) | 3/199 | 2 / 1 / 1 | `set_flips` |

On the 199 held-out tokens, 2 disagreements against an allowance of 1 decide the gate for this set; they do not establish a rate for new tokens.

## Within-prompt decisions

Source: each candidate receipt's `sets.<set>.prompts`, including all individual range-event numerators and denominators, and `weight_range`. Token median must be ≤0.01, token maximum ≤0.05, differing memberships ≤1% within each prompt, and domain/range/clamp events zero. Worst position is zero-based within that prompt. No prompt or zero-norm token was excluded. The candidate uses its own selected experts and weights.

| Set / prompt | Tokens | Frobenius ratio | Token median | Token max | Worst position | Flips / allowed | Failed predicates |
|---|---:|---:|---:|---:|---:|---:|---|
| original / p01-ordinary-short | 13 | 0.00855931 | 0.00904585 | 0.01163901 | 12 | 0 / 0 | none |
| original / p02-ordinary-paragraph | 109 | 0.00930685 | 0.01004932 | 0.01327028 | 66 | 0 / 1 | token_median |
| original / p03-repeat-word | 512 | 0.00682290 | 0.00681543 | 0.00761654 | 100 | 0 / 5 | none |
| original / p04-repeat-punct | 64 | 0.00905185 | 0.00930876 | 0.01046263 | 62 | 0 / 0 | none |
| original / p05-code | 183 | 0.01711975 | 0.00997859 | 0.19734762 | 62 | 2 / 1 | token_max, choice_changes |
| original / p06-digits | 239 | 0.01108434 | 0.00937707 | 0.07401666 | 168 | 2 / 2 | token_max |
| original / p07-chat-ordinary | 43 | 0.01008133 | 0.01021678 | 0.06477545 | 17 | 1 / 0 | token_median, token_max, choice_changes |
| original / p08-chat-refusal | 63 | 0.00670361 | 0.00955226 | 0.01433226 | 4 | 0 / 0 | none |
| original / p09-multilingual | 28 | 0.02217859 | 0.00922130 | 0.13431625 | 2 | 1 / 0 | token_max, choice_changes |
| original / p10-long-mixed | 1172 | 0.01787395 | 0.01061671 | 0.26518307 | 499 | 20 / 11 | token_median, token_max, choice_changes |
| heldout / h01 | 14 | 0.00788923 | 0.00798431 | 0.01011967 | 11 | 0 / 0 | none |
| heldout / h02 | 17 | 0.00932283 | 0.01069238 | 0.01268686 | 11 | 0 / 0 | token_median |
| heldout / h03 | 28 | 0.01123520 | 0.00934252 | 0.10450462 | 21 | 1 / 0 | token_max, choice_changes |
| heldout / h04 | 21 | 0.00825413 | 0.00924128 | 0.01205367 | 18 | 0 / 0 | none |
| heldout / h05 | 19 | 0.00804038 | 0.00998315 | 0.01195546 | 18 | 0 / 0 | none |
| heldout / h06 | 26 | 0.02466403 | 0.01038945 | 0.16189135 | 3 | 1 / 0 | token_median, token_max, choice_changes |
| heldout / h07 | 16 | 0.00871175 | 0.01010968 | 0.01194197 | 6 | 0 / 0 | token_median |
| heldout / h08 | 9 | 0.00748234 | 0.01040987 | 0.01223241 | 5 | 0 / 0 | token_median |
| heldout / h09 | 20 | 0.00822063 | 0.00960863 | 0.01229601 | 14 | 0 / 0 | none |
| heldout / h10 | 29 | 0.00829678 | 0.00916380 | 0.01321258 | 4 | 0 / 0 | none |

original: 7/10, 5/10, 6/10, 10/10 prompts pass the median, maximum, membership and zero-event gates respectively.

heldout: 6/10, 8/10, 8/10, 10/10 prompts pass the median, maximum, membership and zero-event gates respectively.

Membership alone does not explain every failed prompt. For example, `p02-ordinary-paragraph` and `h02` have no differing sets at any token, but each misses the token-median limit. Conversely, `p10-long-mixed` accounts for 20 of the original set's 26 disagreements, while `h03` and `h06` contribute one apiece on held-out (`runs/candidate-1.json`, `prompts`).

## Integrity and repeatability

- **Inputs PASS.** `runs/inputs.json` and `runs/inputs-b.json` document the same 656,021,822 registered bytes. The continuation reused hash-checked inputs and requested 433,152 bytes in 94 pinned ranges, with no mismatches. Both disposable input views were deleted; no checkpoint bytes are published.
- **Baseline reproduction PASS.** The reproduced baseline (`runs/baseline.json`) matches all eight historical integer/table hashes and both reference-output hashes, and reproduces the 90 original and 3 held-out membership disagreements in PR #256. Its measured median/max prompt Frobenius ratios were 0.02161369/0.03031943 (original) and 0.00861224/0.02473764 (held-out). It was not rerun in the continuation.
- **Corrected fixtures PASS.** `runs/fixtures-b.json` records router (-4,-2,-2,0,0,2,2,4), expert (-1,-1,0,0,0,0,1,1), and shifts (1,0,2,-1). Both scaled endpoints ±8191 were accepted; both ±8192 were rejected as would-be clips before projection. The original STOP receipt remains unchanged.
- **Five-process determinism PASS.** `runs/candidate-1.json` through `runs/candidate-5.json`: five fresh processes, original then held-out in each. All candidate hashes and complete per-set summaries match across processes. Expert input hashes, float reference outputs, and float choices match the reproduced baseline on both sets. The operand and accumulation checks passed; the measured range-event counts were zero on both sets. No fitting, warmup, exclusions or retries.

For **each** set median, maximum and membership count above, the median across five processes is the reported value, minimum = maximum = that same value, and sample SD = 0 (`runs/candidate-{1,2,3,4,5}.json`). This describes determinism of one implementation, not uncertainty over new prompts.

## Deviation

At 12:40:40 UTC on 2026-12-02, the first assertion `conversion midpoints` stopped the first attempt (`runs/fixtures.json`). The all-zero expert expectation was wrong: 5/8 and 7/8 round to one, with sign retained. The registration as first committed had no rule for resuming after a fixture stop. The project coordinator authorised one continuation outside the registration because no candidate process had run. Readers may weigh the result accordingly.

The candidate code (`widened.py`) was committed at `97d954ca` at 12:37:51 UTC, before the baseline process started at 12:38:06 UTC (`runs/baseline.json`), and has been byte-identical since. At 13:15:41 UTC the amendment in `PREREG.md` corrected one expected fixture value and specified the continuation receipts. The baseline figures were already known; there was no candidate output, choice, score or hash from a run. The amendment was committed and pushed before the harness change and candidate scoring, not before implementation of the candidate. No bars, inputs or candidate arithmetic changed.

## NOT established

Neither previously scored set is a fresh generalization test. These measurements reject this fixed lowering against the registered conjunction, not every router-precision change. They do not isolate the cause of the remaining output errors. No independent replication, native activation-quantized fidelity, proof or verifier, convolution, residual, other layer, whole-model fidelity or speed claim.

## Review corrections

2026-12-02 17:30 UTC: Led with the failed gate, distinguished reproduced baseline counts from new candidate disagreements, and clarified what the held-out count establishes. Disclosed who authorised the continuation, when the candidate code was fixed, and what the amendment preceded. No measurements changed.
