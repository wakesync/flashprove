# FAIL: this one registered Q12/Q20 router misses the Inkling 2 Mini layer-0 fidelity bars on both frozen sets

On the original set, the finer router changed the number of differing top-eight sets from 91 to 90 out of 2,426. Its median prompt error remained more than twice the historical 0.01 bar. The held-out set also fails. Stop integrated CUDA work on this candidate. No second setting was tested.

All results below are measured on CPU, **unreplicated**. Each A/B pair consists of fresh processes for determinism; the displayed errors are from A. The two sets are never pooled. In the candidate run files, `"status": "PASS"` means the stage completed; `"passes": false` means the candidate failed the fidelity bars. Reproduction commands: [README.md](README.md).

## Baseline and input gates: PASS

- `runs/original-inputs-b.json` verifies the two header ranges, 28 manifest tensors, packed embedding rows and tokenizer. The original slice used 655,588,670 bytes. `runs/gate-prompts.json` confirms exact re-encoding of all 10 texts, including the 1,172-token text. `runs/heldout-inputs-b.json` lists 94 new BF16 rows (433,152 bytes). Total reused or fetched: 656,021,822 bytes, below 4,000,000,000.
- `runs/gate-decode.json`: unmodified PR #230 D1-D4 output agrees with the full historical decode record. `runs/gate-A.json` and `runs/gate-B.json`: all five registered integer hashes and all ten prompt errors at published precision matched. Median 0.02181 (FAIL), max 0.03042 (PASS), 91/2,426 membership differences (FAIL), zero range events, Em=6. This is a **PASS for reproduction**, not for the historical router.
- `runs/fixtures.json`: synthetic exact tie, one-unit selection bias and legal domain endpoints passed; both out-of-domain keys and zero selected mass were rejected at the expected sites. All candidate processes reconstructed the same 524,288-entry Decimal sigmoid table.
- `runs/original-{A,B}.json` and `runs/heldout-{A,B}.json`: A/B integer-array hashes matched within each set. On the original set the float reference output and the integer norm input also hash identically to the reproduced baseline. Both candidate sets used Em=6 and identical weight exponents. No refit.

## Historical bars, applied independently

B1 compares a Frobenius error ratio per prompt, with median ≤0.01 and max ≤0.05 across ten prompts. B2 compares membership rather than ordering, with `100 × flips ≤ tokens` pooled **only within each set**. B3 reports range events; it was not a historical pass condition. Source: `runs/{original,heldout}-A.json`, `historical`.

| Set | Median / bar | Max / bar | B1 | B2: differing top-eight sets | B2 | B3 |
|---|---:|---:|---|---:|---|---|
| Original | 0.021614 / 0.01 | 0.030319 / 0.05 | FAIL | 90/2426 (3.710%) | FAIL | 0 events |
| Held-out | 0.008612 / 0.01 | 0.024738 / 0.05 | PASS | 3 changed sets against an allowance of 1 (199 tokens) | FAIL | 0 events |

The held-out B1 pass is not evidence of a repair: this experiment did not measure PR #230’s router on the held-out set.

## New per-prompt gates (stricter than PR #230)

Every prompt must meet **all four**: token-vector median ≤0.01, token-vector max ≤0.05, membership changes ≤1% within the prompt, zero range/clamp/domain violations. Positions are zero-based. Margins are the corrected eighth-minus-ninth scores, in real units at the worst-error position (not necessarily a flipped position). Full precision, numerators and site denominators are in `prompts[]` of the corresponding `runs/*-A.json`. Decisions use unrounded values.

### Original: 9 of 10 prompts fail

| Prompt | Prompt Frobenius | Token median | Token max @ position | Flips / tokens | Margin: float / integer | Failed new gates |
|---|---:|---:|---:|---:|---:|---|
| p01-ordinary-short | 0.022361 | 0.009119 | 0.116409 @ 12 | 1/13 | 0.00013852 / 0.00016117 | token max, choice changes |
| p02-ordinary-paragraph | 0.029624 | 0.010211 | 0.156758 @ 87 | 6/109 | 0.00014337 / 0.00000095 | token median, token max, choice changes |
| p03-repeat-word | 0.020867 | 0.006984 | 0.256593 @ 48 | 5/512 | 0.00048906 / 0.00040817 | token max |
| p04-repeat-punct | 0.020314 | 0.009370 | 0.156326 @ 38 | 1/64 | 0.00016187 / 0.00070763 | token max, choice changes |
| p05-code | 0.027607 | 0.010094 | 0.211777 @ 15 | 7/183 | 0.00077487 / 0.00004768 | token median, token max, choice changes |
| p06-digits | 0.016712 | 0.009472 | 0.082852 @ 113 | 8/239 | 0.00009067 / 0.00113201 | token max, choice changes |
| p07-chat-ordinary | 0.017113 | 0.010464 | 0.182664 @ 35 | 1/43 | 0.00042623 / 0.00036526 | token median, token max, choice changes |
| p08-chat-refusal | 0.022670 | 0.009917 | 0.180252 @ 51 | 2/63 | 0.00014408 / 0.00017357 | token max, choice changes |
| p09-multilingual | 0.007084 | 0.009358 | 0.015098 @ 26 | 0/28 | 0.00051522 / 0.00074387 | none |
| p10-long-mixed | 0.030319 | 0.010788 | 0.418871 @ 1143 | 59/1172 | 0.00007510 / 0.00049973 | token median, token max, choice changes |

Zero m-clamp events / 5,589,504 input entries; zero router-domain events / 310,528 logits; zero events at each of seven expert checks / 22,358,016 selected units per check. Weight checks: 0/294,912 router entries and 0/339,738,624 entries in each of gate, up and down. All prompts pass the zero-event gate.

### Held-out: 7 of 10 prompts fail

| Prompt | Prompt Frobenius | Token median | Token max @ position | Flips / tokens | Margin: float / integer | Failed new gates |
|---|---:|---:|---:|---:|---:|---|
| h01 | 0.007983 | 0.008063 | 0.010501 @ 11 | 0/14 | 0.00116446 / 0.00090122 | none |
| h02 | 0.009554 | 0.010692 | 0.012651 @ 11 | 0/17 | 0.00762997 / 0.00823307 | token median |
| h03 | 0.007161 | 0.009570 | 0.013496 @ 17 | 0/28 | 0.00086113 / 0.00115871 | none |
| h04 | 0.014419 | 0.009748 | 0.081557 @ 17 | 1/21 | 0.00017893 / 0.00012970 | token max, choice changes |
| h05 | 0.008154 | 0.010297 | 0.012121 @ 13 | 0/19 | 0.00450919 / 0.00434399 | token median |
| h06 | 0.024738 | 0.010544 | 0.162239 @ 3 | 1/26 | 0.00000011 / 0.00082111 | token median, token max, choice changes |
| h07 | 0.008850 | 0.010175 | 0.012030 @ 2 | 0/16 | 0.00338551 / 0.00296593 | token median |
| h08 | 0.007699 | 0.010779 | 0.012561 @ 5 | 0/9 | 0.01687860 / 0.01718140 | token median |
| h09 | 0.008374 | 0.009876 | 0.012976 @ 14 | 0/20 | 0.00376848 / 0.00321198 | none |
| h10 | 0.014824 | 0.009532 | 0.115138 @ 19 | 1/29 | 0.00100520 / 0.00001526 | token max, choice changes |

Zero m-clamp events / 458,496 input entries; zero router-domain events / 25,472 logits; zero events at each of seven expert checks / 1,833,984 selected units per check. Weight checks: 0/294,912 router entries and 0/339,738,624 entries in each of gate, up and down. All prompts pass the zero-event gate.

## Descriptive controls, not bars

Pooled Frobenius error (own routing) versus the float-set/float-weight control: original 0.023617 vs 0.007890; held-out 0.012471 vs 0.008080. See `pooled_descriptive` in the A receipts. The control bypasses integer routing; its lower error is not a candidate pass or proof of which remaining approximation drives each flip.

## Deviation

At 03:36:44Z on 2026-12-02, the first loader stopped before baseline decode: a suffix matched both `model.llm.embed.weight` and `model.llm.unembed.weight`. Its receipt remains unchanged in `runs/original-inputs.json`. The registration as first committed had no rule for resuming after a fail-closed input stop. The project coordinator authorized one continuation outside the registration because neither the baseline nor the candidate had run, nothing had been scored, and no tokenizer, prompt or embedding data had been read. Readers may weigh the result accordingly.

The 03:46:36Z amendment in `PREREG.md` was committed and pushed alone before any new code or run. It binds the exact input embedding name, BF16 shape [201024,2304], and the row-1 file start (1144416), retaining row SHA-256 verification. No change to either set, the candidate, run order, bars, gates or kill criteria.

## NOT established

These open-loop measurements cover only the pinned layer-0 routed MLP before its post-MLP convolution and residual, against PR #230’s float64 reference. They do not establish native activation-quantized parity, a proved router, other layers, closed-loop replies, universal error bounds, GPU performance, or that a different repair would fail. No hardware rental is authorized.

## Review corrections (2026-12-02)

The headline now names the single setting tested instead of drawing a conclusion about finer grids generally. The deviation now identifies who authorized the continuation and why. Held-out B2 is reported as a count against its allowance rather than a percentage; the B1 note identifies the missing held-out baseline. The run-field note distinguishes completion from a fidelity pass. No measurements or verdicts changed.
