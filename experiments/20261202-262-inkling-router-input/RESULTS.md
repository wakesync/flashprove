# STOP: the baseline reproduced; the candidate was not scored

The synthetic check had a wrong expected answer on the **unchanged expert path**. The first fixture assertion stopped the run. There is no measured result for two extra router-input bits, positive or negative. No fixture was repaired or rerun.

## Registered items

| Item | Verdict | Evidence |
|---|---|---|
| Pinned input identity and order | PASS | `runs/inputs.json` records 656,021,822 registered bytes, including 433,152 bytes fetched in 94 pinned ranges; all returned 206 with expected lengths and hashes. The rest were hash-checked cache hits. Ordered original IDs came from PR #230; each held-out ID sequence matched the PR #256 digest. The private input view and fetched rows were deleted after the stop. |
| Reproduce the PR #256 arm first | PASS | `runs/baseline.json`, both `sets`: all eight historical integer/table hashes and the independent float64 output hash match the A and B records per set. Measured membership disagreements: original 90/2,426, held-out 3/199, exactly the required counters. The baseline's ten-prompt Frobenius median/max are 0.021614/0.030319 and 0.008612/0.024738 respectively (rounded); these are **not candidate results**. |
| Midpoint/sign fixture | STOP | `runs/fixtures.json`: `reject.site = conversion midpoints`. This is the first assertion in `score.py::fixtures`. It checks router and expert conversions jointly and does not serialize the two arrays individually. The signed shift assertions and valid/invalid range endpoints were not reached. No invalid input was observed accepted or rejected by the endpoint test. |
| Single-candidate comparisons and five-process determinism | NOT RUN (STOP) | `ENV.json`, `runs/fixtures.json` and the prior-stage gate in `score.py`. Zero candidate scoring processes; neither set was evaluated. No first failed **fidelity** predicate, transitions, range measurements, variance, per-prompt errors or worst candidate position exist. The projection's accumulation guard is implemented, not exercised on candidate data. |

## Why the expected answer is wrong

The registered inputs are ±1, ±3, ±5 and ±7 divided by 512 (`PREREG.md`, Runs). Hand arithmetic, **not a second run**: on the expert path, multiplying by 64 gives signed magnitudes 1/8, 3/8, 5/8 and 7/8. The first two round to zero; the last two round to one with the original sign. For example, `64 * (5/512) = 5/8`, not a value that rounds to zero. Thus the all-zero expert vector required by the registration and `score.py` cannot be the correct oracle. On the router path, multiplying by 256 gives half-integers 0.5, 1.5, 2.5 and 3.5, whose ties-to-even magnitudes are 0, 2, 2 and 4. The receipt only documents the **joint** mismatch; it does not independently confirm the router part. This is a mistake in this experiment's registration, not a discrepancy in issue #262 or evidence of a quantization defect.

## NOT established

No candidate output was compared with the historical float reference on either set. The 0.01 median, 0.05 maximum, 1% membership and zero-event bars (`PREREG.md`) are undecided for this candidate. No independent replication, native activation-quantized fidelity, proof, convolution, residual, other-layer or whole-model result. Both sets have been scored before: neither is a fresh generalization test. The baseline measurements are unreplicated in the sense of an independent implementation; they are same-code historical reproduction.

No amendments or changes to the thresholds. The run stopped under the registered invalid-fixture criterion, before the substantive question could be answered.
