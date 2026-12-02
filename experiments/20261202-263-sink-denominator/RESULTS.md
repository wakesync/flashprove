# RESULTS: 20261202-263-sink-denominator

Issue #263. PREREG: `PREREG.md` (first commit bb5a98b, alone; amendment A1 committed with the code in df50d41 before run 1). Raw runs: `runs/run-1.json` .. `runs/run-5.json` (written once). Aggregate: `runs/summary.json`. Environment: `ENV.json`.

## Verdict: FAIL (as registered, predicted before any code)

Rule R (16-bit `roundHalfUp(65536 * exp(-d/256))` table, sink in the maximum and once in the denominator, ties-to-even Q12 output) misses the 1/1024 bar at the 1,024-key near-underflow bank in BOTH profiles. Everything else registered holds. The first failing input (registered order) is DS / BANK-1024 / row 0 ("edge") / coordinate 0: 1,024 legal keys, every key logit `-969` (d = 3017 from the maximum), every value 4096 (real 1), constant sink 2048. The candidate gives `y_int = 0` with `D = 65536` (the sink's weight alone: every key weight rounds to 0); the 100-digit oracle gives 0.0077392246; error 0.0077392 (measured, deterministic), about 7.9 times the bar 0.00097656. The INK profile fails at the same input (row 0 sink 2048 is shared by construction) and at its own row 1. All numbers below: `runs/summary.json`, identical in `runs/run-1.json`.

## Registered items

| item | result | number | file |
|---|---|---|---|
| table guard (60 vs 100 digits identical; no entry within 1e-30 of a half) | PASS | identical; smallest distance to one half 1.87e-4; first zero weight at d = 3017 | `runs/summary.json` `table_guard` |
| width check (signed 64-bit) | PASS | static bound on N 2^38, on D 67,174,400; largest observed |N| 878,431,350 | `runs/summary.json` `width_check`, `max_abs_N_R` |
| every D > 0 | PASS | smallest D under R 65,536 | `runs/summary.json` `min_D_R` |
| oracle stability (50 vs 100 digits <= 1e-45) | PASS | 1.058e-49 | `runs/summary.json` `oracle_stability_max` |
| hand anchors A1 (1/2), A2 (1/4), A3 (683) | PASS | 6 of 6 exact (2048, 1024, 683 in both profiles) | `runs/summary.json` `anchors` |
| every coordinate within 1/1024 | **FAIL** | 4 of 234 coordinates over the bar, all in BANK-1024 | `runs/summary.json` `tol_failures_R` |
| C1 drop the sink detected (DS, INK) | PASS | 60 and 50 failing checks; 58 and 48 not failed by R; first A1 anchor (1 instead of 1/2) | `runs/summary.json` `controls` |
| C2 sink valued as a real key detected (DS, INK) | PASS | 65 and 60 failing checks; 63 and 58 not failed by R; first A1 anchor | same |
| C3 stale varying sink detected (INK) | PASS | 40 failing checks, 38 not failed by R; first new: INK/F1 row 2 | same |
| C3 on DS | not counted (by construction C3 = R for a constant sink) | its 2 failing checks are R's own BANK-1024 failures | same, `c3_ds_note` |
| determinism, 5 separate processes | PASS | 5 of 5 identical record SHA-256 (4d6424e6...) | `runs/summary.json` `record_sha256` |

## Maxima by profile and group (rule R, measured, deterministic; real value units, bar 0.0009766)

- DS and INK BANK-1024: 0.0077392 at row 0 "edge" (D 65,536, y 0, oracle 0.0077392); row 1 "spread" (d over 2700..3300): 0.0012571 (y 37, oracle 0.0102903, D 66,138). Over the bar in both rows, both profiles.
- DS and INK BANK-128: 0.00097400 at row 0 "edge" (y 0, oracle 0.00097400, D 65,536). Under the bar by 0.27 percent of the bar; the hand estimate in the PREREG put it just under too. Row 1: 0.000106.
- MIX: DS 0.000121, INK 0.000125. F1..F6 and anchors: at most 0.000119 (INK F6) and 0.000115 (F4); the final Q12 rounding alone allows 0.000122.

Pattern stated, not a new test: away from the underflow bank, R's error is at the level of the final Q12 rounding (half a step is 1/8192, about 0.000122). At the bank, it is set by how many keys sit just past the table's last nonzero entry (d = 3016): 1,024 keys at d = 3017 carry real weight 1,024 x 0.4987 = 510.7 against the sink's 65,536 and contribute nothing in R.

## Where the issue was checked against its sources

See PREREG section "Where the issue text was checked against its sources". In short: both pinned revisions resolve and contain what the issue says (DeepSeek `attn_sink` one float32 per head, added once to `sum_exp` after the key loop in `sparse_attn_kernel`; Inkling `sink_proj` per token, sink concatenated as a zero-valued extra logit and dropped after the softmax). Differences, none of which changes the question: DeepSeek's maximum is over keys only (the ratio does not depend on the shift, only R's rounding does); the Inkling pin `6173a2f6` is a test-only commit inside PR #51050, with the modeling file identical to the PR's final head; the issue's "Matrix row S / row I1c" sentence was not checked. The rule's constants come from the issue, not from either source.

## Deviations

- Amendment A1 (before run 1) added `detected_beyond_R` reporting and the C1 empty-denominator convention; no bar moved. No registered row had zero legal keys (MIX masks left at least one in every row), so the C1 convention was not exercised.
- One `python3 -c` command was run by the lane outside the repository to print the installed NumPy and Python versions (read only); the lane brief forbids that form. NumPy is not used by this experiment.

## NOT established

- That any other table precision, table range, or accumulation order passes: the PREREG forbids trying one here, and nothing was tried.
- Anything about real DeepSeek or Inkling logits, learned or projected sink values, or how often keys fall in the near-underflow band in a real model: all inputs are synthetic.
- Any proof, lookup argument or verifier check of the table or the division; authenticated logits; source masking; DeepSeek compression or top-k; native runtime equivalence; a full attention layer.
- That the controls' detections come from more than these fixtures: they show the checks notice these three faults here, nothing more.
- Replication by a separate lane. All numbers are measured, unreplicated; the five runs test determinism only.
