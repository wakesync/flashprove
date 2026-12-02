# RESULTS: 20261202-263-sink-denominator

Issue #263. PREREG: `PREREG.md` (first commit bb5a98b, alone; amendment A1 committed with the code in df50d41 before run 1). Raw runs: `runs/run-1.json` .. `runs/run-5.json` (written once). Aggregate: `runs/summary.json`. Environment: `ENV.json`.

## Verdict: FAIL (as registered, predicted before any code)

Synthetic profiles only. Rule R (table `roundHalfUp(65536 * exp(-d/256))`, i.e. exp weights with 16 fractional bits, scaled by 2^16; sink in the maximum and once in the denominator, ties-to-even Q12 output) misses the 1/1024 bar at the 1,024-key near-underflow bank in BOTH profiles. All other registered checks pass as run, with these qualifications (see "Review corrections" below and the errata at the end of `PREREG.md`): fixture F3 departs from its registered description (row 1 has a key at -1 in both profiles, and the INK row 1 sink is -1500, not -2048); the handwritten operands of F1 to F6 beyond their registered descriptions and the MIX draw order were fixed in the code commit, not in the first commit; the registered run files store the oracle at binary64 precision and no 50-digit value (a post-review supplement holds both precisions losslessly). The first failing input (registered order) is DS / BANK-1024 / row 0 ("edge") / coordinate 0: 1,024 legal keys, every key logit `-969` (d = 3017 from the maximum), every value 4096 (real 1), constant sink 2048. The candidate gives `y_int = 0` with `D = 65536` (the sink's weight alone: every key weight rounds to 0); the 100-digit oracle gives 0.0077392246; error 0.0077392 (measured, deterministic), about 7.9 times the bar 0.00097656. The INK profile fails at the same input (row 0 sink 2048 is shared by construction) and at its own row 1. All numbers below: `runs/summary.json`, identical in `runs/run-1.json`.

## Registered items

| item | result | number | file |
|---|---|---|---|
| table guard (60 vs 100 digits identical; no entry within 1e-30 of a half) | PASS | identical; smallest distance to one half 1.87e-4; first zero weight at d = 3017 | `runs/summary.json` `table_guard` |
| width check (signed 64-bit) | PASS | static bound on N 2^38, on D 67,174,400; largest observed |N| 878,431,350 | `runs/summary.json` `width_check`, `max_abs_N_R` |
| every D > 0 | PASS | smallest D under R 65,536 | `runs/summary.json` `min_D_R` |
| oracle stability (50 vs 100 digits <= 1e-45) | PASS | 1.058e-49 | `runs/summary.json` `oracle_stability_max` |
| hand anchors A1 (1/2), A2 (1/4), A3 (683) | PASS | 6 of 6 exact (2048, 1024, 683 in both profiles) | `runs/summary.json` `anchors` |
| every coordinate within 1/1024 | **FAIL** | 4 of 234 coordinates over the bar, all in BANK-1024 | `runs/summary.json` `tol_failures_R` |
| C1 drop the sink detected (DS, INK) | PASS | (all failed checks, failed checks not failed by R): DS (60, 58), INK (50, 48); first new: A1 anchor (1 instead of 1/2) | `runs/summary.json` `controls` |
| C2 sink valued as a real key detected (DS, INK) | PASS | DS (65, 63), INK (60, 58); first new: A1 anchor | same |
| C3 stale varying sink detected (INK) | PASS | INK (40, 38); first new: INK/F1 row 2 | same |
| C3 on DS | NOT counted (by construction C3 = R for a constant sink) | DS (2, 0): its 2 failing checks are R's own BANK-1024 failures | same, `c3_ds_note` |
| determinism, 5 separate processes | PASS | 5 of 5 identical record SHA-256 (4d6424e6...) | `runs/summary.json` `record_sha256` |

## Maxima by profile and group (rule R, measured, deterministic; real value units, bar 0.0009766)

- DS and INK BANK-1024: 0.0077392 at row 0 "edge" (D 65,536, y 0, oracle 0.0077392); row 1 "spread" (d over 2700..3300): 0.0012571 (y 37, oracle 0.0102903, D 66,138). Over the bar in both rows, both profiles.
- DS and INK BANK-128: 0.00097400 at row 0 "edge" (y 0, oracle 0.00097400, D 65,536). Under the bar by about 0.26 percent of the bar ((0.00097656 - 0.00097400) / 0.00097656 from the two committed numbers); the hand estimate in the PREREG put it just under too. This near miss is one synthetic row at one distance; it does not show that 128 keys stay under the bar in general (more keys or keys at other distances near d = 3017 would add more lost mass). Row 1: 0.000106.
- MIX: DS 0.000121, INK 0.000125. F1..F6 and anchors: at most 0.000119 (INK F6) and 0.000115 (F4); the final Q12 rounding alone allows 0.000122.

Pattern stated, not a new test: away from the underflow bank, R's error is at the level of the final Q12 rounding (half a step is 1/8192, about 0.000122). At the bank, it is set by how many keys sit just past the table's last nonzero entry (d = 3016): 1,024 keys at d = 3017 carry real weight of about 1,024 x 0.4987 = 510.7 (the PREREG's hand estimate, not a measured figure) against the sink's 65,536 and contribute nothing in R.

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

## Stored precision versus computed precision (post-review)

The oracle was COMPUTED in standard-library `decimal` at 50 and at 100 significant digits, and the tolerance comparison in the registered runs used the full 100-digit Decimal. What the registered run files STORE is less: `run.py` prints the 100-digit value with `"%.30e"`, which first converts it to a binary64 float (the stored A3 oracle reads `1.666666666666666574...e-01`, the binary64 neighbour of 1/6), and it does not store the 50-digit value at all. The Metric section promised both values per coordinate; that is a reporting gap, not a wrong verdict.

Post-review supplement (PREREG amendment A2, committed alone in da60a5b7 before the script existed): `supplement_oracle_precision.py` imports only the unchanged `fixtures.py` and `oracle.py`, never calls the candidate rule and decides no bar. It wrote ONE file, `runs/post-review-oracle-precision.json` (labelled post-review, not one of the five registered runs; run once through the host gate on cores 10-13, started 2026-12-02T13:33:49Z), with lossless decimal strings at both precisions for all 234 coordinates, keyed by profile, fixture, row and coordinate, with each fixture's SHA-256 and the operands once per fixture and row. Its registered acceptance check: PASS. The fixture-set hash equals `fixtures_sha256` of `runs/run-1.json`; 234 coordinates; for each coordinate the new 100-digit value, rounded to binary64, equals the stored value in each of the five run files (1,170 comparisons, 0 mismatches). Example: A3 is now stored as `0.1666...667` to 100 digits. Its 50 versus 100 digit maximum difference is 1.0578e-49, the same as the registered `oracle_stability_max`.

Reproduce without touching the committed files (both scripts refuse to overwrite, so use a fresh path): `python3 run.py --out /tmp/sinkden-rerun.json` and `python3 supplement_oracle_precision.py --out /tmp/sinkden-oracle-precision.json`, run from this directory.

## Review corrections (2026-12-02, after the class B review at f578235d, PR comment 7346551506)

Added or reworded in this file, no registered number changed:
- Verdict paragraph: "Everything else registered holds" replaced by the qualified statement above (F3 departure, operands fixed in the code commit, stored oracle precision); "16-bit table" replaced by "16 fractional bits, scaled by 2^16" (the entry for d = 0 is 65536, which needs 17 unsigned bits; accumulators are Python integers checked against a signed 64-bit bound); "synthetic profiles" stated.
- Control rows: both counts (all failed checks, failed checks not failed by R) given for every cell, and C3 in the DS profile marked NOT counted.
- BANK-128: the gap to the bar is stated as about 0.26 percent of the bar (it was written 0.27), and the near miss is said not to validate 128 keys in general.
- The 510.7 figure is labelled as the PREREG's hand estimate.
- New section "Stored precision versus computed precision" with the post-review supplement and a reproduction command that uses fresh output paths.
- Appended to `PREREG.md` (nothing above edited): amendment A2 (the supplement and its check, before its code) and errata E1 (what was fixed before code and what only in the code commit), E2 (F3 departures with the actual operands; no BANK row or anchor depends on F3), E3 (the DeepSeek no-valid-key sentence: the sink exponent is large and positive, the source comment describes zero output), E4 (A1 point 2: it is the maximum term that has weight 65536; the sink weight is 0 on 15 registered rows), E5 (dateline).

F3, as registered and as run, in `fixtures.py`: values `[1234, -4096], [4096, 4096], [-777, 12], [-4096, 3500], [9, -9]`; row 0 logits `0, 100, 256, 512, 37`, row 1 logits `512, 512, 0, -1, 3`, all keys legal; sinks DS `-2048, -2048`, INK `-2048, -1500`. The registration said sink -2048 and keys in 0..512. Under R, F3 has no tolerance failure; no fixture was repaired and no number was substituted.
