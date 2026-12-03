# PASS: the Q21 sink table meets the fixed error bar on all 234 synthetic coordinates

Increasing only the table scale from 2^16 to 2^21 took the frozen integer rule from **4 misses to 0** on the same 86 rows. The largest absolute error against the direct no-table mean was **0.000121884318**, below **1/1024 = 0.0009765625**. It occurred in the Inkling-style mixed fixture, not the bank where the smaller table lost all key weights. These are measured, unreplicated results. Source for both arms and both reference precisions: [`runs/run-1.json`](runs/run-1.json); aggregate: [`runs/summary.json`](runs/summary.json); registered bar and operands: [`PREREG.md`](PREREG.md).

## What the baseline gate established

**PASS.** Before scoring Q21 in each process, the Q16 integer outputs, denominators, maxima, tolerance and hand-anchor decisions matched the pinned baseline coordinate by coordinate. In each profile the misses were BANK-1024, coordinate 0, rows 0 and 1, exactly as registered. At the first miss (DS, row 0), all 1,024 legal scores are 3,017 Q8 steps below the sink. Its Q16 entry is zero; the integer output is 0 and the real oracle is about 0.007739225. At Q21 the same rule gives weight 16 per key, D=2,113,536 and output 32/4096, with error 0.0000732753611. The spread row goes from output 37 to 42, error about 0.0000364017434 at Q21 in each profile. Sources: `runs/run-1.json` (`baseline`, `oracle`, `variants.R`), `runs/summary.json` (`baseline_misses`, `baseline_table`), and the ordered banks in `PREREG.md`.

## Registered items

| Item | Verdict | Evidence |
|---|---|---|
| Ordered inputs, no exclusions | PASS: both profiles, all 86 rows and 234 coordinates. Every literal operand matched the frozen generator and supplement; fixture-set hash `ed62e92322ea5107b70324327531bc7aa072bfb50d47265962d0d39d30c9e58f`. | `PREREG.md`, `runs/run-1.json`: `rows`, `per_fixture_sha256`, `fixtures_sha256`, `candidate` |
| Independent oracle | PASS: all 234 pairs of 50- and 100-digit decimal strings matched the stored supplement. Maximum difference 1.057757e-49, below 1e-45. | `runs/run-1.json`: `oracle`; `runs/summary.json`: `oracle_stability_max` |
| Table construction | PASS: all 4,097 Q21 entries agree at 60 and 100 digits; smallest distance to a half about 0.000153964, above 1e-30 at both precisions. Entry 0 is 2,097,152. First zero moves from d=3017 to d=3904. Q21 SHA-256 `13bcc0cb2b65e8331a4801b14e6ec3d9003bdfb42dc9be5e38c79a7721ffc0c1`. | `run.py`: `table`; `runs/summary.json`: `q21_table`, `baseline_table` |
| Denominator and width checks | PASS: smallest observed candidate D=2,099,200; largest observed absolute candidate N=28,109,722,043. Integer partial sums, remainder, twice remainder and quotient products stayed within registered bounds, and the checked witnesses matched the frozen row outputs. | `runs/summary.json`: `candidate`, `bounds`; `runs/run-1.json`: `variants`; `run.py`: `width_witness` |
| Hand integers | PASS: 6/6 exact, A1=2048, A2=1024, A3=683 in both profiles. | `PREREG.md`: Acceptance threshold; `runs/run-1.json`: `variants.R`; `runs/summary.json`: `candidate.anchors_exact` |
| Every error ≤1/1024 | PASS: 234/234, no first miss. Largest DS error 0.000121331218 (MIX-26305, row 0, coordinate 2); largest INK error 0.000121884318 (MIX-26315, row 2, coordinate 0). BANK-128 maxima about 0.000106178694, row 1 in both profiles; BANK-1024 maxima about 0.0000732753611, row 0 in both. | `runs/summary.json`: `candidate.maxima` (every profile/group and exact decimal); `runs/run-1.json`: `variants.R` |
| Dropped sink | PASS: C1 triggered 60 failed checks in DS and 50 in INK, first at A1's hand anchor in each. | `runs/summary.json`: `controls.C1/DS`, `controls.C1/INK` |
| Valued sink | PASS: C2 triggered 65 failed checks in DS and 60 in INK, first at A1's hand anchor in each. | `runs/summary.json`: `controls.C2/DS`, `controls.C2/INK` |
| Stale sink | PASS: C3/INK triggered 39 failed checks, first at F1 row 2 coordinate 0. C3/DS: 0 failures, not counted; a constant sink cannot go stale here. All required control failures are beyond R's own. Counts are checks, not necessarily different coordinates. | `runs/summary.json`: `controls` |
| Fresh-process determinism | PASS: 5/5 identical record hashes, `e49b246d11cfa5a9383b5f450913ffc6a6384d555f532fda1a62c1c7caf13cfb`. Median/min/max of the largest error all 0.000121884318 (rounded), sample SD 0. Descriptive evaluation time: median 1.264934 s, sample SD 0.0198124 s, range 1.249419 to 1.296089 s. | `runs/run-1.json` through `runs/run-5.json`; `runs/summary.json`: `max_error_across_processes` and `elapsed_seconds_across_processes` |

## Why the bar is plausible

The registration bounds the table's perturbation by 1/2048 and the final Q12 rounding by 1/8192: together at most 5/8192, below 1/1024. This uses at most 1,025 terms, at least one exact maximum, and real values in [-1,1]. It is a sufficient arithmetic bound, distinct from the *measured* maximum above. The table still has 4,097 entries and 13 address bits, but now requires 22 unsigned entry bits instead of 17. Worst-case D requires 32 unsigned bits and the signed numerator 45 bits. These are **layout arithmetic, not measured proof costs**. Sources: `PREREG.md` (derivation and endpoints), `runs/summary.json` (`bounds`).

## Deviations and scope

No change to the registration and no rerun after a stop. The as-run F3 exceptions were preserved. The unchanged integer function is shared by Q16 and Q21; the oracle is independent of it and of both tables. Both tables were built with stdlib Decimal, not #268's mpmath routine; the Q16 table hash matches the original before any Q21 scoring. `ENV.json` records pins and toolchain. Exact reproduction commands: `README.md`.

## NOT established

A pass does not show that 21 is the smallest precision that passes. No intermediate scale was tested. It does not show that either profile matches a native model's logits, masking, projected sink, or attention output. No proof, verifier, authenticated table, native kernel, speed benefit, real-weight evaluation, or independent replication was built or measured.
