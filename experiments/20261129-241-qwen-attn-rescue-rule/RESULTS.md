# RESULTS: 20261129-241-qwen-attn-rescue-rule

Issue #241 (part of #8). Desk work plus small CPU scripts on committed files. **No model was run, no weights were fetched, no proof was built, and the rule this step writes down has not been run.** Every number below is exact arithmetic on constants, or a statistic of PR #178's committed in-sample records, or a prediction computed from them by a registered formula. Predictions are labelled predicted. Nothing here is replicated.

Base: main 02d62eb63760fcaf68f47099c70f42aba04a7707. Registration: `PREREG.md` (first commit, alone), amendments A1 (before the registered run), A2 and A3 (post hoc computations), and A4 (text corrections after review).

## 1. Plain summary

- Layers 31, 35 and 39 miss the per-head median bar under upstream's integer attention. The registered procedure, applied to PR #178's in-sample records only, picks the value side as the bottleneck: on the layers where only the value exponent differs between PR #178's two arms, the arm with one value bit fewer has a per-cell error 1.76 to 1.92 times as large (median cell ratio per layer); for one query bit the ratio is 1.00 to 1.03, for one key bit 1.03.
- The rule it selects is **V13**: one extra bit on the value cell (clamp 4,095), q and k at the narrow fallback clamp 1,665 with the legacy 32-bit score digit, and a headroom margin of 9/8, 9/8, 5/4 on q, k, v. `RULE.md` has the integer definition and the frozen exponent table. The alternative is one value exponent per key-value head; it is defined but cannot be tabulated from the committed records.
- **A2 partly met: the kFD occupancy and C policy rows were not evaluated at the other 181 shapes.** All listed conditions hold at (lt, S) = (10, 12), dh = 256, rx = 8, shifts 4 to 12. The no-overflow checks cover all 182 shapes at the largest admitted C. The value clamp enters `shape()` only through N6, which is nowhere near binding. N4 limits q and k to 1,665 and does not see the value cell at all.
- **Prediction: PASS as registered, and it is only a prediction.** The registered heuristic puts every layer's in-sample median at or under 0.01 (largest 0.00939 at layer 43; layers 31, 35, 39 at 0.00631, 0.00627, 0.00756). For the three failing layers it is an extrapolation from other layers.
- **Layer 23 is a known miss, as registered in step 5.** One held-out value entry that PR #206 reports is 1.3076 times the in-sample maximum; the registered value margin is 1.25. That entry fits under the rule only because of power-of-two slack at its layer. Step 5 requires reporting the miss, not adjusting the rule or changing B PASS. Only the headroom computation for this finding was post hoc (section 5).
- **A later run on PR #206's eight prompts cannot test the margin (post hoc).** Committed numbers already imply that the rule clamps nothing on those prompts. Section 6.

## 2. Verdict against the registration

| item | registered criterion | verdict | evidence |
|---|---|---|---|
| A1 | the arithmetic script's unit tests pass and reproduce the constants already on main | **PASS** | `runs/unit-tests-n4.json`: 29 tests, 0 failures, 0 errors. `test_n4_arith.py` class `MainConstants`: PR #176 PREREG's N4 numbers, DH256-ROTARY.md sections 2a, 2c (eight rows), 2d. No constant on main failed to reproduce |
| A2 | the primary rule passes every condition of Metric A at dh = 256, sh 4 to 12, lt = 10, S = 12, rx = 8, narrow layout; and every (lt, S) pair at the largest admitted C | **Partly met:** the kFD occupancy and C policy rows were not evaluated at the other 181 shapes | `runs/n4-report.json`, `layouts`, entry narrow-1665 with value clamp 4,095: `all_ok` true, `superset_failures` 0 of 182 |
| B | the procedure selects a primary rule and the registered prediction is <= 0.01 on all 16 layers | **PASS** (predicted, not measured) | `runs/describe.json`: `decision` (bottleneck v, primary V13, alternative PKV), `B` (narrow-1665: no layer over the bar, largest 0.009393) |
| C | the rule's integer definition, its admission consequences and the future run's PREREG text are committed as files | **PASS** | `RULE.md`, `FUTURE-PREREG.md` |

No evaluated condition falsified hypothesis H (desk), but the incomplete policy checks leave (i) open. The prediction for the selected rule does not exceed 0.01 on any layer. The issue's registered negative ("no candidate keeps N4 at dh = 256 with a cell wide enough") did not occur.

Scope of A2, two limits. First, the check over the 182 (lt, S) pairs is `superset_ok`: it evaluates the no-overflow conditions N1 to N9 at the largest admitted C with rx = 8, and it does not evaluate the kFD occupancy policy or the C policy for those pairs (both depend on each pair's own u0). Those policy conditions were evaluated at lt = 10, S = 12, rx = 8 only. The criterion's words "every condition ... every (lt, S) pair" are therefore met for N1 to N9 and not shown for the policy rows. Second, Metric A names "the layer-side sites of `cp_verify.cpp` whose bound uses the value clamp". Amendment A1, written before the run, implemented that as the one site "o". For that site no verdict changes when its cell bound goes from 2,048 to 4,096, for any digit form, any shift the range test admits, and 4 or 5 residual-stream limbs (`runs/n4-report.json`, `site_o`, `differs` empty). That is "no verdict changes", not "the site passes for Qwen": which shift a Qwen parameter file would use there is not known. Reading the code for `RULE.md` showed other uses of the same constant `CLAMPED_CELL_BOUND` (`cp_verify.cpp` lines 1450, 1501, 1859) that this step did not evaluate. They are listed in `RULE.md` section 4 and in section 9 below.

## 3. The failing layers, from PR #178's in-sample records (D1, D2, D3)

Arm C2047, 10 prompts, 240 (prompt, head) cells per layer, 60 per key-value group. "occupancy" is the largest |RNE| over the clamp 2,047. "paired arms" says which exponents differ between PR #178's arms C2047 and C1665 at that layer; rho is the median over the layer's 240 cells of rel_y(C1665) / rel_y(C2047), with the smallest and largest cell ratio.

| layer | E_q E_k E_v | occupancy q | k | v | median rel_y | cells > 0.01 (of 240) | kv group medians | group cells > 0.01 (of 60) | prompt median min..max | paired arms | rho (cell ratio min..max) |
|---|---|---|---|---|---|---|---|---|---|---|---|
| 3 | 11 7 8 | 0.668 | 0.767 | 0.882 | 0.00321 | 0 | 0.00395 0.00352 0.00349 0.00250 | 0 0 0 0 | 0.00227..0.00409 | v-only | 1.9153 (1.702..2.030) |
| 7 | 11 7 7 | 0.662 | 0.891 | 0.529 | 0.00528 | 0 | 0.00517 0.00511 0.00463 0.00687 | 0 0 0 0 | 0.00427..0.00626 | k-only | 1.0323 (0.986..1.263) |
| 11 | 11 7 7 | 0.813 | 0.910 | 0.591 | 0.00509 | 0 | 0.00469 0.00517 0.00467 0.00561 | 0 0 0 0 | 0.00443..0.00579 | k-only | 1.0332 (0.946..1.256) |
| 15 | 11 6 8 | 0.662 | 0.560 | 0.845 | 0.00380 | 0 | 0.00361 0.00357 0.00403 0.00388 | 0 0 0 0 | 0.00235..0.00431 | v-only | 1.7566 (1.380..2.011) |
| 19 | 11 6 7 | 0.574 | 0.567 | 0.624 | 0.00531 | 0 | 0.00534 0.00583 0.00570 0.00460 | 0 0 0 0 | 0.00492..0.00624 | same | 1.0000 (1.000..1.000) |
| 23 | 11 6 7 | 0.837 | 0.633 | 0.866 | 0.00454 | 0 | 0.00453 0.00588 0.00442 0.00395 | 0 0 0 0 | 0.00406..0.00535 | mixed | 1.8736 (1.627..2.023) |
| 27 | 11 6 6 | 0.687 | 0.677 | 0.866 | 0.00648 | 0 | 0.00677 0.00673 0.00488 0.00721 | 0 0 0 0 | 0.00562..0.00744 | v-only | 1.9013 (1.575..2.001) |
| 31 | 11 6 5 | 0.731 | 0.720 | 0.669 | 0.01081 | 153 | 0.01121 0.01172 0.01026 0.01044 | 40 46 32 35 | 0.00871..0.01325 | same | 1.0000 (1.000..1.000) |
| 35 | 11 6 5 | 0.738 | 0.618 | 0.599 | 0.01072 | 151 | 0.01256 0.01051 0.01065 0.00935 | 56 43 35 17 | 0.00891..0.01280 | same | 1.0000 (1.000..1.000) |
| 39 | 11 6 5 | 0.796 | 0.652 | 0.503 | 0.01294 | 211 | 0.01594 0.01408 0.01192 0.01027 | 60 60 55 36 | 0.01112..0.01406 | same | 1.0000 (1.000..1.000) |
| 43 | 11 6 5 | 0.862 | 0.627 | 0.862 | 0.00915 | 83 | 0.00997 0.01012 0.00761 0.00933 | 30 31 0 22 | 0.00793..0.01147 | mixed | 1.9680 (1.716..2.039) |
| 47 | 11 6 5 | 0.843 | 0.572 | 0.792 | 0.00843 | 45 | 0.00939 0.00910 0.00764 0.00757 | 21 20 1 3 | 0.00708..0.01008 | q-only | 1.0265 (0.935..1.159) |
| 51 | 11 6 5 | 0.838 | 0.532 | 0.770 | 0.00747 | 21 | 0.00906 0.00605 0.00706 0.00773 | 15 0 6 0 | 0.00581..0.00904 | q-only | 1.0242 (0.941..1.151) |
| 55 | 11 7 5 | 0.906 | 0.947 | 0.546 | 0.00770 | 91 | 0.01219 0.01740 0.00723 0.00678 | 44 47 0 0 | 0.00534..0.01015 | mixed | 1.0312 (0.987..1.147) |
| 59 | 11 7 4 | 0.951 | 0.915 | 0.739 | 0.00951 | 103 | 0.01055 0.00487 0.01259 0.00912 | 40 0 53 10 | 0.00540..0.01060 | mixed | 1.0102 (0.994..1.058) |
| 63 | 11 7 3 | 0.889 | 0.786 | 0.521 | 0.00741 | 4 | 0.00745 0.00594 0.00898 0.00738 | 0 0 4 0 | 0.00685..0.00762 | q-only | 1.0017 (0.995..1.022) |

What it says:

- **Which exponent is coarsest relative to its observed maximum.** On layers 31, 35 and 39 the value cell is the least used of the three: occupancy 0.669, 0.599 and 0.503 against 0.73 to 0.80 for q and 0.62 to 0.72 for k. At 0.503, layer 39's largest value entry uses barely more than half of the cell: it misses one more bit by under 1%.
- **Where the per-head error sits.** Not in one key-value group. On layers 31 and 39 all four groups have a median over 0.01; on layer 35 three of four. Counts of cells over 0.01 per group: 40, 46, 32, 35 (layer 31), 56, 43, 35, 17 (layer 35), 60, 60, 55, 36 (layer 39). Group 0 is worst and group 3 best on 35 and 39. The choice of V13 over the per-group exponent was fixed by the registered procedure (step 2) and did not use this spread. Whether a per-group exponent would help cannot be checked: the committed records hold no per-group maxima.
- **Not one prompt either.** The per-prompt medians of layer 39 run from 0.01112 to 0.01406: every prompt is over the bar.
- **One-bit ratios (D2).** v-only layers 3, 15, 27: rho 1.9153, 1.7566, 1.9013. q-only layers 47, 51, 63: 1.0265, 1.0242, 1.0017. k-only layers 7, 11: 1.0323, 1.0332. Layers 23, 43, 55, 59 are mixed and not used; layers 19, 31, 35, 39 have identical exponents in both arms. So the paired arms contain **no direct evidence about the three failing layers**.
- **Leave-one-prompt-out overshoot (D3).** r_q = 1,725 / 1,553 = 1.1108 (layer 47), r_k = 785 / 737 = 1.0651 (layer 3), r_v = 1,277 / 1,059 = 1.2059 (layer 19). All three come from the same prompt, `p03-repeat-word`. Margins on the registered grid: 9/8, 9/8, 5/4.

Decision (registered procedure): bottleneck v (rho_v_min 1.7566 against rho_k_min 1.0323 and rho_q_min 1.0017); primary V13; alternative PKV.

## 4. The rule's prediction (registered formula; predicted, not measured)

Bits are against PR #178's C2047 fit. The verdict of B is the narrow column (Amendment A1); wide33 is reported next to it.

| layer | C2047 in-sample median | value bits gained | q bits lost | k bits lost | predicted (narrow, judged) | predicted (wide33) |
|---|---|---|---|---|---|---|
| 3 | 0.00321 | 0 | 0 | 1 | 0.00332 | 0.00321 |
| 7 | 0.00528 | 1 | 0 | 1 | 0.00311 | 0.00311 |
| 11 | 0.00509 | 1 | 1 | 1 | 0.00308 | 0.00300 |
| 15 | 0.00380 | 0 | 0 | 0 | 0.00380 | 0.00380 |
| 19 | 0.00531 | 1 | 0 | 0 | 0.00302 | 0.00302 |
| 23 | 0.00454 | 0 | 1 | 0 | 0.00467 | 0.00454 |
| 27 | 0.00648 | 0 | 0 | 0 | 0.00648 | 0.00648 |
| 31 | 0.01081 | 1 | 1 | 0 | 0.00631 | 0.00615 |
| 35 | 0.01072 | 1 | 1 | 0 | 0.00627 | 0.00611 |
| 39 | 0.01294 | 1 | 1 | 0 | 0.00756 | 0.00737 |
| 43 | 0.00915 | 0 | 1 | 0 | 0.00939 | 0.00915 |
| 47 | 0.00843 | 1 | 1 | 0 | 0.00492 | 0.00480 |
| 51 | 0.00747 | 1 | 1 | 0 | 0.00437 | 0.00425 |
| 55 | 0.00770 | 1 | 1 | 1 | 0.00465 | 0.00465 |
| 59 | 0.00951 | 1 | 1 | 1 | 0.00574 | 0.00574 |
| 63 | 0.00741 | 1 | 1 | 1 | 0.00447 | 0.00433 |

How to read it, and how not to:

- Layers 31, 35 and 39 each gain one value bit and lose one query bit under the narrow layout. The formula charges the query bit at 1.0265 and credits the value bit at 1 / 1.7566.
- That credit is carried over from layers 3, 15 and 27, where 1.7566 to 1.9153 is what LOSING a value bit cost at E_v = 8, 8 and 6. It is applied as the gain of ADDING a bit at E_v = 5. Whether the gain is symmetric, and whether it holds at a coarser exponent, is an assumption of the formula.
- For layer 39 to pass, the extra value bit must cut its median by at least 0.012939 x 1.026471 / 0.01 = 1.328 (median and rho_q_max from `runs/describe.json`). The smallest single-cell ratio on any v-only layer is 1.380 (layer 15). That is the margin of the prediction for the worst layer.
- Layer 43 gains nothing on the value side (its 5/4 margin uses up the extra bit), loses a query bit, and is predicted at 0.00939. It would cross 0.01 if the query bit cost 0.01 / 0.009151 = 1.093 instead of the median 1.0265; single cells on the q-only layers show ratios up to 1.159. Layer 43 is the layer most likely to turn a pass into a fail.
- The formula predicts medians on the 10 fit prompts. It says nothing about the second half of the bar (max rel_y <= 0.05) and nothing about held-out prompts.
- The operation itself (q and k at 1,665, v at 4,095) has never been run. PR #178's C1665 arm narrowed v to 1,665 too.

## 5. The registered step-5 known miss and the post hoc headroom computation (Amendment A2)

The registered run printed `decision V13 B PASS`, and its check against PR #206's five clamp locations reports that all five fit under the rule:

| arm | layer | prompt | tensor | head | RNE at the arm's exponent | rule exponent (narrow) | value at the rule's exponent | clamp | fits |
|---|---|---|---|---|---|---|---|---|---|
| C1665 | 11 | h03-code-js | q | 5 | 1,685 | 10 | 842.5 +- 0.25 | 1,665 | yes |
| C2047 | 23 | h07-code-sql | v | 2 | 2,317 | 7 | 2,317.0 +- 0.5 | 4,095 | yes |
| C1665 | 59 | h02-prose-paragraph | v | 1 | 1,696 | 5 | 3,392.0 +- 1.0 | 4,095 | yes |
| C1665 | 59 | h07-code-sql | v | 1 | 1,679 | 5 | 3,358.0 +- 1.0 | 4,095 | yes |
| C1665 | 63 | h03-code-js | k | 3 | 1,667 | 6 | 833.5 +- 0.25 | 1,665 | yes |

Both statements are true and stand as registered. Read against PR #178's table they hide one thing, which `headroom.py` (written after the run, Amendment A2; output `runs/headroom.json`) makes explicit:

- At layer 23 the held-out value entry is 2,317 at an exponent where the in-sample maximum is 1,772. The ratio is **1.3076. The registered value margin is 5/4 = 1.25.** The margin does not cover this entry.
- It fits only because exponents are powers of two. The margin sets a floor for the headroom; the real headroom of a layer lies anywhere between the margin and just under twice the margin. Layer 23 happens to have a value headroom of 2.3106.
- The rule's value headroom is below 1.3076 on two layers: 47 (1.2631) and 51 (1.2995). A value overshoot of the size already seen once, landing on either, would be clamped. The smallest headrooms are 1.1843 (q, layer 27), 1.1293 (k, layer 31), 1.2631 (v, layer 47).
- The in-sample leave-one-prompt-out statistic that set the margin (r_v = 1.2059) underestimated the one held-out value overshoot on record (1.3076). For q and k the seen overshoots (1.0120 and 1.0367) are inside the margins.

What this means for the PASS:

1. **B PASS is a statement about the fidelity prediction only**: the procedure selected a rule and the heuristic predicts in-sample medians under the bar. It was never a statement that the rule's range policy is adequate, and it should not be read as one.
2. **Layer 23 is a known miss, as registered in step 5.** Step 5 compares the overshoot to the margin (1.3076 > 1.25), not to the clamp. The entry fits the clamp but exceeds the margin. Reporting the miss is required; it is not an acceptance condition and the rule is not adjusted. Only the headroom computation for this finding was post hoc.
3. **Nothing was tuned.** Raising the value margin to 3/2 would cover 1.3076 on paper. It would also be a choice made after seeing a held-out number, it would change the exponent table, and it could cost a value bit on some layers (not computed here). It was not done. It belongs to a new registration.
4. With one seen overshoot per tensor class as the only held-out evidence, no margin on this grid can be called validated. The honest reading of the whole step is: the evaluated arithmetic checks pass, the in-sample records predict the rule would fix the three layers, and its headroom policy is unproven and already looks thin on the value side.

## 6. The rule's clamp count on PR #206's eight prompts is already implied (post hoc, Amendment A3)

`implied_clamps.py`, output `runs/implied-clamps.json`. An entry x clamps under (clamp CL, exponent E) iff |x| >= (CL + 1/2) / 2^E. Comparing that threshold as an exact fraction, layer by layer and tensor by tensor:

- Under the narrow layout the rule's threshold is at or above PR #178's C1665 arm's on **all 16 layers for q, for k and for v** (`layers_where_rule_threshold_is_below_arm` empty for all three). In exponents: the rule's E_q and E_k are never above that arm's, and its E_v is exactly one above with a clamp of 4,095 against 1,665.
- So on the same inputs every entry that would clamp under the rule also clamped in PR #206's C1665 arm. PR #206 reports exactly four clamped entries in that arm, and all four fit under the rule (table above).
- **Implied clamp count of the rule on PR #206's eight prompts: 0.** (Against arm C2047 the rule is not dominated: its q threshold is lower on 5 layers and its k threshold on 10. The wide33 table is dominated by arm C2047 and is implied 0 as well.)

This relies on two statements of PR #206 that were not re-derived: that its clamp list is complete, and that it ran with PR #178's exponents unchanged (its check V3). It holds for the same prompts through the same reference forward only.

Consequence for the run the issue asks for: evaluated on PR #206's eight prompts, the range axis is a consistency check of the evaluator, not a test of the margin. `FUTURE-PREREG.md` says so and does not let an "H_R PASS" be reported as transfer. A real test of the margin needs prompts nobody had looked at when the rule was written. That is not designed here.

## 7. Where the issue text was checked against main

| issue text | on main |
|---|---|
| "PR #204's 8 held-out prompts" | #204 is the issue; the pull request is #206, directory `experiments/20261114-204-int-attn-heldout/` |
| "a q/k-only clamp of 1,665 is the narrow fallback" | correct for DH256-ROTARY.md section 2a. But the C1665 arm of PR #178 and PR #206 lowered v to 1,665 as well: the fallback's own operation has no fidelity run on main |
| "evaluate ... with `heldout.py`" | `heldout.py` cannot run the rule unchanged: it and PR #178's `int_attn.arm_prompt` apply one clamp to q, k and v, and `heldout.py` reads its exponents from PR #178's `runs/layers.jsonl` by a pinned hash. The future run needs a new evaluator file that imports both unchanged (`FUTURE-PREREG.md`) |
| negative result: "no candidate keeps N4 at dh = 256 with a cell wide enough" | N4 as implemented does not contain the value cell. It bounds q and k only (1,665 at a 32-bit digit). The value clamp enters `shape()` through N6 alone, which admits a clamp of 68,652,104,701 at its tightest. So for a value-side candidate N4 was never the condition at risk; the open questions are on the layer side and in the clamp tables |
| "Range transfer also failed by 1 and 4 clamped entries" | matches PR #206 RESULTS section 2 |
| layers 31, 35, 39; "medians within 0.0003"; "any rescue" listed as not tried in both section 7 lists | match the two RESULTS files as read |
| "about 20 to 30 minutes of heavy slot" | not checked beyond this: PR #206's run of two arms took 18 min 43 s of wall time (its `ENV.json`) |

## 8. Deviations from the PREREG and from the standards

- No variance runs: every script is deterministic arithmetic on committed files (registered as a deviation from the five-run standard).
- Two post hoc scripts after the registered run was read: `headroom.py` (A2) and `implied_clamps.py` (A3). Each was committed with its amendment before its one run. Neither has a unit test. No verdict depends on either. For A3 the answer had been seen first through read-only helper scripts outside the repository, one of which also summed the clamp counts in PR #206's `runs/layers.jsonl` (totals 1 and 4, the figures PR #206 reports): a use of a PR #206 file beyond the five locations, disclosed in A3.
- Reads of PR #206 beyond its five clamp locations, for the write-up only and with no statistic taken: its RESULTS.md, ENV.json and `heldout.py` source (to write `FUTURE-PREREG.md`), and the key names of the first record of its `runs/prompt-rows.jsonl`.
- Amendment A1 narrowed Metric A's "layer-side sites" to the site "o" before the run. Separately, A2 was only partly met: the 182-pair check covers the no-overflow conditions, not the policy rows at the other 181 shapes (section 2).
- The unit-test receipts under `runs/` were written by a rerun of the two test suites after the registered describe run; the suites had passed before it on synthetic records (PREREG "Runs").
- The lane was cut by its run-time limit after `runs/headroom.json` was committed and was finished by a second instance of the same lane. One push of the first instance went out before the host-path guard and the scrub had been run on its new files; both were run right after and were clean.
- The tables in `RULE.md`, `FUTURE-PREREG.md` and this file were generated from the committed run files by a helper outside the repository and pasted; the figures in running text were copied from the same files by hand.
- No inventory row: nothing was added under `research/operators/`.

## 9. NOT established

- **The rule's fidelity.** No integer attention was run with it, in sample or held out. Whether layers 31, 35 and 39 meet the bar under it is a prediction from other layers. Whether layer 43 stays under the bar is a prediction with a 6% margin.
- **The max half of the bar** (rel_y <= 0.05) under the rule: not predicted at all.
- **Range transfer.** The value margin is exceeded by a held-out overshoot already on record. No unseen prompt has been tested against the rule, and PR #206's eight prompts cannot test it (section 6).
- **Admission.** Passing N1 to N9 and the policy conditions is arithmetic on constants. Qwen's attention is still refused elsewhere (dq != d, partial rotary, theta0, dh > 128). No parameter file, table, prover or verifier change exists.
- **Soundness of the listed changes.** `RULE.md` section 4 is a list of obligations read from the code. That a 13-bit value clamp table, a q/k clamp table at 1,665 and three clamps in place of one can be added without changing a legacy verdict, and that the lookups still prove what they must, is not argued.
- **The other uses of `CLAMPED_CELL_BOUND`** (`cp_verify.cpp` `acc` at line 1450, `W-xr` at line 1501, the head sub-proof's `BCh` at lines 1859 to 1897): not evaluated. Whether the committed cell of v and its range check admit 13 bits unchanged: not traced.
- **The policy conditions (kFD occupancy, C) at softmax shapes other than lt = 10, S = 12, rx = 8**: not evaluated.
- **Tests of `shape()` outside the registered list** (for example `af-shape-lmS`, which depends on parameters not fixed here): not evaluated.
- **The site "o" for Qwen**: only "no verdict changes between 2,048 and 4,096" is shown, not that the site holds at the shift a Qwen file would use.
- **wide33.** Its formulas are DH256-ROTARY.md's proposal; the 17-bit lookup it depends on does not exist.
- **The alternative PKV**: defined, no exponent table, no prediction (no per-group maxima in the committed records).
- **That the value side is the cause.** The one-bit ratios are a natural experiment between two arms on other layers, not an arm designed to isolate a tensor. The softmax table step, the floor-divided mean and the score scale were not examined as causes.
- **That u0 = 2,307 matches the verifier's own table.** It is the mathematical threshold; the platform table's agreement is the softmax-table test's job.
- Nothing here is replicated, and nothing here is a public headline.

## 10. Raw data and reproduction

| file | what | written |
|---|---|---|
| `runs/describe.json` | registered run: D1, D2, D3, decision, margins, rule exponents (both layouts), prediction, B, check of PR #206's five locations | 2026-11-29T02:51:32Z, once |
| `runs/n4-report.json` | exact integers: every condition for six (layout, value clamp) pairs, largest clamps, kFD choices, site "o", clamp-table row sizes | 2026-11-29T02:53:56Z, once |
| `runs/unit-tests-n4.json`, `runs/unit-tests-describe.json` | test receipts: 29 of 29, 18 of 18 (the second suite uses synthetic records only) | 2026-11-29T02:53:56Z, once |
| `runs/headroom.json` | post hoc A2: real headroom per layer and tensor, seen overshoots | 2026-11-29T03:01:09Z, once |
| `runs/implied-clamps.json` | post hoc A3: threshold comparison with PR #178's arms, implied clamp count | 2026-11-29T03:45:35Z, once |

Commands are in `README.md`. Each script refuses to overwrite its output; to reproduce, write to a new path and compare everything except `t_start`.
