# RESULTS: 20261129-237-qwen-wf-head-table

Issue #237. PREREG: [PREREG.md](PREREG.md) (first commit 6670b7ae, alone; amendment A1 committed before any registered run; amendment A2 committed after an interruption from outside and before the last three runs). Code: [`research/operators/qwen_m3a1w/`](../../research/operators/qwen_m3a1w/README.md). Environment: [ENV.json](ENV.json).

**Verdict: PASS on the four registered conditions (instantiation, honest, hostile forms (a) and (b), completeness), none of which puts a false range lookup in front of the verifier: the hostile refusals are the honest prover declining to serve (form a) and LIN's test on the committed table (form b), not the range lookup, and form (c) stops inside the prover. Two things limit what that PASS means, and both are stated in full below: (1) no run gives the verifier a complete proof whose range lookup is false, so the verifier-side rejection of an out-of-range weight by the lookup itself is NOT exercised; (2) the registered batch of completeness runs was interrupted from outside after its first run and finished later by a continuation instance.** Every number below is measured, unreplicated, on one shared CPU host. None of it is a security level: the plans are hand-made and every round is unpriced.

## In plain words

PR #231 put the 3,288,706 integer weights of one Gated DeltaNet head of the real Qwen3.8-27B (layer 0, V head 0, pinned stock checkpoint) in a committed table and bounded 1,666 of them. This step stores the same integers digit by digit, as signed bytes, in a new table, and runs main's WF range proof on it with no change to any existing file. Five honest proofs verified. What an accepted proof is meant to show is that every cell of the new table is a signed byte and that each of the 3,287,040 in_proj and out_proj weights is in [-4,096, 4,095]. So the answer to the issue's question is: yes, WF can be instantiated for this head's table without editing `blocks/`; no interface is missing.

What was not shown: that the verifier refuses a proof whose lookup is false. The hostile runs show that the honest prover code will not serve an out-of-range table, and that a proof made from the honest matrix is refused when the committed table is a different one. Neither puts a false lookup in front of the verifier. Doing that needs a prover that sends messages its own checks refuse; it was not written (the lane's rules forbid a general attack tool, and upstream's own WF test has no such prover either).

## The interruption

The registered batches `shape`, `honest` and `hostile` ran to the end (first start 02:57:08 UTC, last start 03:06:24 UTC, `start_utc` in the run files). The batch `complete` (C1, C2, C3, C4) started at 03:08:00 UTC. At about 03:09 UTC the host service that runs the lane was restarted, which ended the lane's session and the batch. The time and the cause are as the lane's coordinator reported them to the continuation instance; the continuation instance saw only their effect (a batch with one file of four and no process alive). Amendment A2's sentence "Nothing in the batch caused it" rests on that report too. C1's file had been written (its start 03:08:00 UTC plus its 41.1 s, `runs/complete-C1.json`) and is complete and well-formed; it is committed as it was left and was not run again. C2, C3 and C4 had no file. By the batch's order C2 would have been the case running at the cut (inferred, not observed); it left no output.

A continuation instance of the same lane registered what it would do in amendment A2, pushed it (commit 6e895598), and then ran C2, C3 and C4 (03:33:30 to 03:35:38 UTC) in the registered order, with the same binary file, the same input and the same cores. No run file was rerun, edited or overwritten. [`continuation-complete.json`](continuation-complete.json) records which file was kept (its SHA-256 before and after: unchanged), which were run, and the SHA-256 of the binary and of the input.

What this does and does not change:
- Each run is its own process with its own committed table and a fixed seed; nothing is carried from one run to the next. The verdicts of C2 to C4 do not depend on C1.
- The four completeness runs are not one uninterrupted batch. C2 to C4 ran 25 minutes later on a shared host. Their timings are not compared with anything.
- The first instance did not record the binary's hash. The continuation compiled the committed source (c6a708df) again, to a separate path, with the same command and compiler, and got a byte-identical file (SHA-256 `72701131f204de14433a9af84269948a62d1d0028e388b5d0054fb75ccb89142`, in `ENV.json` and `continuation-complete.json`). That the first 22 runs used this file is therefore supported by the file's modification time (02:48:47 UTC, before the first registered run; seen on the host by the continuation instance, not held in a committed file) and by the rebuild, not by a hash taken at the time. Stronger support comes from a reviewer, not from this PR's files (reviewer figures, [PR comment 7250847077](https://github.com/wakesync/flashprove/pull/245#issuecomment-7250847077)): rebuilt from the PR head the binary had the same SHA-256, and a rerun of all 25 registered cases with it agreed with the committed run files field for field apart from timings, RSS and the exit code of form (c) (which the reviewer ran without the `/usr/bin/time` wrapper that turns signal 6 into 134), including the per-part proof byte counts.
- `run_registered.py` cannot finish a batch: it stops at the first run file that exists. It was not changed and not called again. `run_continuation.py` is new code written after the registration; it runs only the cases without a file by calling `run_registered.one()` unchanged. This is a deviation from "the registered driver runs the registered batches" and is listed under Deviations.

## The statement (as built)

- **Public:** the layout of N (1,192 rows of 8,192 columns, k_col 13), the two units, the lookups, parts and plans derived from them, the table's key (root and record).
- **Committed:** the table of N: 9,764,864 cells, each a balanced digit of one of PR #231's integers. N is a different committed table from PR #231's (its 595-row matrix M is not reused as a commitment), and its root changes with the commit seed (`TestCoins(77 + seed)`). No proof ties N to PR #231's table or to any claim of PR #242; the tie is the restatement rule written in the PREREG, checked cell by cell outside the proof by `relay()` when N is built. Rows 0..3 are the four digits of the old row 0 (the 1,666 trace-read weights); rows 4..1,191 are the low digits, then the high digits, of the 594 in_proj and out_proj rows.
- **What acceptance is meant to show, for the matrix that LIN's test on the committed table pins:** (1) every cell of N is in [-128, 127] (lookup `bytes`, all 1,192 rows, 9,764,864 keys); (2) every two-digit number low + 256 high is in [-4,096, 4,095] (lookup `weights`, 4,866,048 keys: the 3,287,040 matrix weights and the 1,579,008 padding numbers of the in_proj rows).
- **Not part of the statement:** any range on the four-digit numbers beyond four bytes each; that padding cells are zero; any product; any tie to a trace.
- **The verifier** derives units, lookups, parts and plan from the public layout, holds the table's key, and runs the unchanged `wf_verify_view()` of `blocks/iop/tests/wf_world.h`. It reads no weight.

## Registered items

Source of every row: the named file under `runs/`, and `runs/summary.json` for the counts.

| item | registered | result | file | verdict |
|---|---|---|---|---|
| 1. Instantiation: no fault from `wf_units_fault`, `wf_fault`, `lin_fault` | null | all null (`units_fault`, `lines_fault`, `wf_fault`, `lin_fault`), first plan not refused | `runs/shape.json` | PASS |
| 1. Instantiation: no existing file under `blocks/`, `prover/`, `verifier/` or an existing `research/operators/` directory changed | none | none (the branch adds `research/operators/qwen_m3a1w/` and this experiment directory, and edits `research/coverage/inventory.yaml`, `research/results.yaml` and the two generated ledger files) | git diff against base 02d62eb6 | PASS |
| 2. Honest, real head-0 table, seeds 1..5 | accepted 5 of 5 | 5 of 5 accepted; prover's and verifier's 10 pending claims agree in all 5 | `runs/honest-seed{1..5}.json` | PASS |
| 3. Hostile form (a), H1..H5: honest prover code on the hostile table | not served | 5 of 5 not served, no proof exists | `runs/hostile-H{1..5}-a.json` | PASS |
| 3. Hostile form (b), H1..H5: complete proof that speaks of the honest matrix, hostile table committed | rejected | 5 of 5 rejected by the verifier, each with "second part: a proximity test" | `runs/hostile-H{1..5}-b.json` | PASS |
| 4. Completeness: real extremes inside the honest runs | reported | matrix weights -2,688 .. 3,584; row 0 numbers -14,208 .. 2,693; bytes -128 .. 127 | `runs/shape.json` | PASS |
| 4. C1: an in_proj weight 4,095 and an out_proj weight -4,096 | accepted | accepted (before the interruption) | `runs/complete-C1.json` | PASS |
| 4. C2: dt_bias cell 78,848 | accepted | accepted (after the interruption) | `runs/complete-C2.json` | PASS |
| 4. C3: dt_bias cell -23,424 | accepted | accepted (after the interruption) | `runs/complete-C3.json` | PASS |
| 4. C4, control: dt_bias cell's four digits all 127 (the number 2,139,062,143) | accepted, as the registered limit of a four-digit unit | accepted (after the interruption) | `runs/complete-C4.json` | PASS (this is a limit, see below) |
| extra, amendment A1, not in the PASS condition: hostile form (c), H1..H5: keys from the hostile table, multiplicities from the honest matrix | prover stops, or the verifier rejects | 5 of 5: the prover program ended at its own check, exit code 134, no proof exists | `runs/hostile-H{1..5}-c.json` | reported, not counted as a rejection |

Of the 15 hostile runs, 0 ended in acceptance (`runs/summary.json`: `hostile_accepted` is empty, `hostile_outcomes.ACCEPTED` is empty). That 0 is not 0 of 15 rejections by the verifier: 10 of the 15 runs (forms a and c) produced no proof, so the verifier never saw them; the 5 of form (b) were checked by the verifier and rejected.

### What each hostile form shows, with its line (issue item 3)

The five tables each change one number of the real table: H1 an in_proj weight 4,096 written whole in its low cell; H2 an out_proj weight -4,097 with both bytes in range; H3 a byte cell 128 with the number still in range; H4 the number 4,096 from in-range bytes (0, 16); H5 a byte 128 in the four-digit unit.

- **Form (a): not served.** `wf_prove()` returns false and nothing is sent; the session records it at `blocks/iop/tests/wf_world.h` lines 202 to 203 (`seen.served = false`). The reason string in the run files is this harness's own (`qm3a1w.cpp` line 223), not a line of `blocks/`. The run does not record which of `wf_prove`'s two refusals fired (`blocks/iop/wf.h` line 522, a key in no row of its table; line 526, a multiplicity that does not fit its planes). The second cannot happen at these sizes: the lookups read 9,764,864 and 4,866,048 keys and have 24 and 23 live planes (`runs/shape.json`), so no count reaches 2^24 or 2^23. So it is the first, by arithmetic and not by observation. This shows that the honest prover code does not serve these tables. It says nothing about a prover that is not honest.
- **Form (b): rejected by the verifier**, reason "second part: a proximity test", returned at `blocks/iop/tests/wf_world.h` line 296 (`lin_second_tests_verify`). The lookup in these proofs is run on the honest matrix's keys and is true; the claims WF leaves do not hold on the committed (hostile) table, and LIN's test refuses. **This shows that WF's claims are checked against the committed table. It does not test the lookup.**
- **Form (c): the prover program stops.** `blocks/iop/psc.h` line 246, "psc: the round polynomial does not sum to the running claim", signal 6. With out-of-range keys and the honest matrix's multiplicities the lookup's sum is false, and the prover's own sumcheck code refuses to send the round. No proof is produced, so the verifier is never asked. **A prover-side stop is not a verifier rejection.**

### The limit C4 shows

`blocks/frame/wf_units.h`: "Numbers stored in four digits get no range". C4 commits a dt_bias of 2,139,062,143 and the proof is accepted. So on this layout nothing in WF bounds the 1,666 trace-read weights (taps, gains, cA, dt_bias) more tightly than four bytes each. Their class is proved in the trace by PR #231; it reaches this table only through PR #231's tie, restated for this layout in the PREREG and not run here.

## Measured (unreplicated, shared host, single-threaded runs on cores 6-7)

All from `runs/summary.json` (`honest`, n = 5, seeds 1..5) unless a file is named. Descriptive only: n = 5 is below the 10 runs a performance claim needs, and none is made.

| quantity | value |
|---|---|
| matrix N | 1,192 x 8,192 = 9,764,864 byte cells, of which 6,580,744 hold weight digits |
| committed table | 128 rows, message length 76,291, code length 2^19 (2^26 stored field elements) |
| lookup `bytes` | d = 8, 5 parts, 24 live planes, 9,764,864 keys read (10,485,760 with padding) |
| lookup `weights` | d = 13, two digits, 5 parts, 23 live planes, 4,866,048 keys read (5,242,880 with padding) |
| pending claims left by WF, batched by BATT | 10 |
| multiplicities message | message length 2^17, code length 2^20, 2 main rows, 6 mask rows |
| commit of the table, s | median 7.402, sd 0.045, min 7.343, max 7.459 |
| prove (WF, BATT, LIN), s | median 33.368, sd 0.212, min 33.145, max 33.719 |
| verify, s | median 0.097, sd 0.002, min 0.096, max 0.100 |
| whole run, wall s | median 41.111, min 40.871, max 41.393 |
| peak RSS, KiB (getrusage `ru_maxrss`, whole process; the run files' field is named `peak_rss_kb`) | median 1,945,196, min 1,945,196, max 1,945,200 (1.86 GiB); hostile form (b) and completeness runs 2,059,508 to 2,059,512 (1.96 GiB; these modes build a second matrix, which is the likely cause, not measured) |
| proof bytes, all parts | median 2,359,976, min 2,359,176, max 2,360,136; first chain median 2,136,712 |

What varies between the 5 honest runs: the committer's and the prover's private randomness (seed), so root and record, masks, challenges and proof bytes. The verdict did not vary. The peak RSS of `runs/shape.json` is not used (the run is 0.08 s and the figure is the process floor).

## Where the issue's estimate landed

- "2^23 positions or fewer after encoding": the code length is 2^19 positions for each of 128 table rows, 2^26 stored field elements (`runs/shape.json`: `table_rows`, `table_log_n`).
- "under 4 GB": peak RSS 1.86 to 1.96 GiB, which is 1.99 to 2.11 GB (`runs/summary.json`).
- "each run seconds to a minute": 41 to 44 s for a run that commits, proves and verifies (`wall_s` of the honest, form (b) and completeness runs); 8 s for form (a) and 13 s for form (c), which end early.
- "one table of about 6.6M byte cells": 6,580,744 cells hold weight digits; WF ranges all 9,764,864 cells of the padded matrix.
- The issue's wording is "WF + member + LIN". What runs is the session of `blocks/iop/tests/wf_world.h` as it is: index-mask message, WF, then the claims WF leaves joined on the table's rows (that file calls the step BATT; its calls are `member_first_prove` and `member_first_verify`, lines 210 and 266), then LIN under the one-time table test. So the issue's "member" is that step; no separate membership claim is run.

## Deviations

- **The interruption** (above): the batch `complete` ran in two parts, 25 minutes apart; C2, C3, C4 were run by a continuation instance through `run_continuation.py`, a file written after the registration (amendment A2, committed and pushed before those runs).
- **Hostile form (c)** is not in the original registration. It was added by amendment A1, before any registered run, after debug runs on the synthetic fixture showed that form (b) does not reach the lookup. It is reported in its own row and does not enter the PASS condition.
- **The binary's SHA-256** was not recorded when the first 22 runs were made (above).
- `runs/summary.json` is written by `summarise.py` into the runs directory; it is a summary, not a run file. `continuation-complete.json` is kept outside the runs directory for the same reason.
- The reason string of form (a) is the harness's, and asserts a cause the run does not observe directly (above).
- No sanitizer build (UBSan, ASan) was run.

## NOT established

- **That the verifier rejects a false range lookup at this size.** No registered run gives the verifier a complete proof whose lookup is false. Form (a) is the honest prover declining, form (b) tests the tie of WF's claims to the table, form (c) ends in the prover. So "every matrix weight is proved in [-4,096, 4,095]" rests here on the honest path being accepted and on the unchanged upstream block, not on an attack this step ran against it.
- **Any soundness level.** The plans are hand-made (`BLK_PLANS_BY_HAND_FOR_A_TEST`, `BLK_TESTED_TABLE_FOR_A_TEST`), every round priced NOTHING, sizes chosen by hand and not by `wf_sized()`. Each hostile case is one proof by one fixed prover, not an adversary.
- **Any range on row 0's numbers beyond four bytes each** (C4). The 1,666 trace-read weights are not bounded by this step.
- **The tie of PR #231 on this layout, and the composition with the in_proj lane.** The restatement rule (same point, same target, row weights g'[3 + r] = g[r], g'[597 + r] = 256 g[r], g'[q] = 256^q g[0]) is written in the PREREG and checked cell by cell when N is built (`relay()` in `qm3a1w.cpp`); no claim of either kind is run on N. Until one is, no later relation actually reads its weight factor from this table.
- **Any product:** no in_proj, out_proj, conv, gate, norm or recurrence claim. The M3a-1 evidence gate is not touched.
- That padding cells are zero. That the table is the advertised checkpoint: the proof binds a root; M's SHA-256 is checked against the merged `weights-head0.json` before the runs, outside the proof.
- Any other head, layer or checkpoint. Layer 0 says nothing about abliteration.
- Hiding, accuracy, performance.
- That the two parts of the completeness batch are equivalent to one uninterrupted batch in every respect; what is known is the same binary, input, seed, order and cores.
- Independent replication.

## Open risks

1. The restatement rule for claims between the two layouts is the lane's own argument (each cell of M is a fixed integer combination of cells of N); it is not run as a claim and not reviewed.
2. LIN's case and WF's sizes at this scale (1,192 rows, 10 parts, 24 and 23 live planes, padding key 0) are settings the upstream toy test does not exercise; they were settled on the synthetic fixture.
3. A reviewer should check `relay()`'s digit order against `WfUnit` (`blocks/frame/wf_units.h`): all digits 0 of a unit's rows, then all digits 1.
