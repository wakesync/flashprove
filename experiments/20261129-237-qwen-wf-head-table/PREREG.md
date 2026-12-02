# PREREG: 20261129-237-qwen-wf-head-table

Issue: #237. Lane: wf229. Date (UTC): 2026-11-29 02:26. Base commit: 02d62eb63760fcaf68f47099c70f42aba04a7707.

Research harness only, CPU only. No file under `blocks/`, `prover/`, `verifier/` or any existing `research/operators/` directory is changed. Design followed: `experiments/20261109-32-qwen-m3-design/DESIGN.md` section 6 (the bound a matrix weight needs before it is multiplied) and the weight table of `experiments/20261121-229-qwen-m3a1-weight-side` (PR #231).

## What this step builds (decided from the source before any code)

Read on main at the base commit: `blocks/iop/wf.h`, `blocks/frame/wf_units.h`, `blocks/frame/wf_frame.h`, `blocks/iop/tests/wf_world.h`, `blocks/iop/tests/lin_world.h`, `blocks/iop/tests/member_world.h`, `research/operators/qwen_m3a1/`.

### The layout (the new table N)

PR #231's table is the matrix M, 595 rows of 8,192 columns, one integer per cell: row 0 holds the 1,666 trace-read weights (taps, gains, cA, dt_bias) at columns 0..1,665, rows 1..514 the head's in_proj rows (5,120 entries each), rows 515..594 the head's out_proj columns. This step stores the same integers digit by digit, as signed bytes, in a new matrix N:

- **Shape:** 1,192 rows of 2^13 = 8,192 columns (k_col = 13, unchanged, so every column address of M is kept). 9,764,864 cells, every one a signed byte.
- **Unit 0, four digits, rows 0..3:** row q holds digit q of M's row 0, so M[0][c] = N[0][c] + 256 N[1][c] + 65,536 N[2][c] + 2^24 N[3][c]. Four digits because dt_bias reaches 78,848 on real layer-0 weights and does not fit two.
- **Unit 1, two digits, rows 4..1,191:** for M's row r, 1 <= r <= 594, the low digit is N's row 3 + r and the high digit is N's row 597 + r, so M[r][c] = N[3 + r][c] + 256 N[597 + r][c]. This is the digit order of `WfUnit` (`wf_units.h`): all digits 0 of the unit's rows of numbers, then all digits 1.
- **Digits:** balanced. low = ((w + 128) mod 256) - 128, then the same rule on (w - low) / 256. With every digit in [-128, 127] the digits of a number are unique.
- **In `wf_units.h` terms:** matrix_rows = ranged_rows = 1,192, units = {first_row 0, rows 4, digits 4}, {first_row 4, rows 1,188, digits 2}. No bytes-only rows.

The lookups are not written by hand: `wf_shape_of_units(13, 1192, 1192, units)` gives them, as it does for upstream's layout. By its rule: lookup `bytes` (d = 8, offset 128, one digit of weight 1) reads all 1,192 rows, 9,764,864 keys; lookup `weights` (d = 13, offset 4,096, digit weights 1 and 256) reads the 594 rows of numbers of unit 1, 4,866,048 keys. The lookups are cut into parts with `wf_cut` and the planes set with `wf_planes_of` (`wf_frame.h`), at a part size of 2^8 matrix rows (the role of the parameter-file line `ranges-part`).

### What WF proves on N, and what it does not

- Proves (for the matrix that the test on the committed table pins): every cell of N is in [-128, 127]; every number of unit 1, N[3 + r][c] + 256 N[597 + r][c], is in [-4,096, 4,095]. That is all 3,287,040 matrix weights (in_proj and out_proj) and also the 1,579,008 padding numbers of the in_proj rows (columns 5,120..8,191).
- Does not prove: any range on the numbers of unit 0 beyond what four bytes give (`wf_units.h`: "Numbers stored in four digits get no range"). A four-digit number is only known to be in [-2,155,905,152, 2,139,062,143]. The 1,666 trace-read weights keep their in-trace class of PR #231 (13 bits, 18 bits for dt_bias), which reaches the table only through the tie restated below. The tie is NOT built in this step, so in this step nothing bounds row 0's numbers more tightly than four bytes.
- Does not prove: that padding cells are zero; that the table is the advertised checkpoint; anything about a product.
- Nothing checks that a key, a field element, is the integer it looks like; that follows from the parameters (bytes and digit weights 1 and 256 cannot wrap in a 64-bit field), as `wf.h` says.

### How a linear claim on M is restated on N (for composition with the in_proj lane and the PR #231 tie)

A LIN claim on M is `<g (x) eq(psi, .), M> = t`: row weights g over M's 595 rows, a column point psi (13 coordinates), a target t. On N the same claim is `<g' (x) eq(psi, .), N> = t` with the same psi and the same t, and

- g'[3 + r] = g[r] and g'[597 + r] = 256 g[r] for 1 <= r <= 594,
- g'[q] = 256^q g[0] for q = 0..3.

The two are equal as polynomials in the cells, because each cell of M is that fixed integer combination of cells of N. So a claim on a weight row becomes digit 0 + 256 digit 1 of that row: still one linear claim, same point, same target, twice the row-weight entries (four times for row 0). An indicator of row r becomes two single-row tensors with scalars 1 and 256; a dense block of weights over rows r0..r1 becomes two dense blocks (rows 3 + r0..3 + r1 and 597 + r0..597 + r1, the second scaled by 256), cut into aligned blocks as `member_weights_on_rows` (`blocks/iop/member.h`) does.

- **The in_proj lane (issue #229 sub-step (c), on the PR #231 layout, not read here):** whatever row weights it puts on M's rows 1..514, the rule above gives its claim on N. Column addresses do not move.
- **The PR #231 tie:** the row-0 indicator becomes g' = (1, 256, 65,536, 2^24) on rows 0..3, at the same psi, with the same v. The trace side (cells, classes, tie row) does not change. With WF's byte range the digits of each number are unique, so the tie then pins all four digit cells of each of row 0's columns, not only their combination.

This restatement is written down, not run: this step runs no claim of either kind.

### The proof that is run

The committer's one-time session of `blocks/iop/tests/wf_world.h`, unchanged: index-mask message, WF (two lookups), BATT over the pending claims WF leaves (one per part), LIN under `TableTest::ONE_TIME` on the committed table of N (`IndexCpu`). `wf_session` and `wf_verify_view` are called as they are, on this lane's own `WfWorld`: the `LinWorld` of `lin_world()` for a 1,192 x 8,192 matrix, WF's parameters built from `wf_shape_of_units` and `wf_cut` with codes and stages sized the way `wf_toy_public` sizes them, and the first chain planned the way `wf_world()` plans it. Plans are hand-made (`BLK_PLANS_BY_HAND_FOR_A_TEST`), every round priced NOTHING: no error bound, no soundness level.

The verifier holds the table's key (root and record) and the public layout. It reads no weight.

## Where the issue's text was checked and where it was off

Checked against main and correct: the 3,288,706 / 1,666 / 3,287,040 counts and the quoted sentence (`experiments/20261121-229-qwen-m3a1-weight-side/RESULTS.md`); DESIGN section 6's sentence on the WF range proof and the 9,866,118 keys; `wf_units.h`'s two-digit rule and range; dt_bias 78,848; the conversion bound 3,584; `runs/weights-head0.json` holds the SHA-256 of M.

Off or loose:
- "exists only for upstream's Maverick layout": `wf_units.h` is written for any list of units (`wf_shape_of_units`, and templates for any layout type). What is missing on main is a Qwen list of units and a run, not a different block. So the expected result is that no interface is missing; that is the hypothesis, not yet a finding.
- "one table of about 6.6M byte cells": 6,580,744 cells hold weight digits; the matrix has 9,764,864 cells because M's rows are padded to 8,192 columns, and WF ranges all of them.
- "2^23 positions or fewer after encoding": not checked yet. With PR #231's table case (2^7 table rows of 2^6 matrix columns each, rate at most 1/4) the 1,192-row matrix would give a code length of 2^19 and 2^26 stored field elements; this is worked out from `lin_world.h`, not run, and the real figure is reported with the results. The issue's figure is not a constraint this step uses.
- Hostile case 1 ("one in_proj weight 4,096") and case 4 ("a table whose high digit makes 4,096 from in-range bytes") describe the same table if 4,096 is written in balanced digits (0, 16). They are registered below as two different tables.
- The issue asks for "its refusal line and the source line that prints it". An honest prover does not serve a table that is out of range (`wf_prove` returns false), so there is no proof to refuse. Each hostile table is therefore registered in two forms, below.

## Hypothesis

`blocks/iop/wf.h` with the unit rule of `blocks/frame/wf_units.h` can be instantiated, with no change to any existing file, for the two-unit layout N of Qwen3.8-27B layer 0, V head 0, such that the committer's one-time session (WF, BATT, LIN) verifies for the real head-0 table in 5 of 5 runs and every registered hostile table is refused.

## Metric

Per run: the verifier's verdict and its reason string (or "not served" on the prover side), the table and lookup sizes (rows, parts, planes, keys, pending claims), proof bytes, commit, prove and verify wall time, peak RSS (getrusage). All numbers measured, unreplicated, one shared host, single-threaded.

## Acceptance threshold

PASS iff all of:

1. **Instantiation.** `wf_units_fault`, `wf_fault` and `lin_fault` return null for the layout above, and the diff against the base commit touches no existing file under `blocks/`, `prover/`, `verifier/` or an existing `research/operators/` directory.
2. **Honest.** The real head-0 table: accepted in 5 of 5 runs, seeds 1..5 (commit randomness and prover randomness both follow the seed).
3. **Hostile.** For each table H1..H5, both forms give a refusal:
   - form (a), honest prover code on the hostile table: the prover does not serve (`wf_prove` returns false; no proof exists);
   - form (b), a complete proof: the hostile table is committed, and the prover computes WF, BATT and LIN's W from the honest matrix (which differs from the committed one only in the changed cells), using `wf_session`'s `spoken_of` argument. The unchanged verifier, holding the hostile table's key, must reject. The reason string and the source line that holds it are recorded.

   Tables (statements about the committed matrix; each changes one number of the real table):
   - H1: an in_proj weight is 4,096, written whole in its low cell: (low, high) = (4,096, 0) at M's row 1, column 0. Byte and number both out of range.
   - H2: an out_proj weight is -4,097, in balanced digits (-1, -16), at M's row 515, column 0. Both bytes in range; the number is out.
   - H3: a byte cell is 128: the low cell of M's row 2, column 0 is set to 128 and the high cell left as it is, so the number 128 + 256 high stays inside [-4,096, 4,095]. Only the byte is out.
   - H4: the high digit makes 4,096 from in-range bytes: (low, high) = (0, 16) at M's row 514, column 0 (the in_proj b row). Only the number is out.
   - H5: a byte cell of the four-digit unit is 128: digit 2 of the dt_bias cell (row 2 of N, column 1,665).
4. **Completeness.** Each accepted, one run:
   - the real table's extremes are inside the honest runs (the minimum and maximum matrix weight of the real head are reported; |w| <= 3,584 by the conversion);
   - C1: one in_proj weight set to 4,095 and one out_proj weight set to -4,096 (both ends of the class);
   - C2: the dt_bias cell set to 78,848; C3: set to -23,424 (the real layer-0 extremes of PR #231);
   - C4 (a control on what WF does not prove, expected ACCEPTED): the dt_bias cell's four digits all 127, the number 2,139,062,143. If it is accepted, that is the registered limit of a four-digit unit, not a finding.

A hostile form (b) that is ACCEPTED stops the lane: reported as a soundness finding, nothing fixed in this step.

## Kill criterion

Hard stop 2026-11-29T05:10:39Z (180 minutes after the lane's first state line). Stop and report a negative, with the exact place, if: the instantiation needs a change to an existing file (name the interface); a hostile form (b) is accepted; no honest proof verifies by the deadline; a process tree passes 10 GB RSS. No statement is weakened after a failure: a case that cannot be run is reported as not run.

## Runs

- Honest: n = 5, seeds 1..5, the real table. What varies: the committer's and the prover's private randomness (table tails and pads, so root and record; masks; transcript challenges; proof bytes). The verdict is expected not to vary.
- Hostile: H1..H5, forms (a) and (b), one run each, seed 1. Completeness: C1..C4, one run each, seed 1.
- Each run writes its own file once, with its UTC start time. No registered case runs before its registration is pushed.
- Debug fixture, used for all development and never registered: the synthetic matrix of `research/operators/qwen_m3a1/prepare.py synthetic` (numpy seed 9101, "head 1", no real weights), re-laid the same way. Every kind of run may be exercised on it. Its outputs are not evidence.
- Input: M (int32) of PR #231's lane, read only, its SHA-256 checked against `M_i32_sha256` in the merged `experiments/20261121-229-qwen-m3a1-weight-side/runs/weights-head0.json` before use. No weight is fetched. Committed: hashes, shapes, counts, and the integer ranges named above; never the weights.
- Concrete sizes the source does not fix (LIN's case, codes, draws, mask rows) are settled on the debug fixture and recorded in an amendment before the first registered run.
- Cores 6-7, one thread; runs over about 2 minutes of CPU or 4 GB go through the host's heavy-job gate.

## Prior art

Upstream's WF (lookup range proof on a committed matrix, LogUp-style product trees with multiplicities in bits, `blocks/iop/wf.h`) and its unit rule (`blocks/frame/wf_units.h`) are used unchanged; upstream runs them on its own model's layout and on a toy (`blocks/iop/tests/wf_test.cpp`). PR #231 committed this head's weights without a range. zkML systems that commit weights (zkLLM, EZKL, Jolt-based) range-check quantised weights by lookups as part of the circuit; nothing new is claimed about the technique. New here: only the Qwen head's list of units, the restatement rule for claims between the two layouts, and one run of the unchanged blocks at this size.

## Not in this step

No product of any kind: no in_proj, out_proj, conv, gate, norm or recurrence claim, and no claim of the in_proj lane is run or read. The PR #231 tie is restated in words and not run, so the trace-read weights' class is not connected to N here and row 0's numbers have only their byte range. No other head, layer or checkpoint. No soundness level: the plans are hand-made and unpriced, the hostile cases are single proofs by the two prover forms above, not an adversary. No hiding claim. No statement that the committed table is the advertised checkpoint. No accuracy claim. No performance claim: times are single measurements on a shared host.

## Amendments

### A1 (2026-11-29 02:55 UTC, after code and synthetic debug, BEFORE any registered run)

No registered run has been made. Everything below was settled on the synthetic debug fixture only (numpy seed 9101, "head 1"). No threshold, table or completeness case of the registration changes. One thing is added (hostile form (c)) and one limit of the registered hostile forms is stated, because the debug runs showed it.

**1. Concrete sizes (not fixed by the registration).**
- LIN's case (`LinCase`, `blocks/iop/tests/lin_world.h`): table 2^7 rows, 2^6 matrix columns per table row (k_col = 13), 1,192 matrix rows, 1 record answer, 24 drawn table columns, 1 batch, rate at most 1/4, message lengths 4,096 for the folded row, Omega and W, rows high, one request, binding tree of one leaf, 12 draws per proximity stage, masks sent ahead. Index-mask message: 2 mask rows (47 entries are taken on the chain: 2 for each of the 10 parts, plus BATT's 27).
- WF: part size 2^8 matrix rows. `bytes`: 5 parts of 2^8 places, 24 live planes (mu = 5), 9,764,864 keys read, 10,485,760 with padding. `weights`: 5 parts of 2^7 places, 23 live planes (mu = 5), 4,866,048 keys read, 5,242,880 with padding. 10 pending claims, batched by BATT. The padding key is 0 in both lookups (what `wf_shape_of_units` leaves; the toy fixture uses a non-zero one).
- Multiplicities message: message length 2^17, code length 2^20, 2 main rows, 6 mask rows of length 1,024. Stages sized by `lin_stages` as `wf_toy_public` does. The mask of the first fold rides with the message.
- Committed table of N: 128 rows, message length 76,291, code length 2^19 (2^26 stored field elements, as worked out in the registration).
- Seeds: commit randomness `TestCoins(77 + seed)`, session randomness 40 + seed. Hostile and completeness runs: seed 1.
- The lookups come from `wf_shape_of_units` and `wf_lines` (`blocks/frame/wf_frame.h`) with an empty `GroupLine`, which `wf_lines` only stores. `wf_sized` (the priced sizing of `wf_frame.h`) is NOT used: codes, stages and the plan are the hand-made ones of the test fixtures.

**2. What the debug runs showed about the registered hostile forms (synthetic fixture).**
- Form (a), all tables tried: the prover does not serve, as registered.
- Form (b), H1 to H5: a complete proof exists and the verifier rejects it, each time with "second part: a proximity test" (`blocks/iop/tests/wf_world.h`). That is LIN's own test: the claims WF leaves were computed from the honest matrix and do not hold on the committed table. **So form (b) tests that WF's claims are checked against the committed table. It does not test the lookup argument itself:** in form (b) the lookup is run on in-range keys and is true.
- Honest, C1 and C4: accepted.

**3. Added: hostile form (c), to reach the lookup.** For each table H1..H5: the hostile table is committed, the prover speaks of the hostile table (keys read from it, so the keys are out of range), and the multiplicities are those of the honest matrix. `WfCpu` cannot be asked for this (it refuses an out-of-range key), so the program has a small `WfHeavy` of its own for this form (`MixedHeavy` in `qm3a1w.cpp`: `WfCpu`'s keys of one matrix, `WfCpu`'s multiplicities of another, `LkpCpu` unchanged). It is a test input for these five tables, not a general tool.
- Debug outcome on the synthetic fixture, all five tables: no proof comes out. The prover program ends at its own check, `blocks/iop/psc.h` line 246, "psc: the round polynomial does not sum to the running claim" (signal 6).
- Registered expectation on the real table: the same stop, or a complete proof that the verifier rejects. **A prover-side stop is not a verifier rejection and is not counted as one.** It is reported in its own column. If form (c) yields a proof that the verifier ACCEPTS, the lane stops and reports a soundness finding, as for form (b).
- Form (c) does not enter the PASS condition of the registration (which names forms (a) and (b)); it is extra, reported as measured.

**4. Limit that follows, stated now so it is not discovered in the results.** With (a), (b) and (c) as above, no registered run gives the verifier a complete proof whose lookup is false. Making one needs a prover that sends sumcheck messages its own checks refuse, i.e. a forging prover; that is not written in this step. So the verifier-side rejection of a false range lookup at this size is NOT exercised here. Upstream's own WF test says the same of itself (`blocks/iop/tests/wf_test.cpp`: "No malicious prover runs in this test"). RESULTS will say this under NOT established.

**5. Issue item 3 ("its refusal line and the source line that prints it").** Reported per form: (a) the place where the prover returns without a proof; (b) the verifier's reason string and its line; (c) the prover's stop and its line.

### A2 (2026-11-29 03:32 UTC, after an interruption from outside, BEFORE any further run)

**What happened.** The registered batches `shape`, `honest` (5 runs) and `hostile` (15 runs) ran to the end. The batch `complete` (C1, C2, C3, C4, in that order) was started at 03:08:00 UTC. At about 03:09 UTC the host service that runs this lane was restarted, which ended the lane's session and the batch with it. Nothing in the batch caused it. C1 had finished: `runs/complete-C1.json` was written at 03:08:41 UTC. C2, C3 and C4 have no file. By the batch's order C2 is the case that would have been running when the cut came (inferred, not observed); no output of it exists. When the continuation instance started (03:19 UTC) no process of this lane was alive.

**State of the files, checked before this amendment.** The runs directory holds 22 files (`shape.json`, `honest-seed1..5.json`, `hostile-H1..H5-{a,b,c}.json`, `complete-C1.json`), none of them committed yet. All 22 parse; `complete-C1.json` is complete and well-formed (the same nine fields as every other run file, exit code 0, one full output line, a final newline). It is kept as it is and is NOT run again. No run file is rerun, edited or overwritten.

**What is run after this amendment is pushed.** C2, C3 and C4, by a continuation instance of the same lane, in the registered order, one run each, seed 1, with:
- the same source commit (`c6a708df3cd0bbda75edb650cd4306063da075b3`) and the same binary file the earlier runs used, SHA-256 `72701131f204de14433a9af84269948a62d1d0028e388b5d0054fb75ccb89142`. The first instance did not record the binary's hash. The continuation compiled the committed source again to a separate path with the same command and compiler (g++ 13.3.0) and got the same SHA-256, so the binary is the committed source's;
- the same input, M.i32 with SHA-256 `ac11d7b74075bcd804bdacd8f5a6d871ac86a4f21d798483f755b3661d7c050d`, checked again against the merged `weights-head0.json`;
- the same cores (6-7), one thread, through the host's heavy-job gate.

**How, and one thing the registration did not foresee.** `run_registered.py` runs a whole batch and stops at the first run file that already exists ("refusing to overwrite"). Called again for `complete` it would stop at C1 and run nothing; it would not overwrite. It is NOT changed and NOT called again. A new file, `research/operators/qwen_m3a1w/run_continuation.py`, runs only the cases of a batch that have no file, in the batch's order, by calling `run_registered.one()` unchanged, the function that wrote every other run file, so the run files have the same form. It stops before any run unless the files that exist are exactly the first cases of the batch, and `one()` still refuses an existing file. It writes one record, once, outside the runs directory (`continuation-complete.json`): which file was kept, which were run, their SHA-256 values, the binary's and the input's SHA-256. This file is new code written after the registration; it adds no case and changes no case, threshold or order.

**What does not change.** The hypothesis, the acceptance threshold, the tables, the cases and their expected outcomes. C1's result stands as measured in the first part of the batch. The lane's hard stop stays 2026-11-29 05:10 UTC.

**What this means for the evidence.** The four completeness runs were not made in one uninterrupted batch: C1 at 03:08 UTC, C2 to C4 after this amendment, with a gap in between on a shared host. Each run is its own process with its own committed table, so no state is carried from one to the next; the timings of C2 to C4 are from a later moment on the host and are not compared with the earlier ones. Whatever part of C2 ran before the cut left no output and is not evidence of anything. RESULTS states the interruption.

**If a completeness case is not accepted** (C2, C3, or the control C4): the lane stops and reports it; nothing is fixed in the same step.

### A3 (2026-12-02 09:20 UTC, after review, text and one inventory id only, NO run)

A review of the PR (at commit eb450c11) found three things in the write-up, none of them in the runs:

- Several surfaces state the verdict as "PASS" in their first sentence without its limit. None of the four registered conditions presents the verifier with a false range lookup, so the first sentence of the verdict did not say what the PASS rests on.
- The identity of the committed table was worded in places as if PR #231's commitment were reused. It is not: N is a different committed table.
- The description of one ledger metric (hostile runs accepted, of 15) did not say which of the 15 runs reached the verifier.

This step corrects that text, and changes the id of this PR's coverage inventory row from `OP-R21` to `OP-R23` (two other open PRs add an `OP-R21`). No run is added, repeated or changed. No file under `runs/` is touched. No threshold, class, table, case, count or metric value changes. The registered verdict is unchanged. Nothing above this amendment is edited.
