# PREREG: 20261202-263-sink-denominator

Issue: #263. Lane: sink263 (CPU, synthetic numbers only; no weights, no proof, no verifier change). Date (UTC): 2026-12-02T12:40Z (the commit time is the record). Base commit: f494736991fb0755994226342e5d6569acb72554 (main).

This file is the first commit of the experiment, alone, before any experiment code. Review class B: everything this step adds lives in this directory, plus the generated ledger files.

## What was read before this file

Issue #263 and issue #253 (for the Inkling pin). Two outside sources, read as text only through the Hub and GitHub raw endpoints, never run or imported:

- `deepseek-ai/DeepSeek-V4.1-Flash@314113f8a7dadb388215396ba5fbee2c610a04d6`: `inference/model.py` (sha256 e5decd76fe70fd56ef2f10124d245c6f64fb6a0003cc9068a1d3182a168b8d2d) and `inference/kernel.py` (sha256 1236c3507019ed176f5dba5e04bcea58867cf654818c6cf138ed4845398c2455). The pinned revision resolves; at 12:25Z the repository's current head was the same commit.
- `huggingface/transformers@6173a2f679ff4ed393afc499aefc569da7e68bc1`: `src/transformers/models/inkling2_loop/modeling_inkling2_loop.py` (sha256 1c8e65b45a11c13ecad86c088105acd5e4567123ef6599844a95912d242e9f28).

No weight byte, config or tokenizer file was fetched. On main: `research/results.yaml` (row format), `experiments/20261202-253-inkling-contract/ENV.json` and the first 60 lines of `experiments/20261129-241-qwen-attn-rescue-rule/PREREG.md` (layout only).

## Where the issue text was checked against its sources

- DeepSeek, `inference/model.py` line 640: `self.attn_sink = nn.Parameter(torch.empty(self.n_local_heads, dtype=torch.float32))`, one float32 per local head, constant over queries. Lines 781 and 1069 pass it to `sparse_attn`. `inference/kernel.py` `sparse_attn_kernel` (lines 310 to 389): the running maximum `scores_max` is taken over the gathered key scores only (masked indices -1 get score minus infinity before the max), and after the key loop `sum_exp[i] += T.exp(attn_sink[i] - scores_max[i])`, then `acc_o /= sum_exp`. So the sink adds mass to the denominator once and nothing to the numerator: as the issue says. Two differences from the issue's rule, recorded, not repaired: (a) DeepSeek does NOT include the sink in the maximum; mathematically the ratio does not depend on which shift is used, so this affects only the integer rule's rounding, which is exactly what is under test; (b) a row with no valid key keeps `scores_max = -1e30`, so its sink term underflows to 0 and the output is 0 (the comment says so), whereas the exact real-valued definition gives 0 too (no value mass). The issue's rule with the sink in the maximum also returns 0 for such a row. No DeepSeek constant enters the proposed rule.
- Inkling: the commit `6173a2f6` exists; its own diff only touches a test file (message "update tests") and it is a commit of transformers PR #51050 (final head 430050f6, merged 2026-11-21). The modeling file is byte-identical at both commits. `eager_attention_forward` lines 132 to 135: `combined_logits = torch.cat([attn_weights, sinks], dim=-1).float()`, softmax over the combined row, then `[..., :-1]` drops the sink column before the matmul with values. That is "one extra logit per query with a zero value", the extra zero-valued slot of the issue. The mask is added to the key logits before the concatenation, so masked keys are excluded before the softmax maximum, and the sink is inside the softmax (and so inside its maximum). Lines 569, 619, 662 and 710: `sinks = self.sink_proj(hidden_states)...`, a bias-free linear projection of the query position's hidden state, one sink per head per query token. So the issue's "per-token sink projection" is in the pinned file.
- "Matrix row S is common; row I1c is not": I did not locate rows named S or I1c in `docs/` by a grep of the working tree; this sentence of the issue's motivation is NOT checked and nothing below depends on it.
- The issue's rule constants (Q8 logits in [-2048, 2048], Q12 values in [-4096, 4096], table `roundHalfUp(65536 * exp((logit - max) / 256))`, ties to even at the output) are a proposal of the issue, not taken from either source; neither source says anything about integer precision. Nothing found in the sources changes the question.

## Definitions (fixed now)

**Inputs of one query row.** Integers `L_j` in [-2048, 2048] (Q8 logits: real logit `L_j / 256`), a mask bit per key (1 = legal), value vectors `V_j` of `dv` integers in [-4096, 4096] (Q12: real value `V_j / 4096`), and one sink integer `S` in [-2048, 2048]. A fixture is a list of query rows sharing its values and its `dv`.

**Profiles.** DS (DeepSeek-style): every row of a fixture uses the same `S`. INK (Inkling-style): each row carries its own `S_q`. Lengths are synthetic key counts, not DeepSeek's compressed attention.

**Candidate rule R (the only rule).** `M = max(max over legal j of L_j, S)`. For each legal j, `w_j = T[M - L_j]`, and `w_s = T[M - S]`, where `T[d] = roundHalfUp(65536 * exp(-d / 256))` for integer `d` in 0..4096. `N = sum over legal j of w_j * V_j` (per coordinate), `D = sum over legal j of w_j + w_s`. Output `y_int = round_half_even(N / D)` computed exactly in integers (floor division with remainder, ties to even), as a Q12 integer. No epsilon, no clamp, no second precision, no change of grid. The candidate builds `T` with mpmath (already installed, version 1.3.0) at 60 digits, checks every entry's fractional part is more than 1e-30 away from one half (d = 0 is the exact integer 65536), and checks the table is identical when rebuilt at 100 digits; if either check fails, STOP.

**Accumulator width.** Before running, the script checks the static bound `|N| <= n_max * 65536 * 4096` and `D <= (n_max + 1) * 65536` with `n_max = 1024`, which is `2^38` and below `2^27` respectively, against a signed 64-bit accumulator (bound `2^63 - 1`); at runtime every partial sum is checked against the same bound. Failure = STOP.

**Oracle O.** A separate module that imports only the Python standard library `decimal` and the raw fixture data. For each row it builds its own list of legal keys from the mask bits, appends one extra slot with logit `S` and value 0 in every coordinate, and evaluates `sum_k exp(L_k / 256) * (V_k / 4096) / sum_k exp(L_k / 256)` directly, without a maximum shift, without the table and without any intermediate of the candidate. It runs at 50 and at 100 significant digits; stability requires the two to differ by at most 1e-45 on every coordinate, else STOP.

**Error.** For each coordinate, `err = |y_int / 4096 - y_O100|` in real value units (one Q12 step is 1/4096, so the bar 1/1024 equals 4 Q12 steps). The issue's "1/1024 in value units" is read as real value units: in Q12 units the final rounding alone would exceed it.

**Fixtures (frozen in `fixtures.py`, identical inputs for every arm).** For each profile:
- A1 tie anchor: one legal key `L = 0`, `V = 4096`, `S = 0`. Hand value: `y_int = 2048` (exactly 1/2; not 4096).
- A2 multi-key tie anchor: three legal keys `L = 0`, `V = 4096, 4096, -4096`, `S = 0`. Hand value: 1024 (exactly 1/4).
- A3 power-of-two anchor with a masked large logit: keys `L = 0, 0, 2048` with the last masked, `V = 3072, -1024, 4096`, `S = 0`. Hand value: `(3072 - 1024) / 3 = 682.67`, so 683. Real value 2048/12288 = 1/6; hand rounding 683.
- F1 zero-logit ties with one and with several keys (rows of 1, 2, 5 and 8 legal keys at `L = 0`, mixed values, shorter rows padded with masked keys; INK rows use `S = 0, 0, 512, -512`, DS uses `S = 0`).
- F2 dominant sink: keys in -400..400; DS `S = 2048` on every row; INK rows `S = 2048` and `S = 1024`.
- F3 weak sink: `S = -2048` with keys in 0..512.
- F4 cancelling signed values: pairs `+v, -v` at equal logits plus one unpaired small value.
- F5 masked large logit: one masked key at `L = 2048` among keys at or below 0, `S = 100` (DS) or per-row sinks (INK).
- F6 asymmetric sequence: four rows with the same keys; INK sinks `-2048, 1500, 0, 2048`; DS sink 600 for all rows. Reusing row q-1's sink at row q changes the INK result.
- BANK-128 and BANK-1024: one dominant sink `S = 2048` (INK rows: `S = 2048` and `S = 2000`) against 128 or 1,024 legal keys, all values 4096, two rows each: row "edge" with every key at `d = M - L = 3017`, and row "spread" with `d_j = 2700 + (37 * j) mod 601` for key index j (keys spread over 2700..3300), each key's logit `L_j = S - d_j`.
- MIX: five fixed seeds per profile (DS 26301..26305, INK 26311..26315), stdlib `random.Random(seed)`: 4 rows, 64 keys, `dv = 4`, logits and values uniform over their full ranges, each key masked with probability 0.2 (a row may have no legal key; then `D = w_s > 0` and the output is 0), DS one uniform sink per fixture, INK one per row.
- Debug fixture (NOT registered, used only to debug code before the registered runs): seed 99001, same generator as MIX.

**Negative controls (variants of R, same inputs, same oracle).** C1 drop the sink: the sink is left out of the maximum and the denominator. C2 sink with a real value: `w_s` also enters the numerator, times the value vector of the first legal key of the row (zero vector if none). C3 stale sink: row q uses the sink of row q-1 (row 0 unchanged). For DS, C3 equals R by construction (constant sink); this is reported as such and not counted as a detection.

## Hypothesis

H: rule R gives every coordinate of every registered fixture within 1/1024 (real value units) of the 100-digit oracle, at both profiles and both bank lengths, with the three hand anchors exact, and each of C1, C2 (both profiles) and C3 (INK) makes at least one named check fail. H is false if any coordinate errs by more than 1/1024, if an anchor differs from its hand value, or if a control is not detected.

Disclosed before any code: by hand arithmetic on the definitions (not by running anything), `65536 * exp(-3017/256)` is about 0.4987, so every key of the BANK "edge" rows gets weight 0 while its real weight is about 0.4987 against the sink's 65536. For 1,024 keys of value 1 that predicts a real output near `1024 * 0.4987 / (65536 + 510.7)`, about 0.0077, against a candidate output of 0: an error about 8 times the bar. For 128 keys the same estimate is about 0.00097, just under 1/1024 (0.000977). So the author expects R to FAIL at BANK-1024 "edge" in both profiles. This is the issue's registered negative ("small rounded exp weights can add up"), not a design choice made after a run; the row is kept as the issue asks.

## Metric

- Per coordinate: `y_int`, `y_O50`, `y_O100`, `err`, `D`, `M`, and the operands of the row.
- Maximum `err` per profile and per fixture group (anchors, F1..F6, BANK-128, BANK-1024, MIX), the first failing coordinate in registered order (profile DS before INK, fixtures in the order above, rows, coordinates) with its operands and denominator.
- Per control and profile: the number of coordinates over the bar and the named checks that fail (`anchor:<id>`, `tol:<fixture>/<row>/<coord>`).
- Counts: coordinates, rows, oracle stability maximum, minimum `D`, largest `|N|` seen.
- Determinism: SHA-256 of each run's canonical result record (timing fields excluded).

## Acceptance threshold

PASS iff all of: the table guard and the width check pass; every `D > 0`; oracle stability at most 1e-45 everywhere; A1, A2, A3 equal their hand values in both profiles; every coordinate `err <= 1/1024` in both profiles; C1 and C2 each detected in both profiles and C3 detected in INK, where detected means at least one anchor or tolerance check fails under the variant; five registered runs give the same record hash.

FAIL iff the comparisons ran and any coordinate errs by more than 1/1024, or an anchor differs, or a control is not detected. The first failing input and its profile are reported. A FAIL on BANK-1024 is a FAIL of the candidate as registered; nothing is retried with another precision.

STOP (no verdict on H) iff the table guard, the width check, `D > 0` or oracle stability fails, or the code cannot be built before the deadline. A stop before the comparison ran is not a rejection.

Both outcomes are publishable and get the same row.

## Kill criterion

Hard stop at 14:22Z (120 minutes after the lane's first state line), whatever the state; partial or negative write-up then. One run takes seconds of CPU; if a single run exceeds 10 minutes of wall time, stop it by pid and report STOP.

## Runs

Five registered runs, separate processes, `taskset -c 0-1`, outputs `runs/run-1.json` .. `runs/run-5.json`, each written once with its UTC start time, never modified. The computation is deterministic: the five runs test determinism only, not variance or replication. Before them, code is debugged only on the debug fixture (seed 99001) and on unit tests of helpers with inputs not in the registered set; no registered fixture is evaluated, by any arm, before run 1. `runs/summary.json` aggregates the five. Nothing is excluded.

## What could make this fail, and on which observable that does not depend on the code under test?

The rule can fail because rounding each exp weight to an integer loses up to half a unit per key, and many keys whose true weights sit just under one half all round to zero while their true mass is not small next to the sink. The observable that does not depend on the candidate is the oracle's direct real-valued weighted mean computed in decimal at 100 digits, with stability checked at 50, plus the hand anchors written in this file (1/2, 1/4, 683). The size of the expected BANK-1024 failure is also fixed above by hand arithmetic before any code. The candidate's integers are only ever compared against these.

## Prior art

- DeepSeek-V4.1-Flash `inference/kernel.py` `sparse_attn_kernel`: online softmax with one learned float32 sink per head added to the denominator after the key loop (constant sink; maximum over keys only).
- transformers PR #51050 Inkling2 `eager_attention_forward`: sink concatenated as an extra logit with zero value, softmax, sink column dropped; sinks projected per token.
- Attention sinks as extra softmax mass: StreamingLLM (Xiao et al. 2023, "Efficient Streaming Language Models with Attention Sinks") and the "off-by-one" softmax proposal (softmax with a +1 in the denominator, Miller 2023); gpt-oss style learned per-head sink logits.
- Integer softmax in zkML: zkLLM (tlookup-based exp tables with fixed-point scaling), EZKL lookup-based nonlinearities; on main, the FlashProve integer attention lane (`experiments/20261113-176-qwen-int-attn/`) uses a fixed-point exp table with a softmax shift.
- New here: a single integer denominator rule with a sink slot checked at both a constant and a per-query sink against an independent high-precision oracle, with a near-underflow bank and three sink-specific negative controls.

## What is NOT in this step

No lookup or proof of the table, no computation or authentication of any logit, no learned or projected sink weights (sinks here are synthetic integers), no source masking, no DeepSeek compression or top-k selection, no native runtime equivalence, and no full attention layer, value projection or output projection. Nothing under `research/operators/`, `prover/`, `scripts/` or CI changes. A PASS would say only that rule R, at these synthetic fixtures, stays within 1/1024 of the real-valued sink-weighted mean; a FAIL says that rule R as written does not, at the first failing input reported.

## Amendments

(empty at registration)

### A1, 2026-12-02T12:41Z (`date -u` read 12:40:47Z), committed with the code and before run 1

Code exists (`fixtures.py`, `candidate.py`, `oracle.py`, `run.py`, `test_helpers.py`). One debug run on the debug fixture only (seed 99001, output kept outside the repository; no registered fixture was evaluated): table guard passed (first zero weight at d = 3017, as the hand estimate above used), width check passed, oracle stability 4.1e-50.

Additions to reporting, no bar moved: (1) Because the PREREG already expects R itself to fail at BANK-1024, a control could be counted "detected" only through that same failing check. The registered detection definition is unchanged (at least one anchor or tolerance check fails under the variant), and each control is ALSO reported with the number of failing checks that do NOT fail under R (`detected_beyond_R`); RESULTS states both. (2) Under C1, a row with no legal key has an empty denominator; the code reports D = 0 and no output for that coordinate and counts it as a failed tolerance check of the variant (C1 only; R and the other variants always have the sink weight, at least 1, in D). (3) In the debug fixture the DS and INK generators happen to draw the same first row (same seed, same draw order); the registered seeds differ per profile, so this does not apply to registered fixtures.

### A2, 2026-12-02T13:31Z (`date -u` read 13:31:45Z), post-review, committed alone before any supplement code

Written after the class B review of PR #268 at f578235d (PR comment 7346551506, item 2). Nothing above this entry is changed.

**The gap.** The Metric section promised, per coordinate, `y_O50`, `y_O100` and the operands of the row. The registered run files (`runs/run-1.json` .. `runs/run-5.json`) do not hold that: `run.py` uses the 50-digit value only for the stability maximum and does not store it, and it stores the 100-digit value as `"%.30e" % value`, which converts the Decimal to a binary64 float before printing (so the stored A3 oracle starts `1.666666666666666574e-01`, not the decimal expansion of 1/6). Operands are stored in full only for the first failing coordinate. The tolerance comparison itself used the full Decimal, so no verdict depends on this.

**What stands.** The five registered runs, `runs/summary.json` and the registered verdict (FAIL at BANK-1024) stand as they are. They are not repeated, modified or regenerated.

**One post-review supplement, registered now.** A new script `supplement_oracle_precision.py` in this directory (new file name; `candidate.py`, `fixtures.py`, `oracle.py`, `run.py`, `summarise.py` are not changed). It imports only the unchanged `fixtures.py` and `oracle.py` and the Python standard library. It never imports or calls the candidate rule or any control variant and decides no bar. For every registered fixture (`fixtures.registered()`), row and coordinate it calls `oracle.oracle_row` at 50 and at 100 significant digits and writes ONE new file, `runs/post-review-oracle-precision.json` (written once, refuses to overwrite, with its UTC start time, labelled post-review and not part of the five registered runs). The file is keyed by profile, fixture id, row and coordinate, carries each fixture's SHA-256 (canonical JSON of the fixture dict, sorted keys, compact separators) and the whole-set hash computed the same way as `run.py` does, holds the operands once per fixture (values) and once per row (logits, mask, sink), and holds both oracle values as lossless decimal strings (`str` of the Decimal at its computing precision).

**The supplement's own acceptance check, fixed now, before its code exists.** (a) The whole-set fixture hash must equal `fixtures_sha256` stored in `runs/run-1.json`. (b) The number of coordinates must be 234. (c) For every coordinate, the new 100-digit value converted to binary64 (`float(Decimal)`) must equal the binary64 value of the oracle string stored for that coordinate (rule R records) in each of `runs/run-1.json` .. `runs/run-5.json`. The result is reported as PASS (all three hold) or MISMATCH with the count and the first mismatching key. A mismatch is reported as such: it is not repaired, and nothing is rerun to make it fit. The 50 versus 100 digit maximum difference is reported as a descriptive number only (the registered stability check is the one in the registered runs).

**Run.** ONE run, through the host gate `fp-heavy.sh`, on CPU cores 10-13 (`taskset -c 10-13`). No other run of the supplement on registered fixtures before that run; if the run fails to complete, the failure is reported, not retried silently.

### Errata after the class B review, 2026-12-02T13:35Z (`date -u` read 13:34:59Z), appended after the registered runs

Written after the review of PR #268 at f578235d (PR comment 7346551506, items 1 and 3). They correct and qualify text above; they move no bar, change no fixture and no registered number, and the registered verdict (FAIL at BANK-1024) stands. Nothing above is edited.

**E1, what was fixed before code and what only in the code commit.** The first commit (bb5a98b, this file alone) fixed: the definitions of R, the oracle, the error and the bar (1/1024 in real value units); the three hand anchors A1, A2, A3 with every operand and their hand values (2048, 1024, 683); the BANK fixtures completely (edge distance d = 3017, the spread formula `2700 + (37 * j) mod 601`, the two lengths 128 and 1,024, the sinks 2048 and, for INK row 1, 2000, every value 4096); the predicted outcome (FAIL at BANK-1024 edge in both profiles, BANK-128 just under the bar); the MIX seeds, sizes, ranges and mask probability; and for F1 to F6 only the descriptions in the Definitions list (sinks for F1, F2, F5 DS and F6; key ranges for F2 and F3; the structure of F4 and F5). The remaining handwritten operands of F1 to F6 (value vectors, individual key logits, the masked padding logit 1000 of F1, the F4 and INK F5 sinks) and the MIX draw order (values key-major, then the DS sink, then per row the INK sink, 64 logits and 64 mask draws) were fixed only in the code commit (df50d41, `fixtures.py`), which also carried amendment A1, before run 1.

**E2, F3 departs from its registered description.** The Definitions list says F3 has `S = -2048` with keys in 0..512. In `fixtures.py` (unchanged) F3 is: values `[1234, -4096], [4096, 4096], [-777, 12], [-4096, 3500], [9, -9]`; row 0 logits `0, 100, 256, 512, 37`, all legal; row 1 logits `512, 512, 0, -1, 3`, all legal. Sinks: DS `-2048` on both rows; INK `-2048` on row 0 and `-1500` on row 1. So row 1 has a key at -1, outside 0..512, in BOTH profiles, and the INK row 1 sink is -1500, not -2048. F3 is not repaired and no number is substituted; its registered results are reported as run. Checked in the committed files: no BANK row and no hand anchor depends on F3. `fixtures.py` builds every fixture as a separate dict with its own values and rows; in `run.py` the oracle is called once per row of one fixture, the candidate is called once per row with only that row's operands, and the stale sink of control C3 is taken from the previous row of the SAME fixture (`f["rows"][ri - 1]`). Rule R has no tolerance failure in F3 (the four failures listed in `runs/summary.json` `tol_failures_R` are all BANK-1024). F3's coordinates are among the checks counted for every control.

**E3, correction to the DeepSeek note in "Where the issue text was checked", item (b).** That sentence says that for a row with no valid key the sink term "underflows to 0". That is wrong. In the cited kernel (`inference/kernel.py` at the pinned revision, lines 352 to 355 and 383 to 385, re-read as text after the review, file hash unchanged) `scores_max` is filled with -1e30, and after the key loop `sum_exp[i] += T.exp(attn_sink[i] - scores_max[i])`. For an ordinary finite sink and a running maximum of -1e30, the exponent `attn_sink - scores_max` is very large and positive, not negative, so the sink term does not underflow. The source comment (lines 352 and 353) says such a row yields an all-zero OUTPUT; it says nothing about the sink weight. The conclusion that matters here is unchanged: such a row's output is 0 in the kernel, in the exact real-valued definition and in R. Nothing in the experiment depends on this sentence.

**E4, correction to amendment A1, point (2).** A1 says "R and the other variants always have the sink weight, at least 1, in D". That is wrong as stated: under R the term with the largest logit among the legal keys and the sink gets weight `T[0] = 65536`, and that term is not necessarily the sink. When the maximum is a key at distance 3017 or more above the sink, the sink weight `T[M - S]` is 0. This happens on 15 registered rows under R, counted from the committed `runs/run-1.json` (rows of rule R records whose `M - sink` is at least `table_guard.zero_from_d` = 3017): DS MIX-26302 rows 0 to 3, DS MIX-26303 rows 0 to 3, DS MIX-26304 rows 0 to 3, INK MIX-26311 row 2, INK MIX-26312 row 0, INK MIX-26314 row 1. The conclusion of A1 point (2) still holds for R, C2 and C3: D is at least 65536 whenever the row has a legal key or a sink in the maximum, because the maximum term itself has weight 65536 (`runs/summary.json` `min_D_R` = 65,536).

**E5, dateline.** The header says "Date (UTC): 2026-12-02T12:40Z"; the commit of this file (bb5a98b) is at 12:37:23Z. For order, use commit ancestry and the recorded run start times, not the dateline.
