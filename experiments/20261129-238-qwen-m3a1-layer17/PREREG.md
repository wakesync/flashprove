# PREREG: 20261129-238-qwen-m3a1-layer17

Issue: #238. Lane: l17w. Date (UTC): 2026-11-29 02:25. Base commit: 02d62eb63760fcaf68f47099c70f42aba04a7707.

Research harness only, CPU only. The statement is the one of PR #231 (`experiments/20261121-229-qwen-m3a1-weight-side`, code `research/operators/qwen_m3a1/qm3a1.cpp`), unchanged in kind, moved from layer 0 to layer 17, V head 0, for both pinned checkpoints.

## Checked against main before registration (where the issue was right or wrong)

Read from the merged files at the base commit, before any code:
- Pinned revisions (`experiments/20261109-8-qwen-real-weights/fetch.py`): stock `Qwen/Qwen3.8-27B` at 37561816e66b5b9153b1b64c10968c18c1e6f4a0, abliterated `huihui-ai/Huihui-Qwen3.8-27B-abliterated` at 739e3c5b89849f6c238ce1e5b70008612ae42cdd. As the issue says.
- Merged stream hashes (`runs/stream-stock.json`, `runs/stream-abl.json`) for the 9 layer-17 `linear_attn` tensors: 8 have equal SHA-256 in both checkpoints (A_log, conv1d, dt_bias, in_proj_a, in_proj_b, in_proj_qkv, in_proj_z, norm) and `out_proj.weight` differs. Their byte sizes sum to 231,752,128 (the issue's "about 232 MB"). As the issue says.
- Layout (`research/operators/qwen_m3a1/prepare.py`): rows 515 to 594 of M hold the head's 128 out_proj columns. As the issue says.
- `qm3a1.cpp` does not hard-code layer 0: it reads any M.i32 of the 595 x 8,192 layout. `prepare.py` does (prefix `layers.0.`, stock revision only), so a new prepare script is needed; it imports `prepare.py`'s `build()` and `write()` unchanged.
- **Where the issue's framing needs a correction.** The statement of PR #231 checks the class of the 1,666 row-0 cells and their tie to row 0 of the table. Row 0 is built only from conv1d, norm, A_log and dt_bias, whose layer-17 bytes are equal in both checkpoints. So the content that the proof checks about the weights (row 0) is expected to be identical for stock and abliterated; the difference lives only in rows 515 to 594, which the statement constrains only through the table's root (Merkle openings of the table's columns) and LIN's proximity test, not through any relation on their values. The issue's question "rejected by the weight checks, not only by the transcript" can therefore only be answered by the table openings inside LIN (its shared part), not by the tie. Also, in X2 "v computed honestly from the abliterated table" equals v computed from the trace (row 0 is the same), so X2 differs from X1 only in that its trace transcript is bound to the stock table's name (the regrinding prover of the PR #231 review). The cases below are defined with that in mind.

## What this step builds

1. `research/operators/qwen_m3a1l17/prepare_layer.py`: for a chosen layer and checkpoint, fetch only that layer's 9 `linear_attn` tensors by HTTP range with the merged `fetch.py` `get()`, check each tensor's SHA-256 and byte count against the merged `runs/stream-<ckpt>.json` (mismatch stops the lane), convert with the unchanged `build()` of `qwen_m3a1/prepare.py` (DESIGN 5.0, `wb_int.py` `exponent_of`) and write M.i32 with the unchanged `write()`. A `synthetic` mode writes the debug pair (below).
2. `research/operators/qwen_m3a1l17/compare.py`: per-tensor SHA-256 of the head's slices in both checkpoints, the number of differing M entries per row band, the out_proj head-slice floats that differ and how many of those map to the same integer, and the class of every row-0 cell.
3. `research/operators/qwen_m3a1l17/ql17.cpp`: includes `../qwen_m3a1/qm3a1.cpp` unchanged (its `main` renamed by a macro before the include) and adds three modes: `keys` (commit two tables under the same committer coins and print both roots), `cross` (an honest proof over table A checked under table B's key, X1 and X3), and `regrind` (X2).
4. `qm3a1.cpp` itself is built unchanged from its path for the honest, H and C runs.

## Hypothesis

At layer 17, V head 0, the two pinned checkpoints give different integer tables (M.i32) and, under the same committer randomness, different table roots; every honest proof of the PR #231 statement verifies under its own checkpoint's key; and a proof made over either checkpoint's table is rejected under the other's key in each of X1, X2, X3.

## Metric

Per case: verifier verdict and the refusing check (trace chain reason, LIN reason, with the line in the source). Per checkpoint: SHA-256 of M.i32, conversion exponents. Between checkpoints: equality of the head-slice SHA-256 per tensor; count of differing entries of M in row 0, rows 1 to 514, rows 515 to 594; count of head out_proj floats that differ and of those whose integer is unchanged. Per row-0 cell: in or out of its DESIGN 6.2 class. Timing, proof bytes and peak RSS as in PR #231, measured, unreplicated, one shared host.

## Acceptance threshold

PASS iff all of:
1. M.i32 SHA-256 differs between the checkpoints, and K1 (both tables committed with the same committer coin 4242) prints two different roots while K0 (the stock table committed twice with coin 4242) prints the same root twice.
2. Honest proofs accepted 5 of 5 (seeds 1..5) for each checkpoint.
3. For each checkpoint, PR #231's registered cases run unchanged on that checkpoint's table: H1, H1b, H2a, H2b, H3, H4, H5, H6 rejected; C1, C2, C3 accepted.
4. X1 (honest abliterated proof checked under the stock key), X2 (proof with abliterated cells, v from the abliterated table and local targets, every chain bound to the stock key's name, LIN run on the abliterated table) and X3 (honest stock proof checked under the abliterated key) all rejected.

Reported, not part of PASS (expected values stated now): head-slice SHA-256 equal for conv1d, norm, A_log, dt_bias, in_proj_qkv, in_proj_z, in_proj_a, in_proj_b and different for out_proj; differing M entries 0 in row 0 and rows 1 to 514 and more than 0 in rows 515 to 594; every row-0 cell in class. Expected refusing checks: X1 and X3 at the trace transcript (as H1 of PR #231); X2 trace accepted (its row-0 statement is true) and LIN refused at its shared part (the table openings against the stock root).

## Negative results (registered)

- M.i32 equal for both checkpoints: the conversion erased the change at the chosen exponents; then report how many head out_proj floats differ and how many of those moved by less than one integer step. FAIL.
- Any of X1, X2, X3, H1-H6 accepted: soundness finding. Stop, report, fix nothing in this step.
- A row-0 cell of layer 17 out of its DESIGN 6.2 class: a completeness bug of the design at layer 17, reported as such (C-type honest proof then expected to fail).
- X2 refused only by a transcript check and not by a table opening: reported as "the weight checks were not reached".

## Kill criterion

Hard stop 2026-11-29T05:00Z (170 minutes after the lane's first STATE line at 02:10Z). Stop and report if: the work needs a change to any existing file under `blocks/`, `prover/`, `verifier/` or `research/operators/`; a fetched tensor's SHA-256 differs from the merged stream hash; a run passes 10 GB RSS; a hostile case is accepted. No widening or weakening of the statement after a failure.

## Runs

Honest: 5 per checkpoint, prover seeds 1..5. H1-H6, C1-C3: one run each per checkpoint, prover seed 1, exactly as `qm3a1.cpp` defines them. X1, X2, X3: one run each, prover seed 1, verifier key committed with coin 991 (as H1). K0, K1: one run each, coin 4242. What varies between honest runs: the prover's randomness only. Each run's output goes to its own file under `runs/`, written once, with its UTC start time. Debug: only on a synthetic pair (numpy seed 9101 table as "head 1", and a copy whose rows 515 to 594 are redrawn with seed 9102), never on the real tables, never kept as evidence. No registered case runs before this registration. Cores 0-1; the suite runs through the host's heavy-job gate.

## Prior art

PR #231 built this statement on layer 0 (byte-identical in both checkpoints, PR #68 A3). PR #68 found the 70 changed tensors (2 per layer, 17 to 51) and the near rank-1 change on 3 sampled tensors. DESIGN.md of `experiments/20261109-32-qwen-m3-design` sections 6.2 and 10 state that only a block in 17 to 51 can tell the checkpoints apart. Weight commitments in zkML (zkLLM, EZKL, Jolt-based systems) identify a model by a commitment root; what is new here is only measuring, on one real changed head, whether this fork's committed-table statement and its conversion keep the abliteration edit visible.

## Not in this step

No head computation (no in_proj, conv, gates, norms, recurrence, out_proj product). No range on the matrix weights (rows 1 to 594 bounded by nothing; the WF draft is out of scope). No other layer or head. No manifest that says which root is the advertised checkpoint (#59): a verifier here simply holds one key. No soundness level: the trace runs at the research setting (target 10 bits) and LIN on the unpriced hand-made plan of `blocks/iop/tests/lin_world.h`, as in PR #231. The hostile cases are one complete proof each, not an adversary search.

## Amendments

### A1 (2026-11-29 02:29 UTC, after code, synthetic debug and the two fetches, BEFORE any registered run)
Concrete choices the code makes that the registration did not fix. None changes the statement, a threshold or a case.
- Fetches done (02:21 to 02:25 UTC): all 9 tensors of each checkpoint matched the merged stream SHA-256 and byte count. The two M.i32 files were written by `prepare_layer.py real`; only their SHA-256 and the summary (exponents, ranges) were looked at before this amendment. No proof, key or comparison has been run on them.
- `ql17.cpp` modes: `keys A B coin` commits A then B with the same `TestCoins(coin)` seed each and prints both roots. `cross A B name` is `qm3a1.cpp`'s `run_case` with cells and table from A, verifier key from B committed with coin 991 (exactly how H1 is built). `regrind A B name` (X2): table A committed with coin 78 (as `run_case` at seed 1), table B with coin 991; the trace is sized and proved with B's name (root and record) in its first query, cells from A's row 0, v from A's row 0 (`VFrom::TABLE`) and local targets; LIN is proved on A's index with B's name in all three chains, calling `lin_shared_prove_on_shape` directly (the wrapper `lin_shared_prove` refuses a keeper whose root differs from the named one; that is a prover-side guard). The verifier is `qm3a1.cpp`'s, holding B's key.
- Synthetic debug (seed 9101 pair, never registered, outputs not kept): keys with equal tables gave equal roots and with different rows 515 to 594 different roots; cross was refused by the trace transcript; regrind was accepted by the trace and refused by "LIN shared part"; an honest proof verified.
- Runner `research/operators/qwen_m3a1l17/run_registered.py`, two groups through the heavy-job gate on cores 0-1: group stock (K0, K1, stock honest 1..5, stock H1 to C3), then group abl (abl honest 1..5, abl H1 to C3, X1, X2, X3). `compare.py` runs once after them.
- qm3a1.bin is built from `research/operators/qwen_m3a1/qm3a1.cpp` with the flags of its README; ql17.bin from `ql17.cpp` with the same flags.

### A2 (2026-11-29 02:40 UTC, after all registered runs, before the run it covers)
X2 was rejected with lin_check's coarse reason "LIN shared part" (`runs/X2-abl-cells-bound-to-stock-name.json`). That string does not say whether the refusing check was the table openings against the stock root (a weight check) or an earlier transcript or message check, which is what the registration asked to report. One added diagnostic run, D1: `ql17.bin regrind-why` repeats X2 exactly (same tables, coins, seed; the verdict line must equal X2's) and then replays lin_check's steps up to the end of LIN's shared part with a copy that returns the shared chain's own first reason (`VerifierRounds::why()`). It is a diagnostic, not a registered case and not part of PASS; it changes no threshold, no case and no run file. Output `runs/D1-X2-shared-part-reason.json`, written once.

### A3 (2026-11-29 03:36 UTC, after the review of the write-up at f836d01d; text only)
A review of this PR (https://github.com/wakesync/flashprove/pull/244#issuecomment-7250070696) found two statements in the write-up that say more than the runs show. This step corrects text and one metric name. No run is added, repeated or changed, and no run file is touched. No code line changes (one docstring in `compare.py` is reworded). No threshold, class, case or count changes. The verdict is unchanged: PASS on the four registered conditions.
- The count label. The 163,661 in `runs/compare-layer17.json` (`out_proj_head.differing_floats_with_same_integer`) is the number of differing head out_proj floats that keep the same integer at exponent 12. The write-up also called it the floats that "moved by less than one integer step". That is a different set, and this experiment did not count it. The label is corrected in RESULTS.md, in the operator README, in the `compare.py` docstring, and in the metric name in `research/results.yaml` (`ql17_outproj_moved_below_one_step` becomes `ql17_outproj_differing_same_integer`; value, total, source file and commit stay the same). The registered negative-result line above ("how many of those moved by less than one integer step") stays as registered: that branch did not occur, and the quantity the script counts is the one named in "What this step builds" item 2 and in "Metric" (differing floats that map to the same integer).
- What the cross cases show. RESULTS.md credited X2's refusal to the abliterated columns and called the table opening the only check that sees the edit. The committed runs support less. X1 and X3 are refused exactly as H1b (same weights, other coin) is. A proof is bound to one commitment, and any other commitment refuses it. No check in this step is shown to react to the abliteration edit. The sentences are rewritten to say that. The reviewer's control (the same table under another coin, refused at the table opening with X2's reason) is not committed here: it is cited as a reviewer result, and a committed control of that kind is listed under NOT established. It is not run in this step.
- One note is added to RESULTS.md on the denominator 4,874,240 (table entries including padding; the table holds 3,288,706 weights, as in PR #231).

### A4 (2026-12-02 09:16 UTC, after the second review; text only)
The [second review](https://github.com/wakesync/flashprove/pull/244#issuecomment-7308756046) found four statements that say more than the runs show. This amendment and the corrections to the results and coverage record change text only. No run is added, repeated or changed. No threshold, class, case or count changes. The registered verdict remains PASS on all four conditions.

In A3, “any other commitment refuses it” means that each other commitment tested here was refused, including one to the same weights. The verifier takes a particular key as input; the observed refusals do not establish that every other key would refuse the proof.
