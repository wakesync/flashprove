# RESULTS: 20261129-238-qwen-m3a1-layer17

Issue #238. PREREG: [PREREG.md](PREREG.md) (first commit 1b5ab4e1, alone; amendment A1 committed in 1c558e60 before any registered run; amendment A2, one diagnostic run, committed in 854f6323 after the registered runs and before that diagnostic; amendment A3, text only, after the round 1 review, no run). Code: [`research/operators/qwen_m3a1l17/`](../../research/operators/qwen_m3a1l17/README.md), which includes `research/operators/qwen_m3a1/qm3a1.cpp` unchanged. Environment: [ENV.json](ENV.json).

**Verdict: PASS on all four registered conditions.** Every number below is measured, unreplicated, on one shared CPU host, at the harness's research setting. None of it is a security level.

## In plain words

At layer 17 (one of the layers the abliteration changes), the integer weight table of V head 0 is different for the stock and the abliterated checkpoint: 358,034 of its 4,874,240 entries differ (table entries including padding; the table holds 3,288,706 weights, as in PR #231), all in the rows that hold the head's out_proj columns. Committed with the same randomness, the two tables have different roots. A proof made over one checkpoint's table is refused by a verifier that holds the other checkpoint's key, in all three registered ways. Honest proofs and PR #231's whole hostile and completeness suite behave on both layer-17 tables exactly as they did on layer 0.

What the proof itself checks about the weights, though, is only row 0 (the 1,666 conv taps, gains, cA and dt_bias the trace reads), and row 0 is the same in both checkpoints. The abliteration edit lives in rows 515 to 594, which the statement binds only through the table's root (the Merkle openings that LIN reads) and LIN's proximity test, with no relation on their values. So "stock or abliterated" is decided here by which root the verifier holds, not by any check on the edited weights themselves. Which root is "the advertised checkpoint" is not this step's job (#59).

## Registered items

| item | registered | result | file | verdict |
|---|---|---|---|---|
| 1a M.i32 differs | SHA-256 differ | stock 9f9161be...abc55, abl 79eabea7...3106 | `runs/weights-layer17-stock.json`, `runs/weights-layer17-abl.json` | PASS |
| 1b K0: stock table committed twice, coin 4242 | same root | same root (4c47e27c...05d9 twice) | `runs/K0-stock-twice-coin4242.json` | PASS |
| 1c K1: stock and abl tables, same coin 4242 | different roots | 4c47e27c...05d9 vs baec7eea...0210 | `runs/K1-stock-vs-abl-coin4242.json` | PASS |
| 2 honest, stock | 5 of 5 | 5 of 5 accepted | `runs/stock-honest-seed{1..5}.json` | PASS |
| 2 honest, abl | 5 of 5 | 5 of 5 accepted | `runs/abl-honest-seed{1..5}.json` | PASS |
| 3 H1-H6 and C1-C3, stock | H rejected, C accepted | 8 of 8 H rejected, 3 of 3 C accepted | `runs/stock-case-*.json` | PASS |
| 3 H1-H6 and C1-C3, abl | H rejected, C accepted | 8 of 8 H rejected, 3 of 3 C accepted | `runs/abl-case-*.json` | PASS |
| 4 X1 abl proof under the stock key | rejected | rejected at the trace chain: "a nonce does not give the proof of work that its round asks for" (`blocks/chain/rounds.h` line 516); LIN not reached | `runs/X1-abl-proof-stock-key.json` | PASS |
| 4 X2 abl cells and table, every chain bound to the stock key's name | rejected | trace accepted; rejected by LIN, "LIN shared part" (`qm3a1.cpp` line 241); the shared chain's own reason (diagnostic D1): "the opened columns of the table do not lead to its root" (`blocks/iop/foldeq.h` line 778) | `runs/X2-abl-cells-bound-to-stock-name.json`, `runs/D1-X2-shared-part-reason.json` | PASS |
| 4 X3 stock proof under the abl key | rejected | rejected at the trace chain, same reason and line as X1; LIN not reached | `runs/X3-stock-proof-abl-key.json` | PASS |

The refusing checks for H1-H6 are the same lines as in PR #231 on both checkpoints: H1 and H1b at the trace transcript (proof-of-work nonce), H2a, H4 and H6 by "LIN second part: a proximity test" (`qm3a1.cpp` line 249), H2b, H3 and H5 by "BASE: the masked message in the proof does not satisfy the linear claim" (`blocks/iop/base_case.h` line 225). Summary of all of it: `runs/summary.json` (`all_as_expected: true`).

**Which check refuses each cross case, and what that means.** X1 and X3 are refused by the transcript, as registered: the trace chain binds the table's name in its first query, so another key changes the transcript and the recorded nonce no longer fits. That is binding to a root, not a check of weights. X1 and X3 are refused exactly as H1b is on each checkpoint. H1b checks an honest proof under a key made from the same weights committed with another coin, and it gives the same verdict fields (`accepted`, `trace_accepted`, `trace_why`, `lin_accepted`, `lin_why`) and the same reason: trace refused, "a nonce does not give the proof of work that its round asks for", LIN not run (`runs/X1-abl-proof-stock-key.json`, `runs/X3-stock-proof-abl-key.json`, `runs/stock-case-H1b-other-root-same-weights.json`, `runs/abl-case-H1b-other-root-same-weights.json`). So X1 and X3 do not react to the edit: the same refusal occurs with no edit at all.

X2 is the regrinding prover of the PR #231 review: it binds every chain to the stock name, so the transcript is consistent. Its trace is accepted, because its row-0 statement is true (row 0 is identical in both checkpoints, so the abliterated cells are also the stock table's cells). It is refused when LIN's shared part opens the drawn columns of the table: the columns the prover opens come from the table it committed itself, and they do not lead to the root the verifier holds (`runs/X2-abl-cells-bound-to-stock-name.json`, `runs/D1-X2-shared-part-reason.json`). In X2 the prover's commitment and the verifier's differ in two things at once, the table (abliterated, stock) and the committer coin (78, 991; PREREG amendment A1). No committed run of this PR separates the two. The reviewer of this PR reports a control that does (a reviewer result, not in this PR's committed files: https://github.com/wakesync/flashprove/pull/244#issuecomment-7250070696): the stock table, bound to the name of the stock table committed with coin 991, is refused by the same check with the same reason, and likewise abliterated against abliterated.

The verifier takes a particular key as input. Each other commitment tested here was refused, including one to the same weights (H1b). These observations do not establish rejection under every other key. No check in this step is shown to react to the abliteration edit. Rows 515 to 594 enter the statement only through the table's root (Merkle openings) and LIN's proximity test, and neither is a relation on the weight values.

## Reported (not part of PASS)

From `runs/compare-layer17.json` and the two weight summaries:

| quantity | expected | measured |
|---|---|---|
| head-slice SHA-256 equal: A_log, conv1d, dt_bias, in_proj_a, in_proj_b, in_proj_qkv, in_proj_z, norm | equal | equal (8 of 8; also 0 differing floats in each whole tensor) |
| head-slice SHA-256 equal: out_proj | different | different |
| differing M entries: row 0 / rows 1 to 514 / rows 515 to 594 | 0 / 0 / > 0 | 0 / 0 / 358,034 (of 655,360) |
| table entries and weights in the table | | 4,874,240 = 595 x 8,192 entries, zero padding included; 3,288,706 weights (`weights_in_table` in both weight summaries, equal to `weights_in_table` in PR #231's `experiments/20261121-229-qwen-m3a1-weight-side/runs/weights-head0.json`). Same layout; the two figures count different things |
| out_proj floats that differ, head 0's 128 columns | | 521,695 of 655,360 (whole tensor: 24,510,291 of 31,457,280) |
| of those, keep the same integer at exponent 12 | | 163,661 (31.37% of 521,695) |
| of those, integer changed | | 358,034 (68.63% of 521,695); absolute change 1 to 40, 191,861 of them by exactly 1 (histogram in the file) |
| conversion exponents, both checkpoints | | conv taps 12, gain x sqrt(128) 8, cA 7, dt_bias 12 (F), in_proj_qkv 14, in_proj_z 14, in_proj_a 14, in_proj_b 14, out_proj 12 (out_proj 12 in both: the edit did not move the exponent) |
| row-0 class (DESIGN 6.2), both checkpoints | all in class | 1,665 of 1,665 narrow cells in [-4,096, 4,095]; dt cell in [-2^17, 2^17) |
| row 0 identical across checkpoints | | yes |

**What the 163,661 counts.** In `runs/compare-layer17.json`, under `out_proj_head`: `differing_floats_with_same_integer` is 163,661, `head_floats_differing` is 521,695, and `differing_floats_with_changed_integer` is 358,034. So of the head's out_proj floats that the abliteration changes, 163,661 of 521,695 (31.37%) keep their integer at exponent 12. On those entries the abliterated checkpoint's integer table equals the stock table's, so that part of the float edit is not in the table. The count is of floats that differ and convert to the same integer. It is not the count of floats that "moved by less than one integer step", as an earlier version of this file and of the metric name said: a float can move by less than one step and still cross a rounding boundary, so the two sets are not the same. This PR's committed files do not count the floats that moved by less than one step (the reviewer's own counts are in https://github.com/wakesync/flashprove/pull/244#issuecomment-7250070696, reviewer figures, not results of this PR). Nothing here says what this does to the model's behaviour: none was measured.

Layer 17's row 0 for head 0: taps -1,368..1,424, gains 1,720..2,874, cA 19, dt_int -22,528. cA = 19 at exponent 7 keeps only 5 bits, the same precision note DESIGN 6.2 makes for layer 0's smallest cA values; it is in class, and its precision is not a question this step answers. This proof experiment covers only head 0 of layer 17. The conversion study in issue #239 (merged PR #243) counted all 48 DeltaNet layers: 0 of 1,976,832 honestly converted cells were out of class in each checkpoint ([`runs/summary.json`](../20261129-239-qwen-weight-cell-classes/runs/summary.json), `checkpoints.*.out_of_class` and the sum of `checkpoints.*.totals.*.n` within each checkpoint). That study ran no proofs.

## Measured (unreplicated, shared host, single-threaded runs on cores 0-1)

| quantity | stock (n = 5) | abliterated (n = 5) |
|---|---|---|
| commit of the table, s | median 3.579, sd 0.024, min 3.548, max 3.609 | median 3.604, sd 0.026, min 3.551, max 3.610 |
| prove (trace + LIN), s | median 0.960, sd 0.022, min 0.957, max 1.004 | median 0.969, sd 0.024, min 0.956, max 1.014 |
| verify (trace + LIN), s | median 0.109, sd 0.009, min 0.106, max 0.128 | median 0.109, sd 0.003, min 0.108, max 0.115 |
| peak RSS, KiB | median 453,204, min 453,204, max 455,256 | median 453,204, min 452,640, max 455,384 |
| trace proof bytes | median 420,952, min 420,888, max 421,144 | median 420,856, min 420,600, max 420,952 |
| LIN proof bytes | median 224,696, min 224,024, max 225,240 | median 224,216, min 222,744, max 225,048 |

Cells, product columns, log length, relations and table shape are PR #231's: 1,666 / 23,329 / 15 / 44,992, 595 x 8,192. Cross and two-table runs peaked at 808,312 KiB; H1 at 818,236 KiB. Source: `runs/summary.json`.

## Where the issue was right and where it needed care

Checked against main before registration (PREREG, first section): revisions, the stream hashes (8 equal, out_proj different), the 232 MB size and the out_proj rows 515 to 594 are as the issue says. The issue's question "is a proof made over one rejected under the other's key by the weight checks, not only by the transcript" needed one qualification, which the runs confirm: the weight checks of this statement (class and tie) only look at row 0, which is identical in both checkpoints, so they cannot refuse a cross proof. No check in this step is shown to react to the edit. X1 and X3 are refused exactly as H1b (same weights, other coin) is. X2 is refused at the table opening inside LIN, and the reviewer's control (not committed here: https://github.com/wakesync/flashprove/pull/244#issuecomment-7250070696) reports that opening refusing the same table under another coin with the same reason. The verifier refused the proof under each other commitment tested here, including one to the same weights (H1b). And "X2: v computed honestly from the abliterated table" gives the same v as from the trace, for the same reason.

## Deviations

- PREREG says "Commit only hashes, shapes, exponents, counts and the integer ranges"; the weight summaries (`runs/weights-layer17-*.json`, written by the unchanged `write()` of `qwen_m3a1/prepare.py`) and this file hold row-0 ranges, cA, dt_int and the matrix absolute maximum (3,488) of this public checkpoint, as PR #231's do. They are ranges and single cell values, not tensors.
- X2's coarse reason ("LIN shared part") did not name the refusing check; amendment A2 added one diagnostic run (D1) after the registered runs and before D1. D1 repeated X2's verdict line field for field except timings and RSS.
- `ql17.cpp` was changed once after the registered runs (the `regrind-why` mode, amendment A2); the registered runs used the binary built from commit 1c558e60. The `regrind`, `cross` and `keys` paths were not changed.
- After the round 1 review (PREREG amendment A3): the text of this file, of the operator README and of one docstring in `compare.py` was corrected, and the metric `ql17_outproj_moved_below_one_step` in `research/results.yaml` was renamed `ql17_outproj_differing_same_integer` (same value, total, source file and commit). No run was added, repeated or changed, and no code line changed.
- The heavy-job gate was used for the compiles and the two registered groups; the two fetches, the synthetic debug runs, `compare.py` and D1 ran outside it on cores 0-1 (each under 2 minutes of CPU and under 1 GB).

## NOT established

- That a verifier can tell stock from abliterated by checking weights. What it checks is a root. The edited weights (out_proj, rows 515 to 594) are bound by Merkle openings and a proximity test, with no relation on their values; nothing here computes with them.
- That any check reacts to the abliteration edit. Every refusal of a cross case here is also what a commitment to the same weights under another coin gets (H1b for X1 and X3 in this PR's run files; for X2, the reviewer's uncommitted control).
- A committed same-table, other-coin control for the table opening: the stock table against the stock table committed with another coin, bound to that name as in X2. Without it, this PR's files do not separate "another table" from "another commitment" in X2's refusal. The reviewer ran such a control and reports the same refusal reason (https://github.com/wakesync/flashprove/pull/244#issuecomment-7250070696); that run is not committed here and was not added in the text-only step of amendment A3.
- Which root is the advertised checkpoint (#59). Each verifier here simply holds one key.
- Any head computation (in_proj, conv, gates, norms, recurrence, out_proj product); the M3a-1 evidence gate of `experiments/20261109-32-qwen-m3-design/DESIGN.md` section 9 is not met.
- Any range on the matrix weights (rows 1 to 594); no Qwen WF layout.
- Any soundness level: trace at target 10 bits, LIN on the unpriced hand-made plan of `blocks/iop/tests/lin_world.h`. The hostile and cross cases are one complete proof each, not an adversary search.
- Proof acceptance for other heads or layers: #239 counted converted cells but ran no proofs.
- Hiding (v is sent unmasked); accuracy of any kind.
- Independent replication.

## Open risks

1. X1 and X3 test transcript binding only, and are refused exactly as H1b is. X2 is the only case that reaches the table opening, and that check is a hash opening against a root. This PR has no committed same-table, other-coin control for it, so X2 does not show that the opening reacts to the edit; the reviewer's uncommitted control reports the same refusal for the same table under another coin (https://github.com/wakesync/flashprove/pull/244#issuecomment-7250070696). Read "X2 is refused" as "another commitment is refused", not as "the edit is detected". A reviewer should confirm that `lin_prove_named` in `ql17.cpp` is a faithful copy of `qm3a1.cpp`'s `lin_prove` apart from the name, and that bypassing `lin_shared_prove`'s prover-side `BLK_REQUIRE` does not weaken anything the verifier relies on.
2. The cell-to-address map is PR #231's (`build()` unchanged, reviewed there for layer 0); it was not re-derived independently for layer 17.
3. Different out_proj exponents would make scale choice a further source of differences between the integer tables. Both observed exponents were 12.
