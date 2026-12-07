# Qwen M3a-1 weight table in WF units: a range proof on one head's matrix weights (issue #237, research only)

Registration and results: [`experiments/20261129-237-qwen-wf-head-table`](../../../experiments/20261129-237-qwen-wf-head-table/). CPU research harness, not a serving protocol. No existing file is changed: the code includes `blocks/` as it is on main.

## Result in one paragraph

PASS on the four registered conditions, none of which puts a false range lookup in front of the verifier: the hostile refusals are the honest prover declining to serve (form a) and LIN's test on the committed table (form b), not the range lookup, and form (c) stops inside the prover. Measured, unreplicated, one shared CPU host ([RESULTS.md](../../../experiments/20261129-237-qwen-wf-head-table/RESULTS.md)): the layout below needs no change to `blocks/`; 5 of 5 honest proofs on the real head-0 table verified; the honest prover code served none of the 5 hostile tables; the 5 complete proofs that spoke of the honest matrix against a hostile table's key were rejected; 4 of 4 completeness cases were accepted, one of them the control that shows a four-digit number has no range. **Not shown: that the verifier rejects a proof whose range lookup is false.** No run puts such a proof in front of it (see "What is not covered"). The batch of completeness runs was interrupted from outside after its first run and finished later; RESULTS says how.

## What is proved

For V head 0 of layer 0 of the pinned stock Qwen3.8-27B, the 3,288,706 integer weights of [`research/operators/qwen_m3a1`](../qwen_m3a1/README.md) (matrix M, 595 x 8,192) are stored digit by digit, as signed bytes, in a matrix N of 1,192 x 8,192 cells, and N is committed as its own table (`blocks/iop/index_cpu.h`). **N is a different committed table from PR #231's.** PR #231's commitment is not reused; N's root changes with the commit seed (`TestCoins(77 + seed)`). No proof ties N to PR #231's table or to any claim of PR #242: the tie is written down ("How a claim on M is restated on N" below) and checked outside the proof, cell by cell, by `relay()` when N is built.

| rows of N | unit (`blocks/frame/wf_units.h`) | holds |
|---|---|---|
| 0..3 | four digits | M's row 0 (the 1,666 trace-read weights: taps, gains, cA, dt_bias): M[0][c] = N[0][c] + 256 N[1][c] + 65,536 N[2][c] + 2^24 N[3][c] |
| 4..1,191 | two digits | M's rows 1..594 (in_proj and out_proj): M[r][c] = N[3 + r][c] + 256 N[597 + r][c] |

Digits are balanced (each in [-128, 127]).

The committer's one-time session of `blocks/iop/tests/wf_world.h` runs on that table, unchanged: index-mask message, WF (`blocks/iop/wf.h`) with the two lookups that `wf_shape_of_units()` derives from the units, BATT over the claims WF leaves, LIN under `TableTest::ONE_TIME`. Acceptance is meant to show, for the matrix that LIN's test pins:

1. every cell of N is in [-128, 127] (lookup `bytes`, all 1,192 rows);
2. every number of the two-digit unit is in [-4,096, 4,095] (lookup `weights`): the 3,287,040 matrix weights of the head, and the padding numbers of their rows.

## What the verifier recomputes

It derives the units, the lookups, the parts and the plan from the public layout, binds the table key it holds (root and record) into the first chain, and runs `wf_verify_view()`: the index-mask message's sample, WF's lookups and proximity test, BATT, then LIN's three chains and the binding path. It reads no weight.

## How a claim on M is restated on N

A LIN claim on M, `<g (x) eq(psi, .), M> = t`, is the claim `<g' (x) eq(psi, .), N> = t` with the same psi and t, g'[3 + r] = g[r] and g'[597 + r] = 256 g[r] for rows 1..594, and g'[q] = 256^q g[0] for q = 0..3. `relay()` in `qm3a1w.cpp` checks the underlying identity cell by cell when it builds N. No such claim is run here: not the tie of `qwen_m3a1`, and no in_proj claim.

## What is not covered

- **Row 0's numbers have no range beyond four bytes each.** `wf_units.h`: "Numbers stored in four digits get no range". The completeness control C4 commits dt_bias = 2,139,062,143 (four digits of 127) and is expected to be accepted. The trace-read weights' class lives in the trace (`qwen_m3a1`), and the tie that would connect it to N is restated above, not run.
- **No verifier-side test of a false lookup.** The hostile runs are: (a) the honest prover code on an out-of-range table, which serves no proof; (b) a complete proof whose WF speaks of the honest matrix while the table committed is the hostile one, which tests that WF's claims are checked against the table, not the lookup; (c) keys from the hostile table with the honest matrix's multiplicities, where the prover program stops at its own sumcheck check and no proof exists. A proof with a false lookup would need a forging prover, which is not written.
- No soundness level. The plans are hand-made (`BLK_PLANS_BY_HAND_FOR_A_TEST`, `BLK_TESTED_TABLE_FOR_A_TEST`), every round priced NOTHING, sizes chosen by hand, not by `wf_sized()`.
- No product: no in_proj, out_proj, conv, gate, norm or recurrence. No other head, layer or checkpoint.
- That padding cells are zero. That the table is the advertised checkpoint (the root is whatever the committer made; M's SHA-256 is checked against the merged `weights-head0.json` before the runs, outside the proof).
- Hiding, accuracy, performance.

## Files

- `qm3a1w.cpp`: the layout, `relay()` (M to N, with the recomposition check), `world()` (LIN's case, WF's parameters from the units, the first chain's plan), the runs. `MixedHeavy` is the prover side of hostile form (c) only.
- `run_registered.py`: the registered runs on the real table, each to its own file, never overwritten, after checking M's SHA-256 against the merged `experiments/20261121-229-qwen-m3a1-weight-side/runs/weights-head0.json`.
- `run_continuation.py`: finishes a batch that was cut from outside. `run_registered.py` stops at the first run file that exists, so it cannot. This file runs only the cases that have no file, in the batch's order, by calling `run_registered.one()` unchanged, and writes one record (`continuation-<batch>.json`, file names and SHA-256 values) next to the runs directory. It refuses unless the files that exist are exactly the first cases of the batch. Used once, for C2, C3, C4 (PREREG amendment A2).
- `summarise.py`: `runs/summary.json`. Hostile outcomes are kept in three separate lists (not served, rejected by the verifier, prover stopped) and never added together.

## Reproduce

From the repository root (Python 3, g++ 13; pin cores on a shared host). M.i32 is the output of `research/operators/qwen_m3a1/prepare.py real` (about 232 MB fetched):

```sh
python3 research/operators/qwen_m3a1/prepare.py real <data_dir> <data_dir>/summary.json
g++ -std=c++17 -O2 -Wall -Wextra -fno-ipa-modref -DBLK_FIELD=2 -DBLK_HASH=1 -I blocks research/operators/qwen_m3a1w/qm3a1w.cpp -o <data_dir>/qm3a1w.bin
python3 research/operators/qwen_m3a1w/run_registered.py <data_dir>/qm3a1w.bin <data_dir>/M.i32 <fresh runs dir> shape
python3 research/operators/qwen_m3a1w/run_registered.py <data_dir>/qm3a1w.bin <data_dir>/M.i32 <fresh runs dir> honest
python3 research/operators/qwen_m3a1w/run_registered.py <data_dir>/qm3a1w.bin <data_dir>/M.i32 <fresh runs dir> hostile
python3 research/operators/qwen_m3a1w/run_registered.py <data_dir>/qm3a1w.bin <data_dir>/M.i32 <fresh runs dir> complete
python3 research/operators/qwen_m3a1w/summarise.py <fresh runs dir>
```

The hostile form (c) runs end with signal 6 by design (the prover's own check); `run_registered.py` records the exit code and the last lines of stderr.

If a batch is cut before it ends, do not delete its files: `python3 research/operators/qwen_m3a1w/run_continuation.py <data_dir>/qm3a1w.bin <data_dir>/M.i32 <runs dir> <batch> 6-7 --plan` prints what it would keep and run; without `--plan` it runs the rest.

The committed runs used a binary with SHA-256 `72701131f204de14433a9af84269948a62d1d0028e388b5d0054fb75ccb89142` (g++ 13.3.0, the command above, source at commit c6a708df); compiling that source twice on the lane's host gave the same bytes. Another compiler version need not. Byte identity also needs the `g++` command run exactly as above, from the repository root with relative paths: a reviewer's build with the same flags but absolute `-I` and source paths gave a different file (reviewer figure, [PR comment 7250847077](https://github.com/wakesync/flashprove/pull/245#issuecomment-7250847077)), probably because source paths end up in the binary as strings.
