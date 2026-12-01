# Qwen M3a-1, in_proj: one head's in_proj outputs for one token as a linear claim on the committed weight table (issue #229 sub-step (c), research only)

Coverage row OP-R22. Registration and results: [`experiments/20261129-229-qwen-m3a1-inproj`](../../../experiments/20261129-229-qwen-m3a1-inproj/). CPU research harness, not a serving protocol. No existing source file is changed: the code includes `blocks/` and `research/operators/qwen_deltanet/product.h` as they are on main, and uses the table layout of [`../qwen_m3a1`](../qwen_m3a1/README.md) (PR #231).

## What is proved

For V head 0 of layer 0 of the pinned stock Qwen3.8-27B, ONE token, with the layer's normed input a (5,120 integers) public:

1. **Committed output cells in their classes.** For each of the 514 in_proj rows of the head (table rows 1..514: q, k, v, z 128 each; a, b 1 each) two cells of the product oracle, x_r and rem_r, with exact classes by bits: x_r in [-2^23, 2^23), rem_r in [0, 2^(s_r)). s_r is the row's tensor exponent: 13 (q, k, v), 14 (z, a), 16 (b). 1,028 cells, 20,178 product columns, 39,328 relations, table length 2^15.
2. **The linear claim.** For every covered row, sum over j < 5,120 of a_j M[r][j] + 2^(s_r - 1) = 2^(s_r) x_r + rem_r **as an equation in the field**, M being the committed table. All addressed entries are committed, but only columns with nonzero a_j affect this token's products (4,988 of 5,120 coefficients; [`input.nonzero` and `input.length`](../../../experiments/20261129-229-qwen-m3a1-inproj/runs/inputs-head0.json)). LIN's table test and evaluations are not restricted to those columns. N2b kept the keyed table unchanged and supplied output cells for a different table.

How (2) is proved without a sumcheck over the column index: LIN (`blocks/iop/lin.h`) already sends, for a request with row weights g, the oracle message W = g^T M (one entry per column) and ties it to the table at a point drawn afterwards. Its source says the caller may add claims of its own to the request's group before the chain is sealed. So:

- on the trace chain, whose first query holds the relations, the table's name and all of a, the verifier draws rho (10 elements of E) after the product oracle's root, and the prover sends v;
- one claim on the trace: sum_r eq(rho, r) (2^(s_r) x_r + rem_r - 2^(s_r - 1)) = v;
- one LIN request with g[r] = eq(rho, r) on rows 1..514 and 0 elsewhere, and **one caller claim on W: sum_j a_j W[j] = v** (`input_row()` in `qm3a1c.cpp`).

Cells and table are fixed before rho, and both sides are multilinear in rho, so a covered row whose cells do not satisfy the field equation is caught except with probability at most 10 / |E| over rho. That is the bound of the idealised argument, not the error of the compiled proof at the research setting.

## What the verifier recomputes

It checks the class of a (every |a_j| <= 2,047) before anything else, builds the relations from the public layout, sizes and plans the trace run itself, binds the table key and a into the trace chain's first query, draws rho and the second point from its own transcript, reads v, adds the tie row, checks the proximity test; then it builds LIN's claim (the row weights from rho) and the caller's claim (a and v) itself and checks LIN's three chains and the binding path with the same key. It reads no weight and no output cell.

## What is not covered

- **The matrix weights' range is not proved.** Table rows 1..594 are field elements under the root. No Qwen layout of the WF range proof exists, and none is built here. Integer rounding is not guaranteed without a no-wrap bound; small weights are sufficient but not necessary. The [Astra reviewer](https://github.com/wakesync/flashprove/pull/242#issuecomment-7308734369) found that `forced()` updates two addresses but one Bézout coefficient is zero for this input: only one entry per table changed and was outside the weight class in N4a, C1 and C2, a deviation from the registered two-entry construction. All three rows satisfy the integer equation without wrap. C1 and C2 passed the full verifier at the output-class edges, showing that the weight class is not enforced. N4a's out-of-class output failed at trace BASE before LIN tested its table.
- No head computation after in_proj: no conv, q/k norm, gates, recurrence, gated norm, out_proj. One token, one head, one layer. The tie of the 1,666 trace-read weights (PR #231) is not repeated in this proof.
- No soundness level. The trace uses the harness's research setting (target 10 bits, query work 6). LIN's chains use the hand-made plans of `blocks/iop/tests/lin_world.h` and one hand-made plan of this file (`second_plan()`, 6 batched claims where the fixture has 5), every round priced NOTHING, compiled with `BLK_PLANS_BY_HAND_FOR_A_TEST` and `BLK_TESTED_TABLE_FOR_A_TEST`: the LIN part has no error bound at all. The negative tests are one complete proof each, not an exhaustive adversary.
- The public input is a float64 norm of one embedding row, rounded at 2^5, a choice of this step: not an integer norm, and not the design's stream scale F = 12. No accuracy claim.
- Not hiding: v and t are sent in the clear.
- That the committed table is the advertised checkpoint: the root is whatever the committer made (#59). The tensor hashes are checked before use; that check is outside the proof. Each run commits the table afresh; there is no stored key.

## Files

- `prepare_input.py`: checks the tensor files and M.i32 of `../qwen_m3a1/prepare.py real` against the merged `weights-head0.json`, fetches the embedding row of token 760 and layer 0's `input_layernorm.weight` (10,240 bytes each) with the merged `fetch.py` `get()` and checks them against the merged `fetch-stock.json`, derives a by the registered rule, and writes `a.i32`, `ref.i64` (the 514 x and 514 rem by numpy int64) and a summary of hashes to a data directory outside the repository. `synthetic` mode writes the debug fixture (table numpy seed 9101, input seed 9102).
- `qm3a1c.cpp`: trace, tie, LIN with the caller's claim, verifier, and the registered negative and completeness cases. It compares its own 128-bit integer outputs with `ref.i64` before proving and stops on a difference. Case N6 (a prover that fits W so that the caller's claim is true; only LIN's own tie of W to the table can refuse it) was added by amendment A2 after the 16 registered runs.
- `run_registered.py`: the registered runs, each to its own file with its UTC start time, never overwritten; with a fifth argument `a2`, the one case of amendment A2. `summarise.py`: `runs/summary.json` (or another name, given as a second argument).

## Reproduce

From the repository root (Python 3 with NumPy, g++ 13; pin cores on a shared host). `<m3a1_dir>` is the data directory of `../qwen_m3a1/prepare.py real` (about 232 MB fetched there).

```sh
python3 research/operators/qwen_m3a1/prepare.py real <m3a1_dir> <m3a1_dir>/summary.json
python3 research/operators/qwen_m3a1c/prepare_input.py real <m3a1_dir> <data_dir> <data_dir>/inputs-head0.json
g++ -std=c++17 -O2 -Wall -Wextra -fno-ipa-modref -DBLK_FIELD=2 -DBLK_HASH=1 -I blocks research/operators/qwen_m3a1c/qm3a1c.cpp -o <data_dir>/qm3a1c.bin
python3 research/operators/qwen_m3a1c/run_registered.py <data_dir>/qm3a1c.bin <data_dir> <fresh runs dir>
python3 research/operators/qwen_m3a1c/summarise.py <fresh runs dir>
python3 research/operators/qwen_m3a1c/run_registered.py <data_dir>/qm3a1c.bin <data_dir> <the same runs dir> 8-13 a2
python3 research/operators/qwen_m3a1c/summarise.py <the same runs dir> summary-a2.json
```

One run: `<data_dir>/qm3a1c.bin <data_dir>/M.i32 <data_dir>/a.i32 <data_dir>/ref.i64 honest <seed>` or `... case <name> <seed>`. The compile took under a minute of one core here; each run takes about 5 s and 0.5 GB (0.85 GB for the case that commits two tables).

## What a priced version would need

The request's own proximity test here batches 6 claims. The library's priced planner (`blocks/frame/lin_frame.h`, "a request's own test") fixes that count at 2 + 3 x samples, and BAT ends the process if the run's count differs from the plan's. So this composition runs only on a hand-made plan today. Giving it an error bound means making that count a parameter of the priced planner: a change to an existing file, not made here.
