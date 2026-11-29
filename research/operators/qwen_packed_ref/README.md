# Qwen packed DeltaNet trace: CPU reference for one head (issue #240, research only)

Registration and results: [`experiments/20261129-240-qwen-packed-trace-ref`](../../../experiments/20261129-240-qwen-packed-trace-ref/). No existing file is changed: the code imports `experiments/20261109-8-qwen-real-weights/real_head.py` (PR #68) and `research/operators/qwen_m3/count_m3.py` as they are on main.

## What it is

A **count and a layout**, not a proof. For V head 0 of layer 0 of the pinned stock Qwen3.8-27B, 4 tokens from sequence start, it takes the harness head's integer values (PR #68 `IntHead`, the M2 contract, F = 12), writes every array that DESIGN 7.3 of `experiments/20261109-32-qwen-m3-design` and `count_m3.deltanet_limbs('per_token')` count as balanced signed-byte limbs (the upstream provers' cell, `docs/glossary.md` "Cell, limb"), recomposes every value from its limbs and compares it with the harness value exactly, checks every limb against its class, and counts limbs per V head per token. It also lays out the scalars and the floor remainders that the head's relations need and the design does not list.

## What it enforces

Nothing. No relation, no commitment, no verifier. It does not constrain a prover; it says how many byte limbs an honest packed trace of this head takes and whether the honest values fit the widths the design gives them on these inputs.

## What is not covered

- Any proof, CUDA kernel, relation, sumcheck or lookup array. The factor 1.27 that turns cells into committed entries in count_m3, and the dense parts of a layer, are taken from the design, not built.
- The low-rank form, the chunk-boundary handoff, other heads or layers, accuracy.
- The M3 arithmetic changes other than the gated norm (the 362-scaled q, the cA decay path, function tables keyed on cells): arrays are filled from the M2 harness values. s, t and y of the M3 gated norm (DESIGN 5.4) have no harness counterpart and are formed here (s = SiLU(z) by `IntHead.silu`, t = floor(s w / 2^12), y = floor(gain_int t / 2^8), gain_int from PR #231's table).
- Worst cases: 4 tokens on one head bound nothing.

## Files

- `prepare.py`: checks PR #231's head-0 tensors and `M.i32` against the merged hashes; fetches layer 0's `input_layernorm.weight` and the 4 embedding rows by HTTP range with the merged `fetch.py` `get()` into a directory outside the repository and checks each against merged hashes. Writes `runs/inputs.json` (hashes and shapes only).
- `packed_ref.py`: the layout, the class checks and the count. `controls` runs the checker controls; `debug` uses synthetic in_proj outputs (numpy seed 240); `real` is the registered input.
- `compare_runs.py`: checks that the registered run and its repeats agree field for field.

## Reproduce

From the repository root (Python 3 with NumPy; pin cores on a shared host):

```sh
python3 research/operators/qwen_packed_ref/prepare.py <pr231_data_dir> <own_data_dir> <runs>/inputs.json
python3 research/operators/qwen_packed_ref/packed_ref.py controls <runs>/controls.json
python3 research/operators/qwen_packed_ref/packed_ref.py debug <pr231_data_dir> <own_data_dir> <runs>/debug-synthetic.json
python3 research/operators/qwen_packed_ref/packed_ref.py real <pr231_data_dir> <own_data_dir> <runs>/real-head0-T4.json
python3 research/operators/qwen_packed_ref/compare_runs.py <runs>/repeats.json <runs>/real-head0-T4.json <runs>/real-head0-T4-rep2.json ...
```

`<pr231_data_dir>` is what `research/operators/qwen_m3a1/prepare.py real` writes (about 232 MB). Each run takes a few seconds and well under 1 GB.
