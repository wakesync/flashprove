# Qwen M3a-1 weight side on layer 17, stock vs abliterated (issue #238, research only)

Registration and results: [`experiments/20261129-238-qwen-m3a1-layer17`](../../../experiments/20261129-238-qwen-m3a1-layer17/). CPU research harness, not a serving protocol. No existing file is changed: `ql17.cpp` includes `../qwen_m3a1/qm3a1.cpp` as it is on main (its `main` renamed by a macro), and `prepare_layer.py` imports `build()` and `write()` of `../qwen_m3a1/prepare.py` unchanged.

## What is proved

The statement of PR #231 ([`../qwen_m3a1/README.md`](../qwen_m3a1/README.md)), unchanged, for V head 0 of layer 17 of each pinned checkpoint: the head's 3,288,706 integer weights in one committed table (595 x 8,192); the 1,666 weights the head's trace reads (row 0) as product-oracle cells in their DESIGN 6.2 classes; and their tie to row 0 of the table by one point and one LIN claim. Added here, with qm3a1.cpp's verifier unchanged:

- **keys**: the two checkpoints' tables committed with the same committer coins give different roots (and one table twice gives the same root).
- **cross** (X1, X3): an honest proof over one checkpoint's table, checked by a verifier holding the other's key.
- **regrind** (X2): a prover that holds the abliterated table and binds every chain to the stock key's name; checked under the stock key.

## What the verifier recomputes

As in PR #231: the relations, psi, and the LIN claim, from public data and the key it holds. It reads no weight. The verifier code is qm3a1.cpp's `run_verifier` + `trace_decide` + `lin_check`.

## What is not covered

- Row 0 (what the class and tie check) is identical in both checkpoints at layer 17. The abliteration edit is in out_proj (rows 515 to 594), which the proof binds only through the table's root (Merkle openings read by LIN) and LIN's proximity test. No relation on those values; no range on any matrix weight (no Qwen WF layout).
- Which root is the advertised checkpoint (#59).
- Any head computation; the M3a-1 evidence gate (DESIGN section 9).
- Any soundness level (trace at target 10 bits, LIN on the unpriced hand-made plan of `blocks/iop/tests/lin_world.h`); hiding; accuracy.
- The `regrind` prover calls `lin_shared_prove_on_shape` directly, because `lin_shared_prove` refuses (prover-side `BLK_REQUIRE`) a keeper whose root differs from the named one. This is a test prover, not a protocol path.

## Files

- `prepare_layer.py`: fetch one layer's 9 `linear_attn` tensors of the stock or abliterated pinned revision by HTTP range (merged `fetch.py` `get()`), check SHA-256 and size against the merged `runs/stream-<ckpt>.json`, convert and write M.i32 outside the repository. `synthetic` mode: the debug pair (seeds 9101, 9102).
- `compare.py`: per-tensor and head-slice SHA-256 equality, differing M entries per row band, out_proj floats that differ and keep the same integer after conversion (at exponent 12 here; this is not the count of floats that moved by less than one integer step), row-0 class.
- `ql17.cpp`: the `keys`, `cross`, `regrind` modes (and `regrind-why`, diagnostic D1 of amendment A2); any other arguments go to qm3a1.cpp's `main`.
- `run_registered.py`, `run_diagnostic.py`, `summarise.py`: the registered runs (each to its own file, written once, with its UTC start time), the diagnostic, `runs/summary.json`.

## Reproduce

From the repository root (Python 3 with NumPy, g++ 13; pin cores on a shared host; `<d>` is a data directory outside the repository):

```sh
python3 research/operators/qwen_m3a1l17/prepare_layer.py real stock 17 <d>/stock <d>/stock/summary.json
python3 research/operators/qwen_m3a1l17/prepare_layer.py real abl 17 <d>/abl <d>/abl/summary.json
g++ -std=c++17 -O2 -Wall -Wextra -fno-ipa-modref -DBLK_FIELD=2 -DBLK_HASH=1 -I blocks research/operators/qwen_m3a1/qm3a1.cpp -o <d>/qm3a1.bin
g++ -std=c++17 -O2 -Wall -Wextra -fno-ipa-modref -DBLK_FIELD=2 -DBLK_HASH=1 -I blocks research/operators/qwen_m3a1l17/ql17.cpp -o <d>/ql17.bin
python3 research/operators/qwen_m3a1l17/run_registered.py stock <d>/qm3a1.bin <d>/ql17.bin <d>/stock/M.i32 <d>/abl/M.i32 <fresh runs dir>
python3 research/operators/qwen_m3a1l17/run_registered.py abl <d>/qm3a1.bin <d>/ql17.bin <d>/stock/M.i32 <d>/abl/M.i32 <fresh runs dir>
python3 research/operators/qwen_m3a1l17/run_diagnostic.py <d>/ql17.bin <d>/stock/M.i32 <d>/abl/M.i32 <fresh runs dir>
python3 research/operators/qwen_m3a1l17/compare.py 17 <d>/stock <d>/abl <fresh runs dir>/compare-layer17.json
python3 research/operators/qwen_m3a1l17/summarise.py <fresh runs dir>
```

Each fetch is 231,752,128 bytes. Each compile took a few minutes of one core here; each run about 4 to 11 s and at most 0.82 GB.
