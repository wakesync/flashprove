# Qwen4 PLE lexical addressing and 2^28 sparse Merkle opening (#292)

This experiment uses synthetic leaves and zero weights, and runs on CPU only. There is no prover or verifier here. See `PREREG.md` for the registration and `RESULTS.md` for the verdict.

- `ref_flat.py` is implementation A. It is an arbitrary-precision port of the pinned n-gram addressing. It also holds the flat synthetic table, builds the sparse tree two ways and writes the binary fixture.
- `reader_fixed.py` is implementation B. It derives the constants itself and does the address arithmetic in numpy uint64. It reads rows from 128 numbered parts and verifies openings path by path against a root that it holds. It does not import A.
- `build_fixture.py` writes `runs/fixture.bin` and `runs/root.json` once.
- `run.py N` is one fresh process that runs every check and control and writes `runs/run-N.json`. `summarize.py` writes `runs/summary.json`.

Reproduce from this directory. Python 3.12 and numpy are required. No network, no model files.

```
python3 -B build_fixture.py            # must reproduce runs/fixture.bin and runs/root.json byte for byte
for i in 1 2 3 4 5; do taskset -c 0-1 python3 -B run.py $i; done
python3 -B summarize.py
```

Each `run.py` rebuilds the fixture in memory and requires it to be byte-identical to the committed file.
