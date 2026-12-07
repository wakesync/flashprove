# Qwen4 PLE lexical addressing and 2^28 sparse Merkle opening (#292)

This experiment uses synthetic leaves and zero weights, and runs on CPU only. There is no prover or verifier here. See `PREREG.md` for the registration and `RESULTS.md` for the verdict.

- `ref_flat.py` is implementation A. It is an arbitrary-precision port of the pinned n-gram addressing. It also holds the flat synthetic table, builds the sparse tree two ways and writes the binary fixture.
- `reader_fixed.py` is implementation B. It derives the constants itself and does the address arithmetic in numpy uint64. It reads rows from 128 numbered parts and verifies openings path by path against a root that it holds. It does not import A.
- `gate.py` is the full acceptance gate (amendment A3). It uses B only and requires both the 128 target entries and the exact two loader-boundary rows, 1250027 -> (0, 1250027) then 1250028 -> (1, 0). `test_gate.py` holds the loader-identity negative tests.
- `build_fixture.py` writes `runs/fixture.bin` and `runs/root.json` once.
- `run.py N` is one fresh process that runs every check and control through the full gate and writes `runs/a3-run-N.json`. `summarize.py` writes `runs/a3-summary.json`. The pre-A3 receipts `runs/run-1..5.json`, `runs/summary.json` and `runs/smoke-run-0.json` are kept as committed. `summarize.py pre` regenerates `runs/summary.json` byte for byte.

Reproduce from this directory. Python 3.12 and numpy are required. No network, no model files.

```
python3 -B build_fixture.py            # must reproduce runs/fixture.bin and runs/root.json byte for byte
python3 -B test_gate.py -v
for i in 1 2 3 4 5; do taskset -c 0-1 python3 -B run.py $i; done
python3 -B summarize.py
```

Each `run.py` rebuilds the fixture in memory and requires it to be byte-identical to the committed file.
