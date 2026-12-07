# Issue #301: synthetic Q24 lookup and packed four-byte handoff relation

Verdict and numbers: [RESULTS.md](RESULTS.md). Registration: [PREREG.md](PREREG.md). Code: [`research/operators/qwen_q24_handoff`](../../research/operators/qwen_q24_handoff/README.md).

## Reproduce (from the repository root, CPU only, no download)

```sh
python3 research/operators/qwen_q24_handoff/reference.py check
python3 research/operators/qwen_q24_handoff/run_registered.py build <fresh dir>
python3 research/operators/qwen_q24_handoff/run_registered.py runs <same dir>
```

Each run takes about 5 s and 0.27 GB on one core; the compile takes about 30 s. Receipts refuse to overwrite.

## Files

- `runs/build.json`: compile command, time, source and binary hashes.
- `runs/reference-check.json`: the Python reference re-derived the frozen fixture and sub-table.
- `runs/run-{1..5}.json`: one fresh process each, seeds 1..5, all output lines.
- `runs/summary.json`: verdict by the registered rule, sizes, timings, control counts.
- `diagnostic/same-seed.json`: not registered, added after the STOP: seed 1 repeated twice, identical to run 1.
- `ENV.json`: environment.
