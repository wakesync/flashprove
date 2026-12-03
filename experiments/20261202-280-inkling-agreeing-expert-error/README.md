# Reproducing the ordered attribution

This experiment measures signed projections against two frozen, pre-convolution outputs. It does not construct a proof or a verifier. It never writes to the original model-input cache. See PREREG.md for the signed path, the registered control and the distinction between a negative measurement and a STOP.

Use a disposable checkout at the scoring-code commit in ENV.json (before committed receipts), on Linux x86-64, Python 3.12.3, NumPy 2.3.5 (six OpenBLAS threads), generic tokenizers 0.22.1. From this experiment directory, set `CACHE` to the verified-as-read original cache (layout: `header.json`, `hdr8.bin`, `tokenizer.json`, `t/*.bin`), `PRIVATE` to a nonexistent directory on a filesystem with at least 10000 MB free, and `PY` to the Python executable. `HEAVY` is the site's admission wrapper (max two simultaneous jobs). Set `OPENBLAS_NUM_THREADS=6`, `OMP_NUM_THREADS=6`, `PYTHONDONTWRITEBYTECODE=1` in the environment. Nothing is installed by the experiment. No external model source is imported.

```sh
taskset -c 0-5 "$PY" -B validate.py "$PRIVATE" "$CACHE"
"$HEAVY" taskset -c 0-5 "$PY" -B stages.py baseline "$PRIVATE"
"$HEAVY" taskset -c 0-5 "$PY" -B stages.py fixtures "$PRIVATE"
"$HEAVY" taskset -c 0-5 "$PY" -B stages.py path-1 "$PRIVATE"
"$HEAVY" taskset -c 0-5 "$PY" -B stages.py path-2 "$PRIVATE"
"$HEAVY" taskset -c 0-5 "$PY" -B stages.py path-3 "$PRIVATE"
"$HEAVY" taskset -c 0-5 "$PY" -B stages.py path-4 "$PRIVATE"
"$HEAVY" taskset -c 0-5 "$PY" -B stages.py path-5 "$PRIVATE"
```

To regenerate `runs/summary.json`, copy the final `summarize_runs.py` into that clean scoring-code experiment directory after all five path receipts exist, then invoke `taskset -c 0-5 "$PY" -B summarize_runs.py`. It reads only receipts, not private inputs.

Stop at the first nonzero exit; do not retry. Each process writes a fresh receipt, never replacing an old one. `validate.py` also accepts an optional final argument: the existing held-out embedding pack in sorted ID order, checked by committed digest (no fetch). Otherwise only the 94 missing rows may be requested; base tensors are linked, never downloaded. At exit remove only the private directory, not the cache. To compare a reproduction, use the JSON `sets` and `prompts` fields and hashes; timestamps and peak RSS are not determinism metrics. A `PASS` status on a receipt is an integrity result, not a decision on the 0.5 hypothesis. There is no independent replication, causal attribution or model repair here.
