# Reproduce the frozen Inkling layer-0 comparison

This measures numerical agreement with a decoded-weight float64 block, before convolution and residual. No proof is built and no verifier recomputes these results. The only new arithmetic is in `widened.py`: compare `compute` with the sibling PR #256 `candidate.py`. Expert inputs and arithmetic, the float reference, table and scoring conventions stay fixed. `score.py` observes the two calls returning sorted expert IDs for token-aligned attribution. A successful process (`status: PASS`) is not a fidelity verdict; look at `sets.<set>.passes` and `first_failure`.

## Replay in a disposable export only

Keep the original `runs/inputs.json`, `runs/baseline.json` and `runs/fixtures.json` from commit `81ff44ad`. Keep all historical experiment files as well. Stage the amended code at `6feb2125` in this export: at that commit, none of the seven continuation receipts exists yet. Do **not** remove, overwrite or regenerate published receipts. Do not rerun the baseline. For the historical first attempt's procedure, see this README at `81ff44ad`.

From the experiment directory, set `DATA` to a new disposable private directory outside the export. `CACHE256` and `CACHE230` name read-only caches with the layout documented in the historical experiments (or nonexistent paths for range retrieval). Use the pinned Python environment from `ENV.json`; the generic tokenizer is for preparation only. Set `GATE` to the CPU admission wrapper. Respect the registered memory, disk and fetch limits. Each command opens a new interpreter. Stop on any nonzero exit; do not retry failed stages.

```sh
set -e
export OPENBLAS_NUM_THREADS=6 OMP_NUM_THREADS=6 TOKENIZERS_PARALLELISM=false
"$GATE" taskset -c 4-9 timeout 540 "$PYTHON" -B prepare.py "$DATA" "$CACHE256" "$CACHE230"
"$GATE" taskset -c 4-9 timeout 540 "$PYTHON" -B score.py fixtures-b "$DATA"
"$GATE" taskset -c 4-9 timeout 540 "$PYTHON" -B score.py candidate-1 "$DATA"
"$GATE" taskset -c 4-9 timeout 540 "$PYTHON" -B score.py candidate-2 "$DATA"
"$GATE" taskset -c 4-9 timeout 540 "$PYTHON" -B score.py candidate-3 "$DATA"
"$GATE" taskset -c 4-9 timeout 540 "$PYTHON" -B score.py candidate-4 "$DATA"
"$GATE" taskset -c 4-9 timeout 540 "$PYTHON" -B score.py candidate-5 "$DATA"
```

Remove only the disposable `DATA` directory when finished, including on failure; never remove a cache or follow its symlinks. `runs/inputs-b.json` distinguishes bytes reused by SHA-256 from requested ranges. `runs/baseline.json` contains the historical-arm reproduction. Each candidate JSON contains per-prompt errors and counts, event denominators, worst positions (zero-based), output hashes and recovered/introduced/retained counts versus that baseline. The repetition rule is exact equality of set summaries and hashes. Where a reference token vector has zero norm, zero error gives 0, nonzero error gives infinity; the token is not discarded.
