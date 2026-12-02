# Reproduce the frozen Inkling layer-0 comparison

This measures numerical agreement. No proof is built and no verifier recomputes these results. The only new arithmetic is in `widened.py`: compare `compute` with the sibling PR #256 `candidate.py`. The expert input, reference block, table, integer experts and scoring conventions stay fixed. `score.py` observes the two calls returning sorted expert IDs for token-aligned attribution. A successful process (`status: PASS`) is not a fidelity verdict; look at `sets.<set>.passes` and `first_failure`.

Use a disposable source export at the recorded revision. In the export **only**, start with an empty `runs/` in this experiment; keep both historical experiments and their committed receipts. From this experiment directory, set `DATA` to a new disposable private directory outside the export. `CACHE256` and `CACHE230` name read-only local caches with the layout documented in the historical experiments (or nonexistent paths for range retrieval). Use the pinned Python environment from `ENV.json`, with the generic tokenizer for preparation only. Set `GATE` to the CPU admission wrapper. The scoring stages each open a new interpreter. Stop on any nonzero exit; do not retry failed stages or overwrite their receipts. At this revision the fixture is expected to stop at `conversion midpoints`. The candidate commands below document the planned sequence only; **do not run them after that stop**.

```sh
export OPENBLAS_NUM_THREADS=6 OMP_NUM_THREADS=6 TOKENIZERS_PARALLELISM=false
"$GATE" taskset -c 4-9 timeout 540 "$PYTHON" -B prepare.py "$DATA" "$CACHE256" "$CACHE230"
"$GATE" taskset -c 4-9 timeout 540 "$PYTHON" -B score.py baseline "$DATA"
"$GATE" taskset -c 4-9 timeout 540 "$PYTHON" -B score.py fixtures "$DATA"
"$GATE" taskset -c 4-9 timeout 540 "$PYTHON" -B score.py candidate-1 "$DATA"
"$GATE" taskset -c 4-9 timeout 540 "$PYTHON" -B score.py candidate-2 "$DATA"
"$GATE" taskset -c 4-9 timeout 540 "$PYTHON" -B score.py candidate-3 "$DATA"
"$GATE" taskset -c 4-9 timeout 540 "$PYTHON" -B score.py candidate-4 "$DATA"
"$GATE" taskset -c 4-9 timeout 540 "$PYTHON" -B score.py candidate-5 "$DATA"
```

Remove only the disposable `DATA` directory when finished, including on failure; never remove a cache or follow its symlinks. `runs/inputs.json` distinguishes bytes reused by SHA-256 from requested ranges. `runs/baseline.json` contains the historical-arm reproduction. A completed candidate JSON would contain per-prompt errors and counts, event denominators, worst positions (zero-based), output hashes, and the recovered/introduced/retained counts versus that baseline. No such receipt exists here because the fixture stopped. The repetition rule is exact equality of set summaries and hashes. Where a reference token vector has zero norm, zero error gives 0, nonzero error gives infinity; the token is not discarded.
