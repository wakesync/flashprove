# Reproduce the layer-0 router comparison

This is a numerical experiment, not a proof. No verifier enforces or recomputes these results. The float64 attention and pre-residual MLP conventions are those of PR #230. The candidate uses its own selected set and weights. The float-set/float-weight output is diagnostic only.

Use a disposable source export of this revision, with this experiment's `runs/` replaced by a new empty directory **in the disposable export only**; registered receipts reject overwrites. Keep PR #230's input manifests and historical results in the sibling experiment directory. Run from this experiment's directory. `DATA` below is a new private data directory outside the source tree. `CACHE` is a read-only copy of PR #230's cache with `hdr8.bin`, `header.json`, `tokenizer.json`, the 28 `t/<tensor>.bin` files and `t/embed_rows.bin`. The loader checks their digests before reuse and otherwise requests the registered ranges. See `runs/original-inputs-b.json` for reused ranges; `runs/heldout-inputs-b.json` records every newly requested row. Do not execute code from a model repository.

Use the Python and package versions in `ENV.json`, six BLAS threads on six assigned CPU cores. Set `PYTHON` to that interpreter and `GATE` to the host's heavy-job admission wrapper. Each line below is one fresh process. Stop at the first nonzero exit; a fidelity miss in a completed process does not skip the next registered set. An input or arithmetic rejection is a stop, never a successful fidelity measurement.

```sh
export OPENBLAS_NUM_THREADS=6 OMP_NUM_THREADS=6 TOKENIZERS_PARALLELISM=false
"$GATE" taskset -c 4-9 timeout 540 "$PYTHON" -B inputs.py original "$CACHE" "$DATA" runs/original-inputs-b.json
"$GATE" taskset -c 4-9 timeout 540 "$PYTHON" -B baseline_gate.py prompts "$DATA"
"$GATE" taskset -c 4-9 timeout 540 "$PYTHON" -B inputs.py heldout "$CACHE" "$DATA" runs/heldout-inputs-b.json
"$GATE" taskset -c 4-9 timeout 540 "$PYTHON" -B baseline_gate.py decode "$DATA"
"$GATE" taskset -c 4-9 timeout 540 "$PYTHON" -B baseline_gate.py A "$DATA"
"$GATE" taskset -c 4-9 timeout 540 "$PYTHON" -B baseline_gate.py B "$DATA"
"$GATE" taskset -c 4-9 timeout 540 "$PYTHON" -B candidate.py fixtures "$DATA"
"$GATE" taskset -c 4-9 timeout 540 "$PYTHON" -B candidate.py original-A "$DATA"
"$GATE" taskset -c 4-9 timeout 540 "$PYTHON" -B candidate.py original-B "$DATA"
"$GATE" taskset -c 4-9 timeout 540 "$PYTHON" -B candidate.py heldout-A "$DATA"
"$GATE" taskset -c 4-9 timeout 540 "$PYTHON" -B candidate.py heldout-B "$DATA"
```

In each candidate JSON, `status` describes execution integrity. `passes` is the fidelity decision; `historical` and `prompts[].gates` expose its individual predicates. Use exact counts, not rounded percentages. The integer reruns check determinism, not independent replication.
