# Reproduce the four-token gain-first test

This measures integer output equality; there is no prover, verifier or commitment. See [RESULTS](RESULTS.md) for what failed and what was not tested. Requires the checkout with the pinned files in [ENV.json](ENV.json), Python 3.12.3, NumPy 2.4.3 and access to the pinned public shard ranges. Do not fetch a full shard. The following commands run from this experiment directory in Bash. `$OUT` must be a **new** external directory for JSON receipts; the temporary weight directory is removed on success or error.

```bash
set -eu
: "${OUT:?set OUT to a new absolute path outside the checkout}"
mkdir "$OUT"
private=$(mktemp -d)
trap 'rm -rf -- "$private"' EXIT
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
taskset -c 10-12 python3 fetch.py "$private/data" "$OUT/inputs.json"
for i in 1 2 3 4 5; do
  timeout 120 taskset -c 10-12 python3 compare.py "$private/data" "$OUT/run-$i.json"
done
python3 summarize_runs.py "$OUT" "$OUT/summary.json"
```

The comparison's process status distinguishes a completed comparison (including arithmetic inequality) from an early stop. Read the `verdict` field, not just the exit code. The candidate function takes only the rounded gate, the quantized gain and the normalized channel. It has no oracle argument. `packed.trace` is used unchanged to generate the legacy arithmetic; its internal replay comparison is not used as the target. For a concise independent check against the committed measurements, compare `summary.json` and the per-token hashes, ignoring UTC timestamps.
