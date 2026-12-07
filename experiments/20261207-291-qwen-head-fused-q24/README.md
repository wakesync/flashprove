# Reproduce the four-token Q24 test

From the repository root, with the Python and NumPy versions in [ENV.json](ENV.json), use fresh output and a private root-volume cache. Never point the output at the committed receipts. The old fetcher rejects whole-shard responses. Stop at the first fault; do not retry.

```bash
set -eu
umask 077
E=experiments/20261207-291-qwen-head-fused-q24
OLD=experiments/20261202-264-qwen-gain-first
OUT=$(mktemp -d)
CACHE="$OUT/weights"
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
trap 'rm -rf -- "$CACHE"' EXIT
cp "$OLD/runs/inputs.json" "$OUT/inputs.json"
test "$(df -B1 --output=avail / | tail -1)" -ge 15200000000
python3 "$OLD/fetch.py" "$CACHE" "$OUT/acquisition.json"
chmod 400 "$CACHE"/*
for i in 1 2 3 4 5; do
  taskset -c 4 python3 "$E/score.py" "$CACHE" "$OUT/run-$i.json"
done
python3 "$E/summary.py" "$OUT"
```
