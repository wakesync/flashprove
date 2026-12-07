# Reproduce the #302 router membership diagnostic

Router only: needs the layer-0 MLP input, `mlp_norm`, `mlp.gate.weight` and `mlp.gate.bias`. It never reads expert tensors.

Run from the repository root, with the Python, NumPy and tokenizers versions listed in [ENV.json](ENV.json). Use fresh output and a private cache on the root volume. Never point the output at the committed receipts. Stop at the first fault.

```bash
set -eu
umask 077
E=experiments/20261207-302-inkling-router-wall
OUT=$(mktemp -d)
CACHE="$OUT/cache"
export OPENBLAS_NUM_THREADS=6 OMP_NUM_THREADS=6 PYTHONDONTWRITEBYTECODE=1
trap 'chmod -R u+w "$CACHE" 2>/dev/null; rm -rf -- "$CACHE"' EXIT
test "$(df -B1 --output=avail / | tail -1)" -ge 18000000000
python3 "$E/acquire.py" "$CACHE" "$OUT/acquisition.json"   # about 83 MB of pinned 206 ranges
chmod -R a-w "$CACHE/t" "$CACHE/held-t"
for i in 1 2 3 4 5; do
  taskset -c 0-5 python3 "$E/diag.py" "$CACHE" "$OUT/run-$i.json"
done
python3 "$E/summary.py" "$OUT"
```

- `acquire.py` fetches and verifies its inputs:
  - the header, the tokenizer and the 20 non-expert tensors, checking each against the F manifest and W's digests;
  - the 317 original embedding rows, packed and checked against the F digest;
  - the 94 held-out rows, checked against R's digests and W's packed digest.
- `diag.py` works in three steps:
  - it reproduces W's fixed router exactly and stops on any difference;
  - it then decomposes the logit error and evaluates R0_bf16, R0_bf16_acc, R1, R2 and R3;
  - finally it applies the decision rule fixed in [PREREG.md](PREREG.md).
- `summary.py` checks that the five receipts are byte-identical apart from timestamps.

Results: [RESULTS.md](RESULTS.md).
