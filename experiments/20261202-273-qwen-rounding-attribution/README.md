# Which rounding changes the output?

[Results](RESULTS.md) and [registration](PREREG.md). The comparison reconstructs both historical coefficient/output endpoints before it assigns a cause to any output difference. It proves nothing cryptographically: there is no verifier. The CPU runner checks hashes and recomputes the signed-byte decode, integer floors and interval-certified rounding decisions. Its M2 and packed paths share upstream projection code. It does not test another head or BF16 accuracy.

## Reproduction

Use a full checkout at this PR head, Python 3.12.3, NumPy 2.4.3, standard library; no model package. From the repository root, choose fresh external `CACHE` and `OUT` paths (`CACHE` must not exist, `OUT/runs` and `OUT/ENV.json` must not exist). Do not use the committed `runs/` as an output directory. Set single-threaded BLAS and OMP. Example Bash commands (the trap removes only the newly created cache):

```bash
E=experiments/20261202-273-qwen-rounding-attribution
OUT=$(mktemp -d)
CACHE="$OUT/weights"
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
trap 'rm -rf -- "$CACHE"' EXIT
set -e
taskset -c 4-6 python3 "$E/prepare.py" "$CACHE" "$OUT/runs"
for i in 1 2 3 4 5; do
  taskset -c 4-6 python3 "$E/measure.py" "$CACHE" "$OUT/runs/run-$i.json"
done
taskset -c 4-6 python3 "$E/summary.py" "$OUT/runs"
```

Allow the registered transfer only once; stop on first provenance or harness fault. `FAIL` with a completed fixture is a scientific outcome, not a harness fault. For the reported measurements each comparison went through the shared CPU job gate; it caps its own address space and runtime. Metadata queries select revision ids only; every weight URL names the pinned commit. `prepare.py` uses #266's range plan with a second check against #266's fetch receipt before the first byte. The repository receives hashes, aggregate counts and integer output labels only, not the weight data or real gate, gain, coefficient or normalized-channel values.
