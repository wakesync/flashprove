# Checking the asymmetric expert activation

This tests one integer function, not a proof or a verifier. Two local Decimal readers start from the supplied integer projections. They do not execute either model. `lowering.py` builds and checks the Q16 table; only the integer lookup, two caps and signed ties-to-even division produce candidate Q12 outputs. `run.py` scores that candidate and the two named wrong-semantics controls separately. Source pins, sizes, line ranges and hashes are in `ENV.json`; the transcriptions and the complete ordered input set are in `PREREG.md`.

To reproduce, use the Python version in `ENV.json`, from this directory on Linux. Use a new output directory; no overwrites, model files, packages or network access needed. Stop on any nonzero exit; do not resume a stopped run. These commands produce the lossless witnesses in each receipt and the summary statistics:

```sh
set -e
taskset -c 0-1 python3 -B run.py reproduction/run-1.json
hash=$(python3 -m json.tool reproduction/run-1.json | awk -F '"' '/"result_sha256"/ {print $4}')
for i in 2 3 4 5; do
  taskset -c 0-1 python3 -B run.py "reproduction/run-$i.json" --expect-hash "$hash"
done
taskset -c 0-1 python3 -B summarize.py reproduction
```

Compare `result_sha256` rather than the file hash: UTC starts, wall time and peak RSS are intentionally outside the deterministic payload. `scores` counts a pair as failed if its cap operands differ **or** its absolute error exceeds the bar. These are not measurements of proof resources, native precision, or whole-expert fidelity.
