# Scoring the Q8 expert input

This is a numerical comparison, not a proof or a verifier. The router and the decoded-weight reference run from the frozen source specified in `PREREG.md`. `q8.py` follows the pinned W `widened.compute` body. Compare the two files: the changes are the expert operand/clip count, gate/up shift, bound checks, and reported input exponent. The score definitions, table lookups and reference operations stay in the same order. W `score.capture` observes the two original top-eight calls without altering either return. `measure.py` independently checks their hashes and the normalized integer weight hash. No output vector is stored.

## Reproduction

Use a separate checkout with a new receipt directory: do not overwrite or extend committed run files. Copy this experiment's `measure.py` and `q8.py` into a fresh sibling directory of `experiments/` at the pinned base, preserving F, R, W, A unchanged there. `EXPERIMENT` below names that new directory. Use Python 3.12 with NumPy 2.3.5 and generic tokenizers 0.22.1. No model-specific package. `BASE` is the read-only slice directory with `hdr8.bin`, `header.json`, `tokenizer.json` and `t/` as specified by R. `VIEW` is a new, nonexistent path on a local temporary volume for the private links/held-out pack. Commands below assume the environment variables have been set to these paths and `python` resolves to the pinned interpreter. Use a six-core CPU admission gate around the numerical commands on a shared host.

```sh
export OPENBLAS_NUM_THREADS=6 OMP_NUM_THREADS=6 MKL_NUM_THREADS=6
export PYTHONDONTWRITEBYTECODE=1 TOKENIZERS_PARALLELISM=false
taskset -c 0-5 python "$EXPERIMENT/measure.py" inputs "$VIEW" --base "$BASE"
taskset -c 0-5 python "$EXPERIMENT/measure.py" baseline "$VIEW"
taskset -c 0-5 python "$EXPERIMENT/measure.py" fixtures "$VIEW"
taskset -c 0-5 python "$EXPERIMENT/measure.py" candidate-1 "$VIEW"
taskset -c 0-5 python "$EXPERIMENT/measure.py" candidate-2 "$VIEW"
taskset -c 0-5 python "$EXPERIMENT/measure.py" candidate-3 "$VIEW"
taskset -c 0-5 python "$EXPERIMENT/measure.py" candidate-4 "$VIEW"
taskset -c 0-5 python "$EXPERIMENT/measure.py" candidate-5 "$VIEW"
taskset -c 0-5 python "$EXPERIMENT/measure.py" summary "$VIEW"
```

Stop after any nonzero exit; no continuation rule. Delete only the private view after use. Each baseline/candidate process builds the router table once, then scores the original and held-out sets in sequence. Receipt `status` means execution integrity; `sets.*.passes` is the fidelity decision. `sets.*.four_token_median_pass` is the separate prompt-level question. `runs/summary.json` reports dispersion across deterministic processes, not new prompts or independent replications. Widths come from the layout derivation in `PREREG.md`, not a circuit measurement.
