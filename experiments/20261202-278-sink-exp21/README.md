# Synthetic sink denominator at Q21

This measures the error of rounded integer outputs against a no-table weighted mean on exactly the inputs in `PREREG.md`. There is no prover or verifier here. The harness independently recalculates both stored Decimal means, checks the frozen Q16 baseline, and only then scores Q21 with the same integer row function. A second integer path checks intermediate bounds and division witnesses. Results do not establish native model behavior, table minimality, or any proof cost.

From this directory, choose a fresh output directory (here `reproduction/`). Each invocation is a new CPU process and refuses to overwrite a receipt. Stop if a command fails. The frozen module requires the already installed mpmath 1.3.0 at import; neither table calculation uses it. Python `-B` prevents writing bytecode into the pinned source directory. No model files or network required.

```
taskset -c 0-1 prlimit --as=1000000000 python3 -B run.py --out reproduction/run-1.json
taskset -c 0-1 prlimit --as=1000000000 python3 -B run.py --out reproduction/run-2.json --previous reproduction/run-1.json
taskset -c 0-1 prlimit --as=1000000000 python3 -B run.py --out reproduction/run-3.json --previous reproduction/run-2.json
taskset -c 0-1 prlimit --as=1000000000 python3 -B run.py --out reproduction/run-4.json --previous reproduction/run-3.json
taskset -c 0-1 prlimit --as=1000000000 python3 -B run.py --out reproduction/run-5.json --previous reproduction/run-4.json
taskset -c 0-1 python3 -B summarize.py reproduction
```

All coordinates appear in fixture, row and coordinate order. `oracle` holds full decimal strings; `variants.R` is the candidate and C1/C2/C3 are wrong-answer controls. Each coordinate key joins to `oracle` and to its literal operands in the registration. The SHA-256 covers sorted compact JSON excluding `started_utc`, `elapsed_seconds` and the digest itself. Wall seconds cover evaluation and hashing, not final JSON write. The summary describes repeated executions of one fixed set, not independent samples.
