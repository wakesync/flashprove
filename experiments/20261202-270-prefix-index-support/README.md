# Which addresses does sparse attention select?

`selection.py` translates the source rules cited in [PREREG.md](PREREG.md) one query at a time. `arrival.py` independently records raw arrivals and emits numbered latents or completed pools. It receives neither scores nor selected positions. `run.py` compares the two, including a hand check against literal addresses and two deliberately wrong address choices. The raw DeepSeek address and a normalized compressed ID are different coordinate spaces; the GLM result is a bit at each raw position, not a rank or a pool number.

## Reproduce

From this experiment directory, with CPython 3.12.3 on Linux. No packages, network, weights or model runtime needed. Write to a **new** directory, not the committed `runs/` directory. Each call creates one new file and refuses to replace it.

```sh
taskset -c 0-1 python3 -B run.py replay-local/replay-1.json
taskset -c 0-1 python3 -B run.py replay-local/replay-2.json
taskset -c 0-1 python3 -B run.py replay-local/replay-3.json
taskset -c 0-1 python3 -B run.py replay-local/replay-4.json
taskset -c 0-1 python3 -B run.py replay-local/replay-5.json
taskset -c 0-1 python3 -B summarize.py replay-local
```

Compare `counters`, `hand`, `controls`, `ring`, `omitted_at_513`, `address_digest` and the summary against `runs/`; start/end times and peak RSS are run-specific. The digest includes the complete physical DeepSeek rows (window then compressed, signed little-endian 32-bit arrays prefixed by length), or the GLM mask bytes in increasing key order. Iteration order is mode, n, profile, score pattern, as listed in `inputs.json`. Equality is checked BEFORE hashing, not inferred from a hash of the layout. `missing` and `extra` count address occurrences; a failed mask bit would be an absent or extra raw key. Non-monotone outside-capacity rows check only sorted, distinct eligible IDs of budget length; they do not have a score-free reference answer. No row is sampled.

No prover or verifier runs. In particular no verifier recomputes these positions, binds their values to weights, or checks an inference trace. The experiment tests two local readings of published rules, not runtime equivalence. Fixed outputs over five repeats are determinism, not five independent implementations.
