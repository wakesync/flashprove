# 20261129-222-silu-repairs

A desk note for issue #222: which repairs of the SiLU stage of the Qwen M3 integer MLP a statement
could carry, with the exact worst-case error of each against RNE(2^12 silu(gw / 2^12)) over the
whole range-checked class |gw| < 2^23, and the ledger rows each one moves. The answer and the
numbers are in `RESULTS.md`; the registered plan and its amendments are in `PREREG.md`.

## What is proved here, and what is not

Nothing is proved in the cryptographic sense: no prover or verifier runs, no statement is built.
What the scripts establish is arithmetic:

- the exact target T(gw) for every integer |gw| < 2^20 by verified enclosures in Python integers,
  and for 2^20 <= |gw| < 2^23 by a tail lemma whose conditions the script checks;
- for 22 registered candidate operators, the exact maximum of |s - T| over the whole class
  (enumeration up to 2^20, both ends of each affine tail beyond);
- the rows of `research/operators/qwen_m3/bounds.py` that contain the SiLU image bound, recomputed
  as exact integers with each candidate's bound (the rows are copied into `ledger.py` with
  attribution; `bounds.py` is imported and read, never edited);
- for the branch and excess lowerings, a small predicate ("these cells satisfy these relations")
  evaluated on listed cell assignments at the real format and exhaustively on a toy format.

Not covered: any token measurement, any model or weight, any built proof, the soundness of a real
statement, the m class, gw outside the range-checked class. See "What is NOT established" in
`RESULTS.md`.

## Files

| file | what it is |
|---|---|
| `PREREG.md` | registered plan (first commit, alone), three pre-run amendments, a dated note and a post-review text amendment |
| `silu_core.py` | exact target, candidate definitions, the worst-case finder |
| `ledger.py` | copied `bounds.py` rows with the image bound as a parameter, the new lowering rows, the h class rows |
| `relation.py` | the relation model of the lowering (a predicate on cells) |
| `unit_tests.py`, `unit_tests.json` | unit tests U1 to U6 and their output (run 3, all pass) |
| `unit_tests.run1-failed.json`, `unit_tests.run2-failed.json` | the two earlier outputs, kept unchanged (see Deviations in `RESULTS.md`) |
| `compute.py` | the registered computation; `--toy` is the debug mode on a synthetic class |
| `debug/toy.json` | toy-mode output, used for debugging before the registered run |
| `runs/run-1.json`, `runs/run-2.json` | the two registered runs, byte-identical |
| `runs/table.md` | the 22-row table written by run 1 |
| `runs/run-1.time`, `runs/run-2.time` | `/usr/bin/time -v` of each run |
| `ENV.json` | commits, inputs with hashes, toolchain, hardware |
| `RESULTS.md` | answer, ranked table, ledger rows, selector argument, deviations |

## Reproduce

From the repository root, Python 3.12 standard library only, single-threaded, about 13 s and
260 MiB per run on the host of `ENV.json`. Write to a new path: the committed run files are not to
be overwritten.

```
python3 experiments/20261129-222-silu-repairs/unit_tests.py /tmp/unit_tests.json
python3 experiments/20261129-222-silu-repairs/compute.py /tmp/run.json --table /tmp/table.md
sha256sum /tmp/run.json experiments/20261129-222-silu-repairs/runs/run-1.json
```

The two hashes of the last line should be equal
(`bdafccf530b2529b05b80fe0aeb44e29f5e9eb08d6e90ca4c07b12d2d1bfb4e6`). `unit_tests.py` exits non-zero
if any of U1 to U6 fails; its output holds a wall-time field, so its hash is not expected to match
`unit_tests.json`.

Where each number of `RESULTS.md` sits in `runs/run-1.json`: `target` (the exact target and the
tail lemma), `candidates[*].windows`, `.own_ranges`, `.means`, `.at_largest_honest_gw` (errors),
`candidates[*].ledger` and `.ledger_at_exact_image_descriptive` (rows), `relation_cases` and
`unbound` (the selector), `statement_cost` (counts through `count_m3.py`). The 36 in `ledger.h`
uses the class edges. The honest bound (B = 34) and the two rows that enforce B = 36 with five
keys are derived under “Ledger rows” in `RESULTS.md`; the scripts do not implement that lowering.
