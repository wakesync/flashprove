# Packed DeltaNet trace: CPU reference for one head (issue #240)

**M2 replay passes; equality of the packed output to M2 fails at 69/512 coordinates.** See the [registration](../../../experiments/20261129-240-qwen-packed-trace-ref/PREREG.md) and [results and corrections](../../../experiments/20261129-240-qwen-packed-trace-ref/RESULTS.md). The reference uses PR #68's integer `IntHead` (F12), stock layer 0, V head 0, four tokens from sequence start. It stores locally formed `s,t,y`; M2 uses its one-floor `cg` path. Reconstructing the stored `y` from its digits is not the M2 comparison.

## What the count and checks mean

- **88,703 1/3 limbs per V head per token; ratio 1.033099882.** Both are arithmetic on preassigned widths, dimensions and sharing, including 42 scalar limbs and the choice to store 2,816 extra remainder limbs. Criterion 1 cannot fail for this layout; synthetic input gives the same count. Only criterion 2 measures values. Five identical runs test determinism on one input, not replication.
- The corrected layout checks representability, all recompositions against the integers stored, and floor remainder bounds including `0 <= on_rr < on_sigma`. It separately compares S', o, replayed M2 `y` and stored `y` against `run_int`. Norm slacks are checked for limb fit, not separately constrained by tighter mathematical bounds.
- **97.8M entries/token** substitutes the fixed count into `count_m3` using the unverified 1.27 overhead and inherited dense counts. It is not measured memory, fit or prover size. No relation, verifier, commitment, CUDA, or proof; no result for other inputs, layers, accuracy, low-rank form, or chunk handoff. This is not the full M3 arithmetic.
- M3 design erratum: two limbs do not cover the pinned SiLU table for **s, SiLU q or SiLU k** (32,741 > 32,639). The maxima here were 20,264, 7,319 and 10,639. The synthetic max 48,986 is unclamped, not a table output. Widening all three costs +213 1/3 limbs/head/token (+0.25% of the design count, about +0.21M modeled entries/token); this needs its own issue. No width changed.

## Reproduction

`prepare.py` is the historical downloader and manifest builder. With the local data already present, no download is needed. The corrected diagnostics verify all 14 inputs against `runs/inputs.json` before loading. From the repository root, Python 3 + NumPy, use an empty output directory; each diagnostic file is created exclusively:

```sh
op=research/operators/qwen_packed_ref
python3 "$op/diagnostics.py" controls "$pr231_data" "$fixture_data" "$out/diag-controls-after.json"
python3 "$op/diagnostics.py" fixture "$pr231_data" "$fixture_data" "$out/diag-fixture.json"
python3 "$op/diagnostics.py" synthetic "$pr231_data" "$fixture_data" "$out/diag-synthetic.json"
```

To reproduce the **before** controls, use a separate checkout at `72992e8b`, copy only the current `diagnostics.py` alongside that checkout's original `packed_ref.py`, then use `controls` as above with a new `diag-controls-before.json` destination. Exit 1 is expected on that version, 0 on the corrected version. The outputs pin both sources and retain each expected and observed value.

For **historical** outputs only, use the code at `72992e8b` and new external output paths, never the committed files. `prepare.py "$pr231_data" "$fixture_data" "$out/inputs.json"` is the original preparation step; `packed_ref.py controls` checks the original edges and `compare_runs.py` compares all fields except the clock:

```sh
python3 "$op/packed_ref.py" controls "$out/controls.json"
python3 "$op/packed_ref.py" debug "$pr231_data" "$fixture_data" "$out/debug-synthetic.json"
for suffix in '' -rep2 -rep3 -rep4 -rep5; do
  python3 "$op/packed_ref.py" real "$pr231_data" "$fixture_data" "$out/real-head0-T4$suffix.json"
done
python3 "$op/compare_runs.py" "$out/repeats.json" "$out/real-head0-T4.json" "$out"/real-head0-T4-rep*.json
```
