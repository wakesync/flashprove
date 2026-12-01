# One-head packed DeltaNet reference (#240)

**M2 replay passes; packed-output equality fails at 69/512 coordinates.** See [RESULTS](RESULTS.md) for the two readings of the [registration](PREREG.md), including the missing original reciprocal bound. `runs/diag-*.json` are post-review diagnostics; the original nine files are unchanged.

The 88,703 1/3 limbs per V head per token and ratio 1.033099882 are arithmetic on preassigned widths. Criterion 1 cannot fail for this layout and gives the same answer on synthetic input. Only criterion 2 measures values. Five identical executions tested determinism on one input, not replication. The 97.8M entries/token substitution inherits dense counts and an unverified 1.27 overhead; it is not measured memory, fit or prover size.

The two-limb SiLU widths fit **this** fixture's s, SiLU q and SiLU k, not the pinned table image. Widening all three costs +213 1/3 limbs/head/token (+0.25%, about +0.21M modeled entries/token); this is a merged M3 design erratum needing its own issue, not a change to registered widths. [Operator and reproduction instructions](../../research/operators/qwen_packed_ref/README.md).
