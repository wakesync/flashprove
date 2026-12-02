# RESULTS: 20261129-240-qwen-packed-trace-ref

**Registered verdict, one head, four tokens: M2 replay PASS; packed-output equality FAIL (69 of 512 coordinates differ).** Criterion 1 passes by construction. Criterion 2 passes on the reading that compares M2's replayed `y` with `run_int`; the original checker omitted one remainder bound. If the registered `y` is the output actually laid out, criterion 2 fails. Recomposition of a stored value is not equality to the harness.

Issue #240. [Registration](PREREG.md) first and alone at `838c388`; A1 precedes the registered run. A2 records the post-review corrections. The nine original files in `runs/` are history. The `diag-` files below explain them, not additional registered runs or evidence of replication.

| Criterion | Observation or calculation | Source |
|---|---|---|
| 1. Count ratio in [0.9, 1.1] | PASS: **88,703 1/3** limbs per V head per token, ratio **1.033099882**, from preassigned widths, dimensions and sharing. Computable before any run and identical on synthetic input; cannot fail for this layout. | `runs/real-head0-T4.json`, `runs/debug-synthetic.json`: `summary` |
| 2. Value fit and equality | All stored fixture values fit and recompose to themselves; S' and o match M2. M2 replay `y`: 0/512 differences. Stored `y`: **24, 2, 25, 18** differences in token order (max absolute differences 10, 3, 10, 9). The old `harness_checks` only compared the replay. | `runs/real-head0-T4.json`; `runs/diag-fixture.json`: `result.comparisons`, `result.summary` |
| Repeats and controls | Five identical executions of **one** fixture test determinism, not five observations of the count or independent replication. Original edge controls passed; they did not test `on_rr` through the layout. | `runs/repeats.json`, `runs/controls.json` |

Only criterion 2 measures anything: fit, actual ranges and recompositions, and equality of specific arrays on stock layer 0, V head 0, from sequence start. `IntHead.gated_norm` computes M2's `cg` and uses one floor for `cg*w`; the packed path floors `s*w` to `t`, then applies the quantized gain and a second floor to obtain `y`. Neither arithmetic path was changed.

## Count arithmetic, per V head per token

| Group | Design | Reference | How counted |
|---|---:|---:|---|
| S' and its floor remainder | 81,920 | 81,920 | 16,384 values each, at 3 and 2 limbs |
| Per-channel vectors | 3,328 | 3,328 | 128 channels, registered widths |
| Shared q/k vectors | 597 1/3 | 597 1/3 | one QK head per three V heads |
| B: scalars | 16 | 42 | explicit widths for gates and norm scalars, charged per V head |
| C: additional floor remainders | not itemized | 2,816 | 2,304 per-channel plus 512 shared; a storage choice |
| **Total from preassigned widths** | **85,861 1/3** | **88,703 1/3** | **ratio 1.033099882**, independent of values |

A is 85,845 1/3 slots; B replaces a flat 16. C prices explicit remainder storage; the need to bound a floor remainder does not establish that a prover would commit separate limbs rather than use lookup keys. The 2,816 is neither a demonstrated shortfall nor a bound for another implementation.

**97.8M entries/token** (97,828,892 instead of 95,057,841) is a substitution in `count_m3`: 48 V heads × 48 layers / 3 limbs per entry, **unverified** overhead 1.2696 and inherited dense counts. Not measured memory, fit or prover size. Source: `runs/real-head0-T4.json`, `summary.entries_per_token_with_built_head_COUNTED`.

## Observed ranges: registered fixture, corrected diagnostic

Extrema below come from `runs/diag-fixture.json`, `result.arrays`; grouped rows show the union. Balanced digits lie in [-128, 127] by construction; representability requires that the residue after the assigned width be zero.

| Array | Assigned limbs | Min .. max | Limbs needed |
|---|---:|---|---:|
| S' | 3 | -6,482 .. 17,375 | 2 |
| conv out v, v | 3 | -697 .. 122,142 | 3 |
| M | 3 | -3,007 .. 1,707 | 2 |
| delta | 3 | -66 .. 29,057 | 2 |
| o | 3 | -1 .. 93 | 1 |
| w | 2 | -68 .. 3,662 | 2 |
| s = SiLU(z) | 2 | -1,141 .. 20,264 | 2 |
| t | 3 | -258 .. 14 | 2 |
| packed y | 4 | -2,384 .. 147 | 2 |
| conv out q, k | 3 | -23,973 .. 11,311 | 2 |
| SiLU q; SiLU k | 2 | -1,141 .. 7,319; -1,141 .. 10,639 | 2 |
| q^, k^ | 2 | -627 .. 2,585 | 2 |
| k-norm e1 | 3 | 3,476 .. 36,794 | 3 |
| output norm Rc | 5 | 660,764,199 .. 1,126,548,798 | 4 |
| q L2 remainder | 5 | 179,288 .. 930,894,677 | 4 |

**Historical field corrections.** In `runs/real-head0-T4.json` and `-rep2` through `-rep5`, `arrays[].min_value` was seeded with zero. These 18 rows should read (source: `diag-fixture.json`, `result.corrected_minima`):

| Arrays, in order | True minima, in order |
|---|---|
| a, beta | 3,956; 443 |
| on_sigma, on_Rc, on_e1, on_e2, on_rr, on_gap | 61; 660,764,199; 4; 41; 10; 2 |
| qn_sigma, qn_e1, qn_e2 | 4,792; 3,795; 208 |
| kn_sigma, kn_e1, kn_e2 | 7,458; 3,476; 2,742 |
| rconv_v, rconv_k, rem_qhat, rem_khat | 2; 20; 179,288; 26 |

`runs/debug-synthetic.json` also included zero in its extrema; `diag-synthetic.json:result.corrected_minima` lists each replacement. The debug file's `s_gate.recomposition_mismatches=0` and `summary.detail.recomposition_exact=true` excluded out-of-width values. Comparing **all** stored integers with their recomposed digits gives **16 mismatches, false**. The fixture has zero mismatches; neither correction changes a width or slot count.

**Remainders and slacks.** The historical real files report `null` for `on_rr.remainders_out_of_exact_class`; `summary.detail.remainders_in_exact_class=true` did not test this reciprocal floor. The diagnostic actually tests `0 <= on_rr < on_sigma`; `(rr, sigma)` = (10,79), (58,61), (40,104), (75,97), all valid. All listed fixed floor divisors and the q/k rounding remainders' token-specific `2s` bounds are checked. The norm square-root witnesses `e1 = N - sigma²` and `e2 = 2*sigma - e1` have mathematical range `[0, 2*sigma]`; `on_gap = sigma - 1 - on_rr` has range `[0, sigma)`. These are constructed quantities checked for limb fit and recomposition, **not** separately constrained to those tighter slack bounds or tested as norm identities by the layout.

## SiLU width erratum against the merged M3 design

Two balanced signed bytes top out at 32,639. The pinned F12 table reaches 32,741; the [independent review](https://github.com/wakesync/flashprove/pull/247#issuecomment-7308687093) identifies seven legal rows, 4089 through 4095, above the limit. **All three** two-limb arrays, `s_gate`, `silu_q` and `silu_k`, fit this fixture only (maxima 20,264, 7,319, 10,639); the width does not cover the table image. Seed 240's maximum 48,986 and 16 failures are unclamped M2 SiLU, not table outputs.

Widening all three by one limb costs `128 + 128/3 + 128/3` = **+213 1/3 limbs per V head per token** (about 0.25% of the design count). At 48 × 48 heads/layers this is +491,520 model limbs or +163,840 entries before overhead, about +208,008 entries/token at the inherited factor. Widening only `s` costs +128, not the all-three correction. Three limbs cover the finite table, not unbounded mathematical SiLU. This design erratum needs its own issue; the registered widths remain unchanged.

## Provenance and deviations

Producer SHA-256 for each file under `runs/`. The historical manifest, controls and repeat comparison do not embed a source hash: for these three, the digests identify the corresponding committed scripts, not a contemporaneous source attestation.

| Files | Producer and digest |
|---|---|
| `inputs.json` | `prepare.py` `d531ddd95a675dd1f7f261600f2c2c1ea5b8353d22386105e71b0b8bd5e54ca5` (manifest, not a timed run) |
| `controls.json`, `debug-synthetic.json`, `real-head0-T4.json`, `real-head0-T4-rep2.json` through `-rep5.json` | original `packed_ref.py` `ea4d0b5c26889dd94713a8810ddde1620452ff661bbe4dd25bca2ba699e82f6d` |
| `repeats.json` | `compare_runs.py` `62d972a6ead263e0d4bb0f06ef26ab7ec2108c257bb524047e48e3837c88d066` |
| `diag-controls-before.json` | `diagnostics.py` `d85ec8756d76b5433510f7ed88a758c49f2a19d51f9573aafc99b72f1091e174` with the original `packed_ref.py` above |
| `diag-controls-after.json`, `diag-fixture.json`, `diag-synthetic.json` | same diagnostic driver, corrected `packed_ref.py` `1111904c7611f1d56dc390fd4f963624ff7f006d2e07c82f83cd7ebfe1a8904a` |

The controls use the same test source on both versions: 12 failed before, 12 passed after, including a swapped output target that reverses which comparison passes. Each diagnostic records the digests of the imported M2 and count code, verifies the 14 local inputs against `inputs.json` before use, and is outside the registered verdict.

The [Opus review](https://github.com/wakesync/flashprove/pull/247#issuecomment-7250848757) records an earlier synthetic-only debug attempt on November 29 at 02:54:28 UTC (source `07bd5059`), before the committed 02:56:33 synthetic debug (`ea4d0b5c`). Apart from clock, source digest and two row names, the results agreed. Neither was a fixture run. The two output readings and original checker omissions above qualify the registration; no registered run, width or bar changed.

Issue #240's “no other fetch” did not hold: the original lane fetched 51,200 bytes (four embedding rows and one input norm missing from PR #231), SHA-checked against merged manifests. The fixture is defined in PR #88's `q1_forward.py` and used by PR #124. The issue's `reference_m2.py` is synthetic-only; the integer real-weight head is PR #68's `real_head.py`. The issue's 95,057,841 and 88% are outputs of `count_m3`.

**Not established:** a proof, CUDA kernel, relation, sumcheck, lookup arrays, memory or fit, replication, other inputs/heads/layers/windows, accuracy, the low-rank form or chunk handoff. This lays out M2-based values with locally formed `s,t,y`; it does not implement M3's 362-scaled q, cA decay or table lookups.
