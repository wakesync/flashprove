# RESULTS: 20261129-239-qwen-weight-cell-classes

Issue #239. PREREG: `PREREG.md` (first commit 5ba43d8, amendments A1 before any run, A2 before the run it covers). Base main 02d62eb.

## Plain summary

Every honestly converted conv tap, gain, cA and dt_bias integer on all 48 DeltaNet layers of both pinned Qwen3.8-27B checkpoints lies in its DESIGN 6.2 class, and every chosen exponent is in 1..24. Registered verdict: **PASS** (0 out of class of 1,976,832 integers per checkpoint). The four tensors are byte-identical in the stock and abliterated checkpoints (192 of 192), so the two checkpoints give one answer, not two. dt_bias alone places the softplus input outside [-8, 8) on 17 of 2,304 heads (16 at or above 8, 1 below -8). cA keeps as few as 2 significant bits on some heads; 357 of 2,304 heads keep at most 5. All numbers are measured, unreplicated, from integer counts on one host; no proof.

## Verdict per registered item

| item | result | file |
|---|---|---|
| U: unit test of converter and class checks at every edge (31 cases, synthetic) | PASS, 31 of 31 | `runs/unit-test.json` |
| F: 192 tensors per checkpoint, SHA-256 and length equal to the merged stream manifests | PASS, stock 192 of 192, abl 192 of 192, 3,953,664 bytes each | `runs/fetch-stock.json`, `runs/fetch-abl.json` |
| Threshold: out-of-class count 0 for each class on every layer, both checkpoints | PASS, 0 (taps 0 of 1,966,080; gains 0 of 6,144; cA 0 of 2,304; dt_bias 0 of 2,304; per checkpoint) | `runs/summary.json` `checkpoints.*.totals` |
| Threshold: no chosen exponent outside 1..24 | PASS, 0 | `runs/summary.json` `shift_outside_total` |
| A1..A5 equal apart from time | yes (one integer digest 69aab6e1... in all five) | `runs/analysis-A1.json` .. `A5.json`, `runs/summary.json` |
| Checkpoint compare (descriptive, A2) | 192 of 192 tensors identical stock vs abl | `runs/ckpt-compare.json` |

## Numbers (measured, unreplicated; identical for both checkpoints)

All from `runs/summary.json` (totals and `per_layer`); per-layer detail and positions in `runs/analysis-A1.json`.

- **Integer ranges over all 48 layers.** Taps -4,032 .. 4,080 (class [-4,096, 4,095]); gains x sqrt(128) 351 .. 4,028; cA 2 .. 4,045; dt_int -36,608 .. 78,848 (class [-131,072, 131,071]). The taps' and gains' near-edge maxima are by construction: the exponent rule puts each tensor's largest magnitude in [2,048, 4,095]. dt_bias's largest is layer 0's 78,848, the value DESIGN 6.2 already used, so the class headroom is unchanged at 1.66 times.
- **Exponents chosen.** e_conv in {12, 13}; e_gain in {7, 8}; e_A in {4, 5, ..., 13}. All inside 1..24. e_A = 13 on layers 0, 56, 58 and 61 only; most layers pick 6 to 10.
- **cA precision.** Smallest significant bits of a head's cA_int: 2 (layers 12, 28, 44); heads with at most 5 bits: 357 of 2,304; heads with cA_int = 0: 0. Per layer, heads with at most 5 bits range from 0 to 40 (layer 12: 40 of 48). The one-exponent-per-layer rule is the cause: a layer's largest A sets the exponent and its small-A heads keep few bits. DESIGN 6.2 recorded 5 bits from layer 0, where the exponent is 13; on other layers the smallest heads are coarser.
- **Softplus offset from dt_bias alone (dt_int / 4,096).** Range -8.9375 .. 19.25. Heads with offset at or above 8: 16 of 2,304 (layer 0: 15 heads, 1, 6, 8, 18, 19, 20, 30, 31, 32, 36, 37, 38, 45, 46, 47; layer 58: head 16, offset 8.125). Below -8: 1 (layer 1, head 13, offset -8.9375). Inside [-8, 8): 2,287. This is the bias alone, before ar is added; it says on which heads the input starts outside the domain at ar = 0, not how often real tokens leave it (PR #146 measured that on activations).

## Where issue #239 was wrong or imprecise (checked against main)

- "Fetch about 4 MB per layer per checkpoint": the four tensors are 82,176 bytes per layer, 3,953,664 bytes per checkpoint (merged manifests, `runs/fetch-*.json`).
- The issue treats the two checkpoints as two measurements. The four tensors are byte-identical in both (`runs/ckpt-compare.json`), so "both pinned revisions" adds no independent data for these tensors.
- DESIGN 6.2's layer-0 integers (taps -2,096 .. 1,768, gains 2,274 .. 2,693, cA 31 .. 2,765, dt -23,424 .. 78,848) are reproduced exactly by layer 0 here (`runs/summary.json` `per_layer[0]`); the issue's description of them is correct.

## Which DESIGN rows this touches

None must change for completeness: no class refuses an honest weight. Two descriptive findings for the design owner, no change made here: (1) DESIGN 6.2's cA note ("smallest values keep 5 bits") holds for layer 0 only; across layers the floor is 2 bits (an F-gate precision question, DESIGN 5.0 decay row, one exponent per layer). (2) DESIGN 8.2 / 11 item 5b's "dt_bias alone reaches 19.3" is the only layer whose bias puts many heads above 8; one other layer (58) has one such head and one layer (1) has one head below -8.

## NOT established

- Any proof or enforcement. This counts integers an honest committer would produce (completeness of the classes); that the classes are enforced in a proof is PR #231's result for one head of one layer only.
- The matrix weights (in_proj, out_proj): not fetched, not checked (the WF question, out of scope).
- The softplus input on real tokens (ar + dt_bias): not measured here; PR #146 did that for the abliterated checkpoint.
- Any precision or fidelity consequence of the 2-bit cA heads: reported, not evaluated.
- Other conversion rules (per-head cA exponents, other F): not studied.
- Independent replication: none; one host, one implementation (conversion code reuses the merged `exponent_of`).

## Reproduce

From the repository root, Python 3 with NumPy, network access to the model host:

```sh
python3 experiments/20261129-239-qwen-weight-cell-classes/test_classes.py <fresh>/unit-test.json
python3 experiments/20261129-239-qwen-weight-cell-classes/analyse.py fetch stock <data_dir> <fresh>/fetch-stock.json
python3 experiments/20261129-239-qwen-weight-cell-classes/analyse.py fetch abl <data_dir> <fresh>/fetch-abl.json
python3 experiments/20261129-239-qwen-weight-cell-classes/analyse.py analyse <data_dir> <fresh>/analysis-A1.json A1   # and A2..A5
python3 experiments/20261129-239-qwen-weight-cell-classes/summarise.py <fresh> <fresh>/summary.json
python3 experiments/20261129-239-qwen-weight-cell-classes/compare_ckpts.py <fresh> <fresh>/ckpt-compare.json
```

Fetch: about 8 MB in total, a few minutes of HTTP range requests here. Analysis: under 1 s per run.
