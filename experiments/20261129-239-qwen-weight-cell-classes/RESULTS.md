# RESULTS: 20261129-239-qwen-weight-cell-classes

Issue #239. PREREG: `PREREG.md` (first commit 5ba43d8, amendments A1 before any run, A2 before the run it covers, both by commit order; A3 corrects the times typed into the header, A1 and A2). Base main 02d62eb.

## Plain summary

Every honestly converted conv tap, gain, cA and dt_bias integer on all 48 DeltaNet layers of both pinned Qwen3.8-27B checkpoints lies in its DESIGN 6.2 class, and every chosen exponent is in 1..24. Registered verdict: **PASS** (0 out of class of 1,976,832 integers per checkpoint). That count is not 1,976,832 chances to fail: for taps, gains and cA (1,974,528 of the 1,976,832 integers per checkpoint) being in class follows from the exponent rule, which picks each tensor's exponent so that its largest magnitude rounds to at most 4,095, so an honest conversion cannot fail there; what could have failed in the class and exponent checks is the exponent admission (144 exponents per checkpoint, 288 over both, each required to be in 1..24) and the dt_bias class (2,304 values per checkpoint against a fixed class). The four tensors are byte-identical in the stock and abliterated checkpoints (192 of 192; what was compared is the SHA-256 per tensor, equal in both checkpoints and equal to the merged `experiments/20261109-8-qwen-real-weights/runs/diff.json`), so the two checkpoints give one answer, not two. dt_bias alone places the softplus input outside [-8, 8) on 17 of 2,304 heads (16 at or above 8, 1 below -8). cA keeps as few as 2 significant bits on some heads; 357 of 2,304 heads keep at most 5. All numbers are measured, unreplicated, from integer counts on one host; no proof.

## Verdict per registered item

| item | result | file |
|---|---|---|
| U: unit test of converter and class checks at every edge (31 cases, synthetic) | PASS, 31 of 31 | `runs/unit-test.json` |
| F: 192 tensors per checkpoint, SHA-256 and length equal to the merged stream manifests | PASS, stock 192 of 192, abl 192 of 192, 3,953,664 bytes each | `runs/fetch-stock.json`, `runs/fetch-abl.json` |
| Threshold: out-of-class count 0 for each class on every layer, both checkpoints | PASS, 0 (taps 0 of 1,966,080; gains 0 of 6,144; cA 0 of 2,304; dt_bias 0 of 2,304; per checkpoint). For taps, gains and cA (1,974,528 per checkpoint) in class follows from the exponent rule, so an honest conversion cannot fail this row there; only the 2,304 dt_bias values per checkpoint could have failed it | `runs/summary.json` `checkpoints.*.totals` |
| Threshold: no chosen exponent outside 1..24 | PASS, 0 of 144 per checkpoint (288 over both; 3 per layer). With the dt_bias class, this is the part of the threshold that could have failed | `runs/summary.json` `shift_outside_total`, `per_layer[*].e_conv`, `e_gain`, `e_A` |
| A1..A5 equal apart from time | yes (one integer digest 69aab6e1... in all five) | `runs/analysis-A1.json` .. `A5.json`, `runs/summary.json` |
| Checkpoint compare (descriptive, A2) | 192 of 192 tensors identical stock vs abl | `runs/ckpt-compare.json` |

## Numbers (measured, unreplicated; identical for both checkpoints)

All from `runs/summary.json` (totals and `per_layer`); per-layer detail and positions in `runs/analysis-A1.json`.

- **Integer ranges over all 48 layers.** Taps -4,032 .. 4,080 (class [-4,096, 4,095]); gains x sqrt(128) 351 .. 4,028; cA 2 .. 4,045; dt_int -36,608 .. 78,848 (class [-131,072, 131,071]). The taps' and gains' near-edge maxima are by construction: the exponent rule puts each tensor's largest magnitude in [2,048, 4,095]. So is the class membership of every tap, gain and cA integer: no value of a tensor is larger in magnitude than its largest, so for these three kinds only the exponent (1..24) could have failed. dt_bias's largest is layer 0's 78,848, the value DESIGN 6.2 already used, so the class headroom is unchanged at 1.66 times.
- **Exponents chosen.** e_conv in {12, 13}; e_gain in {7, 8}; e_A in {4, 5, ..., 13}. All inside 1..24. e_A = 13 on layers 0, 56, 58 and 61 only; most layers pick 6 to 10.
- **cA precision.** Smallest significant bits of a head's cA_int: 2 (layers 12, 28, 44); heads with at most 5 bits: 357 of 2,304; heads with cA_int = 0: 0. Per layer, heads with at most 5 bits range from 0 to 40 (layer 12: 40 of 48). The one-exponent-per-layer rule is the cause: a layer's largest A sets the exponent and its small-A heads keep few bits. DESIGN 6.2 recorded 5 bits from layer 0, where the exponent is 13. Per layer (`runs/summary.json` `per_layer[*].cA_min_bits`), the smallest head keeps 5 bits or more on 30 of 48 layers (0, 5, 10, 13, 16, 18, 20, 21, 22, 26, 29, 32, 34, 36, 37, 38, 42, 45, 48, 49, 50, 52, 53, 54, 56, 57, 58, 60, 61, 62; up to 10 bits) and fewer than 5 on 18 layers (1, 2, 4, 6, 8, 9, 12, 14, 17, 24, 25, 28, 30, 33, 40, 41, 44, 46), down to 2 bits on layers 12, 28 and 44.
- **Softplus offset from dt_bias alone (dt_int / 4,096).** Range -8.9375 .. 19.25. Heads with offset at or above 8: 16 of 2,304 (layer 0: 15 heads, 1, 6, 8, 18, 19, 20, 30, 31, 32, 36, 37, 38, 45, 46, 47; layer 58: head 16, offset 8.125). Below -8: 1 (layer 1, head 13, offset -8.9375). Inside [-8, 8): 2,287. This is the bias alone, before ar is added; it says on which heads the input starts outside the domain at ar = 0, not how often real tokens leave it (PR #146 measured that on activations).

## Where issue #239 was wrong or imprecise (checked against main)

- "Fetch about 4 MB per layer per checkpoint": the four tensors are 82,176 bytes per layer, 3,953,664 bytes per checkpoint (merged manifests, `runs/fetch-*.json`).
- The issue treats the two checkpoints as two measurements. The four tensors are byte-identical in both (`runs/ckpt-compare.json`), so "both pinned revisions" adds no independent data for these tensors.
- DESIGN 6.2's layer-0 integers (taps -2,096 .. 1,768, gains 2,274 .. 2,693, cA 31 .. 2,765, dt -23,424 .. 78,848) are reproduced exactly by layer 0 here (`runs/summary.json` `per_layer[0]`); the issue's description of them is correct.

## Which DESIGN rows this touches

None must change for completeness: no class refuses an honest weight. Two descriptive findings for the design owner, no change made here: (1) DESIGN 6.2's cA note ("smallest values keep 5 bits") was written from layer 0. Over the 48 layers the 5-bit floor holds on 30 and fails on 18, down to 2 bits on layers 12, 28 and 44 (an F-gate precision question, DESIGN 5.0 decay row, one exponent per layer). (2) The 19.3 of DESIGN 8.2 and 11 item 5b (cited there from PR #68, whose `runs/weight-stats.json` is layer 0 with maximum 19.25; dt_int 78,848 here) is layer 0, the only layer with many heads at or above 8 (15 of 48); one other layer (58) has one such head and one layer (1) has one head below -8.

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

## Text corrections after review (no number, run or verdict changed)

After the review of head abdd689 (PR #243, comment 7249586533), three things in the text were corrected; every figure added is recomputed from `runs/summary.json`:

- An earlier version of this file said the 5-bit cA note "holds for layer 0 only" and that the smallest heads are "coarser" on other layers. That was false by this experiment's own data: the floor holds on 30 of 48 layers and fails on 18 (cA precision above, and "Which DESIGN rows this touches").
- The plain summary and the threshold rows now say what the PASS could have failed on: the 144 exponents and the 2,304 dt_bias values per checkpoint, not the 1,974,528 tap, gain and cA integers.
- `PREREG.md` amendment A3 gives the commit times of the registration, A1 and A2 from git; the times typed into them were wrong and the old entries are left as written.
