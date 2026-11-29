# PREREG: 20261129-239-qwen-weight-cell-classes

Issue: #239. Lane: class48. Date (UTC): 2026-11-29 02:20. Base commit: 02d62eb63760fcaf68f47099c70f42aba04a7707.

CPU only. Design followed: `experiments/20261109-32-qwen-m3-design/DESIGN.md` (r3), sections 5.0 and 6.2. Everything this step adds lives in this experiment directory plus the generated ledger files; no file outside it changes and no `research/operators/` directory is added.

## Question

DESIGN 6.2 step 1 gives the trace-read weight cells of a Gated DeltaNet head exact classes: [-4,096, 4,095] for conv taps, gains (times sqrt(128)) and cA = exp(A_log), and [-2^17, 2^17) for dt_bias at F = 12. Its completeness check (`bounds.py` section C, `runs/bounds-r3.json`) used five quantiles of layer 0 of one checkpoint, and PR #231 put the 1,666 cells of layer 0, V head 0 (stock) through the class exactly. Do the honest conversions of these four tensors on all 48 DeltaNet layers, every head, both pinned checkpoints, fall in their classes, and how far does dt_bias alone place the softplus input from table format v1's [-8, 8)?

## Issue #239 checked against main

- Correct: the classes and F = 12 (DESIGN 5.0 table, 6.2 step 1); "five quantiles of layer 0 only" and "the other 47 DeltaNet layers are unmeasured" (6.2); the cA 5-bit note (6.2 table, cA integers 31 .. 2,765 at exponent 13); section 11 item 5b calls the softplus domain on real weights inferred; PR #231 checked layer 0, head 0 (stock only) exactly; the tensor shapes (conv1d [10240, 1, 4], norm [128], A_log [48], dt_bias [48]) and 48 linear_attn layers per checkpoint in the merged stream manifests.
- Wrong: "fetch about 4 MB per layer per checkpoint". By the merged manifests the four tensors are 82,176 bytes per layer and 3,953,664 bytes for all 48 layers of one checkpoint (7.9 MB for both), not 4 MB per layer.
- Imprecise: section 11 item 5b is about real weights and was later measured on recorded activations by PR #146 (abliterated only); the issue's own out-of-scope list already sends that to PR #146.

## Conversion rule (fixed now)

As DESIGN 5.0, with the exponent rule of the merged `research/weight-binding/wb_int.py` `exponent_of` (imported, not copied), one exponent per tensor per layer (the whole tensor, all heads), as `research/operators/qwen_m3a1/prepare.py` `conv()` does:

- conv taps: tensor `conv1d.weight` [10240, 1, 4], e_conv = exponent_of(max |v|), w = RNE(2^e_conv v).
- gains: tensor `norm.weight` [128] (shared by every head of the layer), v' = sqrt(128) v in float64, e_gain = exponent_of(max |v'|), w = RNE(2^e_gain v').
- cA: tensor `A_log` [48], v' = exp(A_log) in float64, e_A = exponent_of(max |v'|), w = RNE(2^e_A v').
- dt_bias: tensor `dt_bias` [48], dt_int = RNE(2^12 dt_bias). No exponent.

RNE is `numpy.rint` on float64 (round half to even). BF16 bytes are decoded as in `prepare.py` (upper 16 bits of a float32).

## Hypothesis

For both pinned checkpoints (stock `Qwen/Qwen3.8-27B` at 37561816e66b5b9153b1b64c10968c18c1e6f4a0, abliterated `huihui-ai/Huihui-Qwen3.8-27B-abliterated` at 739e3c5b89849f6c238ce1e5b70008612ae42cdd), every honestly converted integer of the four tensors on every one of the 48 DeltaNet layers lies in its DESIGN 6.2 class, and every chosen exponent (e_conv, e_gain, e_A) lies in DESIGN 5.0's admitted shift range 1..24.

## Metric

Per checkpoint and layer, from the integers only:
1. Chosen exponents e_conv, e_gain, e_A (dt_bias: 12).
2. Min and max integer per class (taps, gains, cA, dt_int), and the out-of-class count per class (taps of 40,960 values, gains of 128, cA of 48, dt_int of 48 per layer).
3. cA precision: significant bits of each head's cA_int (bit length of |cA_int|); per layer the minimum, the number of heads with at most 5 bits, and the number of heads with cA_int = 0.
4. Softplus offset from dt_bias alone: dt_int / 2^12 range per layer (min, max, reported as the integer range divided by 4,096), and the number of heads with dt_int < -32,768 (offset below -8) and with dt_int >= 32,768 (offset at or above 8).
5. Exponents outside 1..24: count.
6. Non-finite inputs: count (any is a stop for that tensor).

Totals over layers per checkpoint and over both. Also: per tensor, whether the stock and abliterated SHA-256 in the merged stream manifests are equal (read from the committed manifests, no fetch).

## Acceptance threshold

PASS iff, for both checkpoints, the out-of-class count is 0 for each of the four classes on every layer AND no chosen exponent lies outside 1..24 AND every fetched tensor's SHA-256 equals the merged stream manifest. Items 3 and 4 are descriptive: they have no bar and cannot fail; they are reported against [-8, 8) and against the 5-bit note of DESIGN 6.2.

The unit test (below) must pass before the registered analysis runs; if it fails, the analysis is not run and the result is "could not be built".

## Negative result

Any out-of-class integer: report checkpoint, layer, head (or channel / tap index), the class, and which side of the class (below or above), NOT the value; name the DESIGN row that must change (5.0 weight-tensor row or dt_bias row, and 6.2 step 1). An exponent outside 1..24 is reported the same way (checkpoint, layer, tensor, which side). This step chooses no new class and no new table format.

## Kill criterion

Hard stop 2026-11-29T04:20Z (130 minutes after the lane's first STATE line), wall clock, including any wait. Stop and report at once if: a fetched tensor's SHA-256 differs from the merged manifest (that tensor is not converted; the lane reports it and does not look for another source); the host answers 401 or 403 (stop, no credential search); a needed change to an existing file appears. Fetch budget: the four tensors of 48 layers of both checkpoints only, 3,953,664 bytes per checkpoint by the merged manifests.

## Runs

- F (fetch): once per checkpoint, the 192 tensors named above, by HTTP range with the merged `experiments/20261109-8-qwen-real-weights/fetch.py` `get()`, ranges and hashes from the merged `runs/stream-stock.json` and `runs/stream-abl.json`, into a data directory outside the clone (never committed). Each tensor's SHA-256 and byte length are checked against the manifest before it is used; the check is re-done at every analysis run.
- A1..A5 (analysis): the same analysis on the cached bytes, five separate processes, each writing its own run file. The conversion is deterministic, so the five outputs are expected to be byte-equal apart from the start time; no spread is claimed. A run is excluded only if it crashes, and that is reported.
- U (unit test): the converter and class checks on synthetic values at every class edge (see below), one run, written to its own file before A1.
- Debug: code is debugged only on synthetic tensors made in the unit test (no real weights), before F. No registered run happens before this file is committed.
- Cores 0-1 (`taskset -c 0-1`); expected well under 2 minutes of CPU and 1 GB, so no heavy-job gate.

Unit test cases (synthetic, no weights): exponent rule at the 4,095 / 4,095.5 boundary (largest that rounds to 4,095 keeps e; one that rounds to 4,096 drops e by one), largest exactly a power of two, all-equal tensor, negative extreme; class edges -4,096 and 4,095 in, -4,097 and 4,096 out; dt_int -2^17 and 2^17 - 1 in, -2^17 - 1 and 2^17 out, and dt_bias values whose RNE lands on those edges (including the half-even tie); exponent 1 and 24 admitted, 0 and 25 refused; softplus offset edges dt_int = -32,768 (in [-8, 8)), -32,769 (below), 32,767 (in), 32,768 (at or above 8); significant bits of 0, 1, 31, 32.

## Prior art

DESIGN 6.2 (r3) and `research/operators/qwen_m3/bounds.py` section C: completeness on five layer-0 quantiles (stock only). PR #68 (`experiments/20261109-8-qwen-real-weights/runs/weight-stats.json`): the quantiles. PR #231 (`experiments/20261121-229-qwen-m3a1-weight-side`): the 1,666 cells of layer 0 head 0, stock, in the classes by exact bits inside a proof. PR #146 (`experiments/20261112-136-deltanet-decay`): the softplus input ar + dt_bias on recorded activations of the abliterated checkpoint (8.1% outside [-8, 8)); that is the activation question and is not redone here. What is new: every value of the four tensors on all 48 DeltaNet layers of both checkpoints, the per-layer exponent admission check, and the dt_bias offset per head on every layer. General zkML quantisation (EZKL, zkLLM) picks scales per tensor in the same way; no new method here.

## Not in this step

The matrix weights (in_proj, out_proj; the WF question) are not fetched or checked. No proof and no relation: this is a count of integers an honest committer would produce, so a PASS says the classes do not refuse honest weights (completeness), not that the classes are enforced (that is PR #231's proof for one head). Activations are not touched: the softplus input on real tokens is PR #146's; here only the dt_bias offset is reported. No new class, shift range or table format is chosen. Rounding of other exponent choices (for example one cA exponent per head instead of per layer) is not studied.

## Amendments

### A1 (2026-11-29 02:35 UTC, after code, BEFORE any registered run and before any fetch)
Implementation choices the registration did not fix. None changes the hypothesis, a threshold or a case.
- Code: `classes.py` (conversion and class checks, imports `wb_int.exponent_of`), `test_classes.py` (run U), `analyse.py` (runs F and A1..A5). The unit test also covers a whole synthetic layer (numpy seed 23900) with a planted dt_bias above the class, a planted tap of 4,096 and a planted exponent of 25, so the negative path is exercised; and the BF16 decode.
- While writing the code, `test_classes.py` may be run to a file outside the repository, on its synthetic values only (no weights). Those runs are debug runs, not kept. The registered U run is the one committed under `runs/`, made once, after this amendment is pushed.
- F and A are one script: `analyse.py fetch` caches the bytes (run F, writes `runs/fetch-<ckpt>.json` with per-tensor hash match and byte count); `analyse.py analyse` re-checks every hash on the cached bytes and writes `runs/analysis-A<k>.json`. Out-of-class positions are recorded as (layer, index) only, at most 20 per class per layer.
- `summarise.py` reads A1..A5, checks they are equal apart from their start times, and writes `runs/summary.json` (totals and the per-layer table).

### A2 (2026-11-29 02:26 UTC, after runs U, F, A1..A5 and summary, BEFORE the run it covers)
The Metric's last item (stock vs abliterated SHA-256 equal per tensor) was registered but not written into A1's code. It is computed by a new script `compare_ckpts.py` from the committed `runs/fetch-stock.json` and `runs/fetch-abl.json` only (hashes already matched against the merged manifests), one run, written to `runs/ckpt-compare.json`. It is descriptive and has no bar; nothing in the threshold, the cases or the runs already made changes.

### A3 (written 2026-11-29 about 02:58 UTC, after all runs and after review of head abdd689; correction of times only)
The times typed into the header of this file and into A1 and A2 were wrong: none of them equals the time of the commit that carries the text. The header and the entries A1 and A2 are left as written; this entry is the correction. The record is the git commit order on this branch (committer times, `git log --format='%h %cI'`), read against the `started_utc` fields of the committed run files:

| text | time typed in it | commit | commit time (UTC) |
|---|---|---|---|
| registration (header) | 02:20 | 5ba43d8 | 2026-11-29T02:17:11Z |
| A1 | 02:35 | d37c97f | 2026-11-29T02:19:55Z |
| A2 | 02:26 | ec2d02e | 2026-11-29T02:22:45Z |

- The registration was committed first and alone (5ba43d8), before any code.
- A1 was committed (d37c97f, 02:19:55Z) before the first run file was made: run U, `runs/unit-test.json`, `started_utc` 02:20:07Z. The typed 02:35 would put A1 after every run; the commit order shows the opposite.
- A2 was committed (ec2d02e, 02:22:45Z, in the same commit as the run files of U, F, A1..A5 and the summary) before the compare run it covers: `runs/ckpt-compare.json`, `started_utc` 02:22:53Z, committed in acd0e4b (02:24:45Z). The typed 02:26 would put A2 after that run; the commit order shows the opposite.
- Both kinds of time are local clock readings (the committer's clock for commits, the run host's clock for `started_utc`), and the margins are small: 12 s for A1 and 8 s for A2. No outside clock is cited here. The time typed into this entry's own heading is approximate; its commit time is the record.

A3 changes no threshold, no case, no run and no number.
