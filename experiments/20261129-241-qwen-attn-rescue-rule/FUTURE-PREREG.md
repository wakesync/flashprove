# FUTURE-PREREG: text for the one run that would test rule V13 (issue #241, milestone item 3)

This is a draft registration, committed as a file so that the run can be registered without a second look at any data. **It is not a registration and nothing here has been run.** The lane that runs it copies the sections below into the PREREG.md of its own experiment directory as that directory's first commit, alone, fills the three marked blanks (issue number, date, base commit), and changes nothing else. A change it needs goes under that file's Amendments, dated, before the run.

The rule is `RULE.md` of this directory. Its exponents are frozen in `runs/describe.json` (`rule.exponents.narrow-1665`, 16 layers), sha256 `968e5d305f65a694f04b71a333c1a7eda0dd29b4dc58433021fc4a774f4d95a7`.

---

# PREREG: <YYYYMMDD>-<issue>-qwen-attn-v13-heldout

Issue: #<to be filed> (part of #8). Lane: <name>. Date (UTC): <when written>. Base commit: <main sha that contains this directory>.

## What was seen before this registration (disclosed)

- The rule was chosen from PR #178's in-sample records by the procedure registered in `experiments/20261129-241-qwen-attn-rescue-rule/PREREG.md`. Its author had read both PR #178's and PR #206's per-layer tables before that registration.
- The five clamp locations PR #206 reports on these same eight held-out prompts were seen, and the rule was checked against them (all five fit; `runs/describe.json`, `check_pr206_clamp_locations`). So H_R below is NOT a blind test at those five locations.
- One of them is larger than the rule's value margin covers: layer 23, 2,317 against an in-sample 1,772, a ratio of 1.3076 against a margin of 5/4. This is a known miss, as registered in decision step 5 of the rule's PREREG, even though the entry fits the clamp. The rule was not adjusted. Only the headroom computation for this finding was post hoc (`runs/headroom.json`). The rule's value headroom is below 1.3076 at layers 47 (1.2631) and 51 (1.2995).
- The held-out per-layer medians of PR #206 at the OLD scales were seen. No held-out number at the rule's scales exists.
- **The clamp count of this run on these eight prompts is already implied by committed numbers, so H_R below is not a test of the margin.** Under the narrow layout the rule's exponents are, on all 16 layers, at or below PR #178's C1665 exponents for q and for k, and exactly one above for v with a clamp of 4,095 against 1,665 (`RESULTS.md` section 6 of the rule's directory). So any entry that would clamp under the rule also clamped in PR #206's C1665 arm. That arm reports exactly four clamped entries over all layers and prompts, and all four fit under the rule. A correct evaluator must therefore count zero clamped entries on these prompts. Whether the margin transfers to prompts nobody has looked at is not something this run can show.

## Hypothesis

H_F: with the frozen exponents of rule V13 (q and k clamped at 1,665, v clamped at 4,095), upstream's integer attention meets the per-head bar on every one of the 16 full-attention layers of abliterated Qwen3.8-27B on the eight held-out prompts: median rel_y <= 0.01 and max rel_y <= 0.05 over the layer's 192 (prompt, head) cells.

H_R: with the same frozen exponents, no q, k or v entry exceeds its clamp and no arithmetic guard fails, on every layer and prompt. On these prompts the clamp half is not an open question (see the disclosure above): committed numbers imply zero. Only the guard half is open.

Each is judged on its own. H_F is falsifiable by one layer.

## Metric

- rel_y per (layer, prompt, query head): relative L2 of the integer head output against the float64 head output, as PR #178's `rel_heads` computes it (before reshape, gate and o_proj). 16 layers x 8 prompts x 24 heads = 3,072 cells.
- Clamped entries: the count of q, k and v entries whose RNE exceeds the tensor's own clamp (1,665 for q and k, 4,095 for v), with layer, prompt, tensor and head, as PR #206's `heldout.py` records them. Clamped entries are clamped and the cell is still computed and reported.
- Guard failures: the integer core's own assertions (exact integer scores and accumulators), as recorded by `heldout.py`.
- Descriptive, no bar: pooled median; per-layer max |RNE| / clamp per tensor; the post-gate, post-o_proj relative error per prompt; the same cells in sample (the fit prompts), as a check that the frozen table is the one this file names.

## Acceptance threshold

Unchanged from PR #204's registration; no bar is relaxed or added.

- H_F PASS iff every layer has median rel_y <= 0.01 AND max rel_y <= 0.05 over its 192 cells.
- H_R PASS iff zero clamped entries and zero guard failures over all layers and prompts (all or nothing).
- Validity (both needed for either verdict): V1 the float path's output is bit-equal to PR #88's `q1_forward.attention` on every prompt and layer (as `heldout.py` checks); V2 the two determinism prompts give bit-identical integer outputs when computed twice; V3 the exponents used equal the frozen table on every prompt and layer, and the table's sha256 is the one above.

Outcomes, all reportable with the same care: both PASS; H_F FAIL (the value bit did not fix the layers, or the narrower q and k cost more than predicted); H_R FAIL by a guard failure; H_R FAIL by a non-zero clamp count (reported as the FAIL it is, and also as a contradiction with committed numbers that the write-up must explain: an evaluator fault, a wrong table, or a wrong statement in PR #206); invalid by V1, V2 or V3. An H_R PASS here must not be reported as "the margin transferred".

Registered expectation, stated so it can be wrong: the in-sample heuristic of `experiments/20261129-241-qwen-attn-rescue-rule` predicts in-sample medians of 0.00631, 0.00627 and 0.00756 on layers 31, 35 and 39 and 0.00939 on layer 43. That is a prediction for the fit prompts from other layers' one-bit ratios. It is not an acceptance threshold here.

## Fit and evaluation

- Fit: none in this run. The exponents were fitted on PR #124's 10 frozen prompts (the `mx_q`, `mx_k`, `mx_v` of PR #178's `runs/layers.jsonl`, sha256 `73404d471b069f1944d4a518e7ea8544d4a2c53a17bd3d554ca0f2a677713aee`) with margins 9/8, 9/8, 5/4, and are read from the frozen table. Nothing is fitted, refitted or adjusted on the evaluation prompts.
- Evaluation: PR #204's eight held-out prompts, `experiments/20261114-204-int-attn-heldout/prompts-heldout.json` (sha256 `5eb89d2366e7e15ad4a330c6b52eebad64b3789423a6e934364b11a8b404f117`), 541 tokens, teacher-forced through the float64 reference forward exactly as in PR #206.
- One arm: V13 under the narrow layout. The wide33 table of `RULE.md` is not run.

## Code, and the one interface that is missing

Issue #241 asks for the evaluation "with `heldout.py`". As it stands on main that file cannot run the rule unchanged, for two reasons read from its source:

1. `heldout.py` and PR #178's `int_attn.arm_prompt` take ONE clamp per arm and apply it to q, k and v. The rule needs 1,665 for q and k and 4,095 for v.
2. `heldout.py` reads its exponents from PR #178's `runs/layers.jsonl` by a pinned hash and refuses any other table.

So the run needs a new evaluator file in its own experiment directory. Existing files are imported, never edited. The evaluator:

- imports PR #178's `int_attn.py` unchanged (sha256 `357feafac4f3d6a3786d5ab4f484cd1b69eb29a879a72bbfa48cb6bfa248d0a7`) and calls its `quant` three times with the per-tensor clamp, then its `int_core`, `attn_parts`, `float_o`, `finish`, `rel_heads`, `rel` unchanged;
- reuses by import whatever of PR #206's `heldout.py` can be used unchanged, and has its own versions of at least `load_table` (new path, new hash, per-tensor clamps), `eval_frozen` (three clamps) and the per-layer loop that calls them; how much of the rest can be imported as is was not worked out here;
- has unit tests, written and run before the registered run, on synthetic integer arrays only: that with all three clamps equal to 2,047 and PR #178's own table it reproduces `int_attn.arm_prompt` bit for bit; that an entry of 3,000 in v is not clamped at 4,095 and is clamped at 2,047; that a wrong table hash is refused.
- Debug only on the fixture PR #206 used ("The capital of Italy is", stock layers 0 to 3), which is in neither prompt set. No run of the registered suite, at any size, before the registered run.

## Kill criterion

One run. Budget: 60 minutes of elapsed time from the moment the heavy-job gate grants the slot, logged; one hard stop for the lane, fixed at registration. The 60 minutes are a cap, not an estimate. PR #206's run of two arms took 18 min 43 s of wall time with a peak process-tree RSS of 6.09 GB (decimal) on 6 cores of the shared host (its `ENV.json`); how the time splits between the float reference and the integer arms was not measured here. Stop and report exactly where if: a validity check fails; the process tree passes 10 GB RSS; the evaluator needs a change to an existing file.

## Runs

One deterministic run, no seeds. Spread is over (prompt, head) cells per layer. Determinism is checked inside the run (V2). Standard 3's five runs do not apply to a deterministic integer computation; stated as a deviation. Run files are written once.

Resources: CPU only, 6 cores, through the heavy-job gate and the big-memory lock; weights read by HTTP range request one layer at a time and never written to disk, each tensor's SHA-256 checked against the merged manifests of PR #124, exactly as PR #206 did. Checkpoints: `Qwen/Qwen3.8-27B` at 37561816e66b5b9153b1b64c10968c18c1e6f4a0 and `huihui-ai/Huihui-Qwen3.8-27B-abliterated` at 739e3c5b89849f6c238ce1e5b70008612ae42cdd.

## Prior art

PR #178 (in sample, both clamps), PR #206 (held out, frozen scales, both axes FAIL), `research/operators/qwen_ops/DH256-ROTARY.md` (the score layouts), and `experiments/20261129-241-qwen-attn-rescue-rule` (the rule, its arithmetic, its stated weakness). Outside the repo: see that directory's PREREG "Prior art".

## What is NOT in this run

No proof, no verifier or prover change, no admission. A PASS says the integer arithmetic with these scales is close enough to float on eight prompts, open loop, one block at a time; it says nothing about end-to-end tokens, other prompts, or whether a verifier can admit the three clamps soundly. The alternative PKV is not run. The margin is not tuned and not tested: a test of range transfer needs prompts that were not seen when the rule was written, which is a separate registration and is not designed here.

## Amendments

(empty at registration)

---

## The frozen table this text refers to (copied from `RULE.md`, for the reader; the run reads `runs/describe.json`)

| layer | mx_q | mx_k | mx_v | C2047 fit E_q E_k E_v sh | rule (narrow) E_q E_k E_v sh | headroom q | k | v | wide33 E_q E_k E_v sh |
|---|---|---|---|---|---|---|---|---|---|
| 3 | 0.668039 | 12.2653 | 7.05503 | 11 7 8 10 | 11 6 8 9 | 1.2170 | 2.1211 | 2.2673 | 11 7 8 10 |
| 7 | 0.662265 | 14.2515 | 8.45876 | 11 7 7 10 | 11 6 8 9 | 1.2276 | 1.8255 | 1.8911 | 11 6 8 9 |
| 11 | 0.812793 | 14.5503 | 9.45032 | 11 7 7 10 | 10 6 8 8 | 2.0005 | 1.7880 | 1.6927 | 11 6 8 9 |
| 15 | 0.662047 | 17.9159 | 6.7523 | 11 6 8 9 | 11 6 8 9 | 1.2280 | 1.4521 | 2.3690 | 11 6 8 9 |
| 19 | 0.574431 | 18.1364 | 9.97603 | 11 6 7 9 | 11 6 8 9 | 1.4153 | 1.4344 | 1.6035 | 11 6 8 9 |
| 23 | 0.837149 | 20.2531 | 13.8457 | 11 6 7 9 | 10 6 7 8 | 1.9423 | 1.2845 | 2.3106 | 11 6 7 9 |
| 27 | 0.686449 | 21.6609 | 27.6994 | 11 6 6 9 | 11 6 6 9 | 1.1843 | 1.2010 | 2.3100 | 11 6 6 9 |
| 31 | 0.730817 | 23.0375 | 42.796 | 11 6 5 9 | 10 6 6 8 | 2.2249 | 1.1293 | 1.4951 | 11 6 6 9 |
| 35 | 0.737285 | 19.7726 | 38.3008 | 11 6 5 9 | 10 6 6 8 | 2.2054 | 1.3157 | 1.6706 | 11 6 6 9 |
| 39 | 0.795357 | 20.8431 | 32.1708 | 11 6 5 9 | 10 6 6 8 | 2.0443 | 1.2482 | 1.9889 | 11 6 6 9 |
| 43 | 0.861951 | 20.0702 | 55.1601 | 11 6 5 9 | 10 6 5 8 | 1.8864 | 1.2962 | 2.3200 | 11 6 5 9 |
| 47 | 0.842134 | 18.276 | 50.6574 | 11 6 5 9 | 10 6 6 8 | 1.9308 | 1.4235 | 1.2631 | 11 6 6 9 |
| 51 | 0.837644 | 17.0112 | 49.2379 | 11 6 5 9 | 10 6 6 8 | 1.9411 | 1.5293 | 1.2995 | 11 6 6 9 |
| 55 | 0.905258 | 15.1418 | 34.8955 | 11 7 5 10 | 10 6 6 8 | 1.7961 | 1.7181 | 1.8336 | 10 6 6 8 |
| 59 | 0.950804 | 14.6247 | 94.5129 | 11 7 4 10 | 10 6 5 8 | 1.7101 | 1.7789 | 1.3540 | 10 6 5 8 |
| 63 | 0.888884 | 12.5641 | 133.384 | 11 7 3 10 | 10 6 4 8 | 1.8292 | 2.0706 | 1.9188 | 10 7 4 9 |
