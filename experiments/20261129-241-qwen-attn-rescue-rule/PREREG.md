# PREREG: 20261129-241-qwen-attn-rescue-rule

Issue: #241 (part of #8, informs #35 and #32). Lane: attnrule (desk plus small CPU scripts; no model run, no weights, no proof, no verifier change). Date (UTC): 2026-11-29T02:33Z (the commit time is the record). Base commit: 02d62eb63760fcaf68f47099c70f42aba04a7707 (main).

This file is the first commit of the experiment, alone, before any experiment code. Review class B: everything this step adds lives in this directory, plus the generated ledger files.

## What was read before this file (disclosed, because it limits what "chosen from in-sample evidence" can mean)

All on main at the base commit: issue #241; `experiments/20261113-176-qwen-int-attn/` PREREG.md and RESULTS.md (PR #178, in sample); `experiments/20261114-204-int-attn-heldout/RESULTS.md` (PR #206, held out); `research/operators/qwen_ops/DH256-ROTARY.md` sections 1 and 2 (PR #180); `verifier/src/vf_attention_shape.h`; the lines of `verifier/src/cp_verify.cpp` and `verifier/src/vf_layers_check.inc` that use `CLAMP` and `CLAMPED_CELL_BOUND`; the no-overflow table of `docs/format/11-3-attention-segment.md`.

One script was run before this file: a schema peek that printed the file names under PR #178's and PR #206's `runs/` and the first record of PR #178's `layers.jsonl`, `cells.jsonl`, `prompt-rows.jsonl` and `attn-timing.jsonl`. No statistic was computed from any record.

Consequences, stated now:
- The per-layer tables in both RESULTS files were read, held-out ones included (issue #241 quotes them too). So the author already knows which layers fail in both runs, that the failing layers have E_v = 5, and where PR #206's five clamped entries sit. The direction of the answer (the value side) is anticipated from the printed in-sample table. What this registration fixes is the decision procedure, the prediction formula, the margin rule and the thresholds, before any of them is computed.
- PR #206's files are used below only for the five clamp locations PR #206's RESULTS section 2 already reports. They are used to CHECK the chosen rule, never to choose or adjust it. Because they were seen, the range axis of any later run on the same eight held-out prompts is not a blind test of the margin at those five locations.

## Where the issue text was checked against main (so far; more goes in RESULTS)

- "evaluate on PR #204's 8 held-out prompts": #204 is the issue; the pull request is #206 and the directory is `experiments/20261114-204-int-attn-heldout/`.
- "a q/k-only clamp of 1,665 is the narrow fallback": correct for DH256-ROTARY.md section 2a. But PR #178's and PR #206's C1665 arm lowered v to 1,665 as well (one clamp for q, k and v). The fallback's own operation (q and k at 1,665, v at 2,047) has no fidelity run on main.
- The other figures quoted in the issue (layers 31, 35, 39; medians within 0.0003; 1 and 4 clamped entries; "any rescue" not tried in both section 7 lists) match the two RESULTS files as read.

## Hypothesis

H (desk): the decision procedure below, applied to PR #178's committed in-sample records only, selects ONE primary scale rule for which (i) every implemented attention no-overflow and policy condition holds at dh = 256 in exact integer arithmetic under the score layout the rule names, and (ii) the registered in-sample prediction puts the median rel_y of layers 31, 35 and 39, and of every other attention layer, at or under 0.01. H is false if no candidate satisfies (i), or if the prediction for the selected rule exceeds 0.01 on any of the 16 layers.

Nothing here measures the rule. (ii) is a prediction carried over from other layers; a PASS of this step means "worth one registered run", not "fixed".

## Definitions (fixed now)

Records: PR #178's `runs/layers.jsonl` (per arm and layer: mx_q, mx_k, mx_v, Eq, Ek, Ev, sh, maxima, medians), `runs/cells.jsonl` (per arm, layer, prompt, head: rel_y), `runs/prompt-rows.jsonl` (per arm, layer, prompt: q_maxw, k_maxw, v_maxw). Query head h reads key-value head floor(h / 6).

**D1, description.** Per layer at C2047: for each tensor t in {q, k, v}, the occupancy maxw_t / 2,047 (how much of the cell the largest entry uses) and the exponent E_t; the median rel_y per key-value head group (6 query heads x 10 prompts = 60 cells each) and per prompt; the count of cells over 0.01 per group.

**D2, one-bit ratios from the paired arms.** For each (layer, prompt, head) cell, r = rel_y(C1665) / rel_y(C2047). A layer is "t-only" if exactly one of E_q, E_k, E_v differs between the arms, by exactly one bit, and that one is E_t. rho_t(layer) = the median of r over the layer's 240 cells. rho_t_min, rho_t_max = the smallest and largest rho_t(layer) over the t-only layers. Layers where two exponents differ are reported and not used. This is a natural experiment between two registered arms, not an arm designed to isolate a tensor; it says what one bit of E_t cost on those layers.

**D3, leave-one-prompt-out overshoot.** For each layer, tensor t and prompt p (C2047 rows): the exact fraction maxw_t(p) / max over p' != p of maxw_t(p'). r_t = the largest such fraction over the 16 layers and 10 prompts. The integers are RNE values at the fitted scale, so each fraction carries a rounding error of at most about 1 part in 800; that is stated, not corrected.

**Candidates (the issue's four).** V13: one extra bit on the value cell (value clamp 4,095, q and k unchanged). PKV: one value exponent per key-value head, 12-bit value cell. HQ: one query exponent per query head. M: a headroom margin (a policy every candidate carries; alone it can only cost bits).

**Decision procedure.**
1. Bottleneck tensor = the t with the largest rho_t_min among the classes that have at least one t-only layer.
2. If the bottleneck is v: primary = V13, alternative = PKV. If it is q: primary = HQ, alternative = V13. If it is k: none of the issue's four candidates addresses k; report the issue's negative for this candidate list.
3. Margin: for each tensor class t, m_t = the smallest element of the grid {1, 9/8, 5/4, 3/2, 2} with m_t >= r_t. If r_t > 2, the margin rule is reported as not available from this evidence. The fitted exponent is the largest integer E with m_t x mx_t x 2^E <= CL_t, computed with exact rationals from the committed mx_t; the softmax shift follows PR #176's registered rule (sh = E_q + E_k - 8, adjusted into 4..12).
4. Score layout: the primary rule is stated under DH256-ROTARY.md's narrow fallback (q and k clamp 1,665, legacy 32-bit score digit, kFD = 16), because that is the layout with no unbuilt lookup dependency. The same arithmetic is also reported under wide33 (q and k clamp 2,047, 33-bit digit, kFD = 17) as a second table, not as a second rule.
5. The rule is NOT adjusted after the check against PR #206's five clamp locations. If the in-sample margin does not cover one of them, that is reported as a known miss.

**Prediction (registered formula, a heuristic, not a measurement).** For a layer with C2047 exponents E and rule exponents E': pred = median rel_y(C2047) x rho_q_max^max(0, E_q - E'_q) x rho_k_max^max(0, E_k - E'_k) x F_v, with F_v = rho_v_min^-(E'_v - E_v) if the rule gains value bits and rho_v_max^(E_v - E'_v) if it loses them. Gains on q or k are given no credit. Assumptions, stated: the error factors multiply; one bit costs the same on every layer as on the t-only layers; the 10 prompts' medians carry over. Layers 31, 35 and 39 have identical exponents in both arms, so the paired arms contain NO direct evidence about them: for those layers the prediction is an extrapolation from layers that do pass. For V13 to bring layer 39 (0.01294) under 0.01 one extra value bit must cut its median by a factor of at least 1.294.

## Metric

- A (arithmetic, exact integers, no floats): for a parameter set (dh, q/k clamp, value clamp, Ty, lt, S, rx, u0, sh, kFD, score digit width), the left side, bound and verdict of every implemented condition of `AFork::shape()`: af-policy-kF (both halves), af-policy-sh, af-policy-C, N1, N2, N3, N4, N5, N6, N9; the largest q/k clamp admitted by N4 at every admitted C; the largest value clamp admitted by N6; and the layer-side sites of `cp_verify.cpp` whose bound uses the value clamp. u0 is derived with exact rational bounds on ln 2, not with floating point.
- D1, D2, D3 and the prediction as defined above, from the committed records.
- The rule's frozen exponent table (16 layers) computed from the committed mx values.

## Acceptance threshold

PASS iff all of:
- A1: the arithmetic script's unit tests pass, and they include exact reproduction of the constants already on main: PR #176 PREREG's N4 numbers (4,291,757,568; 4,296,873,984; 4,294,213,632; 4,299,351,552; 6,436,161,024), DH256-ROTARY.md section 2a's table, its section 2c table (eight rows) and its section 2d table (nHD and row intervals). A constant on main that the script does not reproduce is reported as a finding, not edited.
- A2: the primary rule passes every condition of Metric A at dh = 256, for every sh in 4..12, at lt = 10 and S = 12, rx = 8, under the narrow fallback layout, and every (lt, S) pair with lt in 2..16, S in 1..14 and lt + S + 1 <= 24 at the largest admitted C.
- B: the decision procedure selects a primary rule and the registered prediction is <= 0.01 on all 16 layers.
- C: the rule's integer definition, its admission consequences and the future run's PREREG text are committed as files.

FAIL (the issue's negative) if A2 fails for every candidate: then the note says which arithmetic would have to change. If A passes and B fails, the verdict is "arithmetic admits the rule, in-sample evidence does not predict a pass", reported as such.

## Kill criterion

Lane deadline 2026-11-29T04:50Z. Stop and report exactly where if: the work needs a change to any existing file; a script needs more than 5 minutes of CPU or 2 GB; the committed records do not contain what a definition above needs (then the definition is reported as not computable, not replaced).

## Runs

Deterministic scripts on committed files and on constants; one run each, no seeds, no variance (a repeat is bit-identical). Standard 3 (at least 5 runs) does not apply to exact arithmetic; stated as a deviation. Run files are written once, each with its UTC start time. The description script is debugged only on synthetic records with made-up values (in its tests); its first run on the committed records is the registered run. The arithmetic script has no registered data; its tests are its run.

## Prior art

In this repo: `verifier/src/vf_attention_shape.h` (N1 to N9, CLAMP shared by q, k, v); `research/operators/qwen_ops/DH256-ROTARY.md` (PR #180: N4 alternatives at dh = 256, wide33 and the 1,665 q/k-only fallback, recomputed there with a desk script that is not committed as a tested module); `DQ-NE-D.md`; PR #178 and PR #206 (the two integer-attention runs; "any rescue" listed as not tried in both); `scales/README.md` (the fit rule). Outside: mixed-precision and per-channel quantisation of transformer activations (Q8BERT; LLM.int8() keeps outlier features in higher precision; SageAttention smooths K before INT8), integer-only softmax attention (I-BERT, Softermax), calibration with headroom or percentile clipping in post-training quantisation (Banner et al. 2019, analytical clipping; Nagel et al. 2021, white paper), lookup-proved softmax in zkML (zkLLM tlookup; EZKL). None gives a value-cell rule for a max-subtracted table softmax under a fixed score-digit budget at head size 256. New here: the choice of one rule from committed in-sample records by a registered procedure, with its admission arithmetic redone exactly and a tested script for it.

## What is NOT in this step

The rule is not run on any model: no fidelity number for it exists after this step, in sample or held out. No bar is relaxed. Integer projections, q/k norm, rotary, gate and o_proj are not touched. No verifier, prover or parameter-file change is made or designed in detail; "what changes for admission" is a list of obligations, not an implementation and not a soundness argument. Passing N4 or N6 is not admission of Qwen's attention, which is still refused elsewhere (dq != d, partial rotary, theta0, dh > 128). No public headline.

## Amendments

(empty at registration)

### A1, 2026-11-29T02:52Z, before the registered run of `describe.py` on the committed records and before `n4_arith.py report` (implementation choices; no threshold, formula or procedure changes)

Written after the code and its tests exist and before either script has touched a committed record. Nothing below was chosen with a result in view: `describe.py` has run only on the synthetic records of `test_describe.py`.

- **Which layout B is judged on.** Decision procedure step 4 states the primary rule under the narrow fallback and reports wide33 as a second table. Criterion B's verdict is therefore the narrow-fallback table's (q and k clamp 1,665, value clamp 4,095). The wide33 table's prediction is reported next to it and does not enter the verdict.
- **Prediction baseline.** The formula's E are arm C2047's exponents and its median is arm C2047's, for both layouts. Under the narrow layout a layer whose q or k exponent is lower than C2047's is charged rho_q_max or rho_k_max per lost bit, as registered. If a needed one-bit ratio does not exist (no t-only layer for that tensor), the layer's prediction is reported as not available and counts as over the bar.
- **The check against PR #206's five clamp locations.** The committed record is the integer RNE(x 2^E) at the arm's exponent, not x. So the entry's size at the rule's exponent is known only to within half a unit of the arm's grid, scaled. The check reports `fits` only if the whole interval is inside the rule's clamp and `undecided` if the clamp falls inside the interval. It is a check; step 5 stands (no adjustment).
- **Where the value clamp enters outside `shape()`.** Metric A's "layer-side sites" is implemented as the site "o" of `cp_verify.cpp` (`q9`: A = dq x BC x BWw, where BC bounds a cell of o), evaluated for BC = 2,048 and 4,096 at every shift the KL range test admits, for each digit form and for 4 and 5 residual-stream limbs, with dq = 6,144. The clamp table's row size (FC shape with a 13-bit output) is reported as a number, not as a condition of the verifier.
- **Run files.** `runs/describe.json` (the registered run), `runs/n4-report.json`, `runs/unit-tests-n4.json`, `runs/unit-tests-describe.json`. Each is written once; the scripts refuse to overwrite.

### A2, 2026-11-29T03:00Z, AFTER the registered run and after its numbers were read (one post hoc descriptive script; no verdict depends on it; the rule is not changed)

- **What was noticed.** `runs/describe.json` reports that all five of PR #206's clamp locations fit the rule. Reading it against PR #178's table showed something the registered check does not say: at layer 23 the held-out value entry (RNE 2,317 at C2047's exponent) is 2,317 / 1,772 = 1.3076 times the in-sample maximum at the same exponent, which is MORE than the registered value margin 5/4. The entry fits under the rule only because a power-of-two exponent leaves more headroom than the margin asks for at that layer, not because the margin covers it.
- **What is added.** `headroom.py`: per layer and tensor, the rule's actual headroom CL_t / (mx_t 2^E_t) as an exact fraction of committed numbers, the layers where it is below the largest overshoot ratio among PR #206's five reported locations, and which layers gain a value bit over C2047. Output `runs/headroom.json`, written once. It uses PR #206 only for those five locations (already seen, already disclosed).
- **What does not change.** Decision procedure step 5 stands: the margin grid, the margins and the rule are not adjusted. Criteria A1, A2, B and C are judged as registered. The script's output goes in RESULTS as a post hoc description and as a stated weakness of the margin rule.
- **Not debugged on registered data.** The script has no test of its own; its one function is a three-term exact fraction. Its first run on the committed records is the run that is committed.

### A3, 2026-11-29T03:45Z, AFTER all earlier runs were read (one more post hoc descriptive script; no verdict depends on it; the rule is not changed)

Written by a continuation instance of this lane (the first instance reached its run-time limit after committing `runs/headroom.json`).

- **What was noticed, while drafting the future run's registration text.** Under the narrow layout the rule's exponents look, layer by layer, no finer than PR #178's C1665 arm for q and k, and exactly one bit finer for v with a clamp of 4,095 instead of 1,665. If that holds on all 16 layers, every entry that would clamp under the rule also clamped in PR #206's C1665 arm on the same inputs. PR #206 reports four clamped entries in that arm and `runs/describe.json` says all four fit under the rule. The rule's clamp count on PR #206's eight prompts would then be implied (zero) by numbers already committed, and a later run on those prompts could not test the margin at all.
- **How it was noticed, disclosed.** Two read-only helper scripts outside the repository compared the exponent tables and printed PR #206's clamp list; one of them also summed the per-layer clamp counts in PR #206's `runs/layers.jsonl` (totals 1 and 4, the figures PR #206's RESULTS already reports). That sum is a use of a PR #206 file other than the location list; it gave nothing beyond the reported totals, and the committed script does not read that file.
- **What is added.** `implied_clamps.py`: for each layout and each PR #178 arm, the layers and tensors where the rule's clamp threshold in real units, `(CL + 1/2) / 2^E` as an exact fraction, is below the arm's; and, where it is nowhere below, the implied clamp count. Output `runs/implied-clamps.json`, written once. From PR #206 it takes only the five reported clamp locations. It relies on two of PR #206's own statements without re-deriving them: that its clamp list is complete and that it used PR #178's exponents unchanged.
- **What does not change.** The rule, the margins and criteria A1, A2, B and C. The output goes in RESULTS as a post hoc description and in `FUTURE-PREREG.md` as a disclosure.
- **Not debugged on registered data.** The script has no test of its own. Its first run on the committed records is the run that is committed. The helper comparison described above did see the answer first; that is why this is labelled post hoc.

### A4, 2026-12-01T10:55:02Z, after review (text corrections only)

Review found two statements in the write-up that say more than the runs show. Layer 23's held-out value overshoot exceeds the 5/4 margin: this is a known miss, as registered in decision step 5, even though the entry fits the clamp. Only the headroom computation for this finding was post hoc. Step 5 requires reporting, not rejection or adjustment. A2 is partly met as registered: the kFD occupancy and C policy rows were evaluated at (lt, S) = (10, 12), not at the other 181 shapes. A1 and C still pass; B still passes as a prediction only. No run is added, repeated or changed; no threshold, class, case, count or rule changes.
