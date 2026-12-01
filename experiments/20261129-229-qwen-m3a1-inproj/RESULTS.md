# RESULTS: 20261129-229-qwen-m3a1-inproj

Issue #229, sub-step (c). PREREG: [PREREG.md](PREREG.md) (first commit 8ce57884, alone; amendment A1 committed before any registered run; amendment A2 added one negative test after the registered results were known and before its own run). Code: [`research/operators/qwen_m3a1c/`](../../research/operators/qwen_m3a1c/README.md). Environment: [ENV.json](ENV.json).

**Verdict: PASS on all four observed verdict conditions (16 registered runs), with a deviation from the registered two-entry construction: the [Astra reviewer](https://github.com/wakesync/flashprove/pull/242#issuecomment-7308734369) found only one changed entry in each of N4a, C1 and C2.** The one test added afterwards by amendment A2 (N6) was also rejected; it is reported separately and is not part of the registered threshold. The run measurements are unreplicated, on one shared loaded CPU host at the harness's research setting. Reviewer calculations are identified separately. None of this establishes a security level.

## In plain words

PR #231 put the 3,288,706 integer weights of one Gated DeltaNet head of the real Qwen3.8-27B (layer 0, V head 0) into a committed table and stopped before any computation used the matrix weights. This step is the first proved computation that does: for one token, with the layer's normed input public, a proof shows that 514 committed output values (the head's q, k, v, z, a and b projections) are the rounded products of that input with the committed in_proj rows, as an equation in the proof's field. It needed no new protocol block and no change to an existing source file (coverage row OP-R22 and one results row): LIN already sends the combination of table rows it is asked about as a message, and the input is applied to that message by one extra linear claim. Five honest proofs verified. Every negative test was refused, and both edge cases that must pass did.

The proof checks a field equation, not a bound on the matrix weights. Without a bound ruling out wrap, integer rounding is not guaranteed. Small weights suffice for such a bound but are not necessary.

## The statement (as built)

- **Public:** the run configuration (codes, plans, setting), the layout (table rows 1..514, their shifts 13 / 14 / 16, the cell classes), the table's key (root and record), and the input a (5,120 integers, every |a_j| <= 2,047; in the first query of the trace chain and of LIN's first chain).
- **Committed:** the table (all 3,288,706 weights as field elements); 1,028 output cells x_r, rem_r and their bits.
- **Proved:** (1) every x_r in [-2^23, 2^23) and every rem_r in [0, 2^(s_r)), by exact bits; (2) on the trace, sum_r eq(rho, r) (2^(s_r) x_r + rem_r - 2^(s_r - 1)) = v, rho drawn after the trace root with the table's name and a already bound; (3) LIN's message W equals g^T M for g[r] = eq(rho, r) on rows 1..514 (LIN's own claims, under the table's one-time test); (4) the caller's claim sum over j < 5,120 of a_j W[j] = v. Together: for all 514 rows, sum_j a_j M[r][j] + 2^(s_r - 1) = 2^(s_r) x_r + rem_r in the field, except with probability at most 10 / |E| over rho in the idealised argument (cells and table fixed before rho). That bound is not the error of the compiled proof.
- **Rows covered:** all 514 in_proj rows of the head, as registered. No subset.
- **The verifier** checks the class of a first, builds every relation, the row weights and the caller's claim itself from public data and its own transcript. It reads no weight and no output cell.
- **The public input:** token id 760 (first token of prompt p01 of the merged real-weights experiment), a = RNE(2^5 h), h the float64 zero-centred RMS norm of its embedding row with layer 0's `input_layernorm.weight`. SHA-256 of a (int32 little endian): `8ff01091b52c3a184c4f882b89a6509dc17af9e7c8e3a6db4bf58393c9ad9a24`. [`runs/inputs-head0.json`](runs/inputs-head0.json) records 4,988 nonzero coefficients out of 5,120 (`input.nonzero`, `input.length`); only those columns contribute to this token's products. The class check passed. The values are not in the repository; in the proof they are public, not committed.

## Registered items

Refusal lines are quoted from the run files. Source lines are those of this PR's head; in the binary of the 16 registered runs (commit f89780a) the two `qm3a1c.cpp` lines were 120 and 331.

| item | registered | result | verdict |
|---|---|---|---|
| honest proof | accepted 5 of 5 (seeds 1..5) | 5 of 5 accepted | PASS |
| N1a output cell +1, v from the trace | rejected | trace accepted; rejected by LIN: "LIN second part: the proximity test on the request's own group (Eval, the public input on W, Dot)" (`qm3a1c.cpp` line 342) | PASS |
| N1b output cell +1, v from the table | rejected | rejected on the trace chain: "BASE: the masked message in the proof does not satisfy the linear claim" (`blocks/iop/base_case.h` line 225) | PASS |
| N2a one in_proj weight +1, proof honest over the changed table, checked under the unchanged table's key | rejected | rejected on the trace chain: "a nonce does not give the proof of work that its round asks for" (`blocks/chain/rounds.h` line 516) | PASS |
| N2b the prover holds the unchanged table, its outputs are the changed table's | rejected | trace accepted; rejected by LIN, same line as N1a | PASS |
| N3a public input changed after the proof | rejected | rejected on the trace chain, nonce (`rounds.h` line 516) | PASS |
| N3b proof bound to the changed input, outputs for the old one | rejected | trace accepted; rejected by LIN, same line as N1a | PASS |
| N4a x = 2^23 (out of class), field equation true by a changed table | rejected | rejected on the trace chain, BASE (`base_case.h` line 225); LIN not run | PASS |
| N4b rem out of class, same value of 2^13 x + rem | rejected | rejected on the trace chain, BASE (`base_case.h` line 225) | PASS |
| N5 public input value 2,048 | rejected | rejected before any proof is read: "admission: a public input value is outside [-2047, 2047]" (`qm3a1c.cpp` line 122) | PASS |
| C1 x = 2^23 - 1 | accepted | accepted | PASS |
| C2 x = -2^23 | accepted | accepted | PASS |
| check 4: the program's integer outputs equal the numpy script's | holds in every honest run | 5 of 5 (`outputs_match_reference: true`; the program stops before proving if they differ, `qm3a1c.cpp` line 458) | PASS |

Added by amendment A2, after the 16 results were known (not part of the threshold):

| item | registered in A2 | result |
|---|---|---|
| N6 output cell +1, W fitted so that the caller's claim on W is true | rejected | trace accepted; rejected by LIN, `qm3a1c.cpp` line 342 |

What each refusal does and does not show:

- **N1a, N2b, N3b** are refused where the composition says they must be: the trace is consistent with itself and in class, W is the honest g^T M, and the caller's claim (the input applied to W) is the false one. This is the new piece doing its work.
- **N6** is the complement: the caller's claim and LIN's (Eval) are true about the W that was sent, but that W is not g^T M. Only LIN's (Dot), which ties W to the table at a point drawn after W is fixed, can refuse it. It did. The refusal string is the same as N1a's because the request's own proximity test batches (Eval), the caller's claim and (Dot) into one check; the run does not say which of the three failed. That N6 fails on (Dot) is by construction of the case, not read from the output.
- **N2a and N3a** are refused at the first check that reads the verifier's own first query: the table's name and the input are bound there, so another key or another input changes the transcript and the recorded proof-of-work nonce no longer fits. As PR #231's H1: this tests transcript binding, not the weights. N2b and N3b are the versions in which the transcript matches and the claim itself has to refuse.
- **N1b, N4a, N4b** are refused on the trace: a hostile prover that replaces each claim's target by its local value fails the proximity test. N4a's x = 2^23 is outside the output class. Its [run record](runs/case-N4a-x-out-of-class-claim-true.json) says `lin_why: not run: the trace chain was refused`. N4a is not an acceptance or a rejection by LIN's table test.
- **C1 and C2** passed the full verifier at the two in-class edges. These are the two accepted out-of-weight-class tables. The [Astra reviewer's integer calculation](https://github.com/wakesync/flashprove/pull/242#issuecomment-7308734369) explains the construction in all three cases: `forced()` updates two addresses in row 1, but one Bézout coefficient is zero on this input. Only one entry per table changes and lies outside the weight class, rather than two as registered and as the source comment above `forced()` suggests. All three constructed rows satisfy the rounding equation over the integers without wrap. The acceptances demonstrate missing weight-class enforcement, not a difference between field and integer arithmetic.

Raw outputs: `runs/honest-seed{1..5}.json`, `runs/case-*.json` (each written once, each with its UTC start time), `runs/summary.json` (the 16 registered runs), `runs/summary-a2.json` (the same plus N6), `runs/inputs-head0.json` (hashes of the weights and the input; no values).

## Measured (unreplicated, shared loaded host, single-threaded runs on cores 8-13)

| quantity | value |
|---|---|
| table | as PR #231: 595 x 8,192 matrix, 3,288,706 weights |
| rows covered / output cells / product columns / log length / relations | 514 / 1,028 / 20,178 / 15 / 39,328 |
| claims batched in the request's own test | 6 (the fixture of `lin_world.h` has 5) |
| commit of the table, s (n = 5) | median 3.607, sd 0.021, min 3.595, max 3.647 |
| prove (trace + LIN), s (n = 5) | median 1.009, sd 0.060, min 0.969, max 1.122 |
| verify (admission + trace + LIN), s (n = 5) | median 0.104, sd 0.003, min 0.103, max 0.110 |
| peak RSS, kB (n = 5) | median 488,424, min 485,648, max 488,552; N2a 853,560 (two tables in one process) |
| trace proof bytes (n = 5) | median 420,792, min 420,472, max 420,856 |
| LIN proof bytes (n = 5) | median 225,080, min 223,864, max 225,240 |

What varies between the 5 honest runs: the prover's private randomness (seeds 1..5): table tails and pads, so the root and record, masks, the transcript's challenges, and the proof bytes. Verdicts did not vary. The table is committed afresh in each run. The caller's claim adds no prover message: W is sent by LIN anyway. The verifier's time includes building the row weights (514 values) and the caller's claim (4,988 terms). These numbers are not compared with PR #231's: other cores, other day, other load.

## What bounds the matrix weights that now take part

- **Commitment versus dependence.** The table commitment fixes all 514 × 5,120 = 2,631,680 addressed entries (rows 1..514, columns 0..5,119). Using the committed input counts above, the [Astra reviewer](https://github.com/wakesync/flashprove/pull/242#issuecomment-7308734369) counts 514 × 4,988 = 2,563,832 entries with nonzero coefficients and 514 × 132 = 67,848 with zero coefficients. The latter remain committed but cannot affect this token's products. N2b kept the keyed table unchanged and supplied output cells computed for a different table. The trace passed and LIN refused; no weight was changed under the same key.
- **Their RANGE is still not proved.** Nothing in this step, or on main, shows that a table entry is an integer in [-4,096, 4,095]. WF, the range proof on committed weights, exists for upstream's Maverick layout only; no Qwen layout was built here. The honest table's small weights (|w| <= 3,584 by the conversion, PR #231) suffice to rule out wrap. The proof does not establish such a bound for an arbitrary table. C1 and C2 show that it accepts out-of-class entries; neither they nor N4a exhibited wraparound.
- What the classes add on their own: 2^(s_r) x_r + rem_r takes fewer than 2^41 values, so given the table and a the pair (x_r, rem_r) is unique. The outputs are therefore bounded integers whatever the table holds; their interpretation as integer rounding requires ruling out wrap, not necessarily bounding each weight.
- **Not used in this input projection:** columns 5,120..8,191 of rows 1..514, row 0 and the out_proj rows 515..594. PR #231's row-0 tie is not repeated. The restriction to nonzero input coefficients applies to the caller's claim, not to LIN's table test or its evaluations.

## Deviations and things a reviewer should know

- **A2 is a test added after results were seen.** The 16 registered runs were complete and committed (be7f1ff) when N6 was written, and N6's outcome on the synthetic fixture was known before its registered run. It is evidence about the composition, not part of the registered threshold.
- **Two binaries.** The 16 registered runs used the binary built from the source of commit f89780a; N6 used a rebuild from f0ac5e1 (one optional argument and one case added). Neither binary was rebuilt from its commit to confirm its hash; the source file was not edited between each build and its commit. Hashes in ENV.json.
- **Input preparation before A1's commit.** `prepare_input.py real` ran at 02:31Z, before A1 was committed (02:34Z). It checks hashes, fetches two 10,240-byte ranges, derives a and computes the 514 reference outputs with numpy. It makes no proof. So the honest outputs' class check (all x_r in class) was known before the first registered run; the registered rule for a was not changed.
- **A fetch outside layer 0.** The embedding row of token 760 (10,240 bytes) is not a layer-0 tensor. It was fetched from the pinned stock revision with the merged fetch code and checked against the merged hash, as the PREREG says.
- **Check 4 is two programs, one formula.** The C++ and numpy computations agree on all 1,028 values. Both read the same M.i32 and a.i32. It is not a comparison with a float model.
- The single A2 run and the synthetic debug runs (each about 5 s, under 0.5 GB) did not go through the heavy-job gate; the builds and the 16 registered runs did.
- **Amendment headers carry times that are a little late.** A1's header says 02:36 UTC and it was committed at 02:34:57; A2's says 02:42 and it was committed at 02:40:32. Both were written with a guessed time. The order is as stated: A1 before the first registered run (02:35:14), A2 before its run (02:40:52). The headers are not edited.
- **How the two chains are joined.** LIN's first chain does not follow the trace chain's seal. Its first query holds rho, the second point, v, a and the table's name, and the verifier puts in the values its own trace verification produced. That is as registered, and the same join PR #231 used; a reviewer should weigh it.

## NOT established

- **Any soundness level.** The trace uses the research setting (target 10 bits). LIN runs on hand-made plans (two from `blocks/iop/tests/lin_world.h`, one written here with 6 batched claims), every round unpriced, built with the test-only macros `BLK_PLANS_BY_HAND_FOR_A_TEST` and `BLK_TESTED_TABLE_FOR_A_TEST`. The negative tests are one complete proof each, not an exhaustive adversary. The 10 / |E| argument for the tie is this lane's own, not reviewed, not in Lean.
- **Any bound on the matrix weights** (above).
- **Any head computation beyond in_proj:** no conv, q/k norm, gates, recurrence, gated norm, out_proj. The M3a-1 evidence gate of DESIGN section 9 (honest 10 of 10 at T = 16, the hostile cases that need the head computation, UBSan clean) is not met.
- **More than one token, one head, one layer.**
- **Accuracy.** a is a float64 norm rounded at 2^5, a choice of this step: not an integer norm and not the design's stream scale F = 12 (at 2^12 the real normed input does not fit DESIGN 3.2's class 2,047). The outputs are at a's scale. Nothing here says the integer outputs are close to the model's.
- **That the table is the advertised checkpoint.** The proof binds a root; the hash checks are outside it. Each run makes its own root.
- **Hiding.** v and t are sent in the clear.
- **Independent replication.**

## Open risks and the next missing piece

1. **A priced plan for this composition does not exist, and the library's planner does not allow it as it is.** Read, not run: `blocks/frame/lin_frame.h` line 255 plans "a request's own test" with exactly 2 + 3 x samples batched claims, and BAT ends the process if the count differs (`blocks/iop/bat.h` line 111). A caller's claim on `LinFirst::own` makes it one more. Here that was solved with a hand-made, unpriced plan in the new file. A version with a real error bound needs that count to be a parameter of the priced planner, or a priced planner of its own: a change to an existing file, out of this step's limits.
2. The use of LIN here (one request, row weights written out over 2^10 indices, the request's mask entry at coefficient 0, a caller's claim on W) is not a use the upstream tests exercise. `lin.h` allows a caller's claim on that group in a comment (above `lin_first_prove_on_shape`); a text search of `blocks/`, `research/`, `prover/`, `verifier/`, `toy/` and `tests/` at the base commit for `add_row` calls that name `own` finds only LIN's own three (`lin.h` lines 360, 620, 632). That is one pattern, not a reading of every caller.
3. LIN's interface forces an (Eval) claim that this statement does not need. It is given a second transcript point and the prover's value; a reviewer should confirm it cannot weaken the rest.
4. The scale of a and the norm before it are open (DESIGN section 11, item 5: fidelity and scaling); this step takes no position.
