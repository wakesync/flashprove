# PREREG: 20261129-229-qwen-m3a1-inproj

Issue: #229, sub-step (c). Lane: inproj229. Date (UTC): 2026-11-29 02:14. Base commit: cdf78449d390a1f62dc77d28c5cf6cb8c0bb1b02.

Research harness only, CPU only. Design followed: `experiments/20261109-32-qwen-m3-design/DESIGN.md` (r3) sections 3.2, 5.0, 5.1, 6. Builds on `experiments/20261121-229-qwen-m3a1-weight-side` (PR #231, merged), which committed the table and did not start (c).

## What this step builds (decided from the source before any code)

PR #231's RESULTS said (c) needs "a column sumcheck plus committed outputs and their tie". Its reviewer suggested checking first whether a caller's linear claim on LIN's own message W is possible (<https://github.com/wakesync/flashprove/pull/231#issuecomment-7059688619>, nonblocking 5, a suggestion, not verified there). Read in the source at the base commit:

- `blocks/iop/lin.h`: in its first part a request sends W = g^T M as an oracle message (one entry per column of M), and the block's claims (Fold) and (Dot) tie W to the table at a point psi* drawn after W is sent. The comment above `lin_first_prove_on_shape` says: "After this call the caller may add claims of its own to the group LinFirst::own; then it seals the chain."
- So a claim sum_j a_j W[j] = v with public a is one more linear claim on that group. No sumcheck over the column index is needed.
- One thing stands in the way and is solved without touching an existing file: BAT (`blocks/iop/bat.h`) ends the process unless the plan counts the rows it batches, and the plan of `blocks/iop/tests/lin_world.h` counts 5 for a request's own test. The new code lays its own second-chain plan with 6 rows, in the new directory. If this turns out to need a change to an existing file, the lane stops and reports the missing interface.

The composition, for V head 0 of layer 0, ONE token:

1. **Table.** As PR #231: the 595 x 8,192 integer matrix M of the head (3,288,706 weights) in one committed table (`blocks/iop/index_cpu.h`), same layout, same `LinCase` (2^7 table rows, 2^6 matrix columns per table row, rate at most 1/4, 24 drawn columns, one-time test). The in_proj rows are table rows 1..128 (q), 129..256 (k), 257..384 (v), 385..512 (z), 513 (a), 514 (b), 5,120 entries each, then zeros.
2. **Public input.** A vector a of 5,120 integers, class |a_j| <= 2,047 (DESIGN 3.2), checked by the verifier before anything else (admission, DESIGN 6).
3. **Output cells.** For each covered table row r with public shift s_r: two cells of the harness's product oracle (`research/operators/qwen_deltanet/product.h`), x_r and rem_r, meant as x_r = rq(u_r, s_r) and its remainder, u_r = sum_j a_j M[r][j], so u_r + 2^(s_r - 1) = 2^(s_r) x_r + rem_r (DESIGN 5.1; rq as docs/model.md: floor((u + 2^(s-1)) / 2^s)). Classes by exact bits (each bit a column (b, b, b) with two relations, as PR #231): x_r in [-2^23, 2^23) (24 bits), rem_r in [0, 2^(s_r)) (s_r bits). s_r is the row's tensor exponent (DESIGN 5.0, "s_T = e_T"), from the merged `runs/weights-head0.json`: 13 for q, k, v (in_proj_qkv), 14 for z and a, 16 for b.
4. **Tie.** On the trace chain, whose first query holds the relations, the table's name (root and record) and all 5,120 values of a: after the product oracle's root the verifier draws rho (10 elements of E, one per row bit) and a second point (13 elements, used only for LIN's own evaluation claim). The prover sends v. One linear claim on the product oracle: sum_r eq(rho, r) (2^(s_r) x_r + rem_r - 2^(s_r - 1)) = v. One LIN request on the table with row weights g[r] = eq(rho, r) for the covered rows and 0 elsewhere (written out by the verifier), so W = g^T M; and the caller's claim on W: sum over j < 5,120 of a_j W[j] = v. LIN's first chain has rho, the second point, v and a in its first query. Both sides are multilinear in rho, and the cells and the table are fixed before rho, so a covered row whose cells do not satisfy the field equation of item 3 against the committed row is caught except with probability at most 10 / |E| over rho in the idealised argument (not the error of the compiled proof).
5. LIN's interface also wants one evaluation claim "W at a point = t". It is given the second point and the prover's t. It is true for an honest prover and adds nothing to the statement.

## Hypothesis

On the CPU research harness, a proof that the 514 in_proj outputs of V head 0, layer 0 of the pinned stock Qwen3.8-27B for one token (committed cells x_r, rem_r in their classes) satisfy u_r + 2^(s_r - 1) = 2^(s_r) x_r + rem_r in the field against the committed weight table and a public input vector, built from LIN plus one caller claim on W with no change to any existing file, verifies for the honest prover in 5 of 5 runs and is rejected in every registered negative test below.

## Statement (exactly)

- **Public:** the run configuration (codes, plans, sizes; the trace at the harness's research setting, target 10 bits, query work 6), the layout (which table rows are covered, their shifts, the cell classes), the table's key (root and record), and the input vector a (all 5,120 values, in the first query of the trace chain and of LIN's first chain).
- **Committed, not shown:** the table (as PR #231); the 1,028 output cells and their bits.
- **Proved:** every x_r is in [-2^23, 2^23) and every rem_r in [0, 2^(s_r)); for every covered row r, sum_j a_j M[r][j] + 2^(s_r - 1) = 2^(s_r) x_r + rem_r **as an equation in the field**, M being the committed table; the table is close to a codeword (LIN's one-time test).
- **Rows covered: all 514 in_proj rows of the head** (q, k, v, z: 128 each; a, b: 1 each; table rows 1..514). Not a subset.
- **The verifier recomputes:** the admission check on a; the relations from the public layout; rho and the second point from its own transcript; the row weights g; the caller's claim (a and v); the constant sum_r eq(rho, r) 2^(s_r - 1). It reads no weight and no output cell.
- **What this does and does not mean.** Given the committed table and a, the pair (x_r, rem_r) is unique: 2^(s_r) x_r + rem_r ranges over fewer than 2^41 values, far below the field size. That x_r is the integer rounding of the integer product needs every weight of the row to be a small integer (|w| <= 4,096 gives |u_r| < 2^36). **The matrix weights' range is still NOT proved** (no Qwen layout of WF, none built here), so the equation is established in the field only. The test N4a below shows what that means: a table with two huge entries gives a "product" whose rounding is out of class, and the class is what refuses it.

## Weights and the public input

Weights: M.i32 of PR #231's data directory (head 0, real stock weights), copied to this lane's own directory outside the clone. Before use: every tensor file's SHA-256 is checked against the merged `experiments/20261121-229-qwen-m3a1-weight-side/runs/weights-head0.json`, and M.i32's SHA-256 must equal that file's `M_i32_sha256`. A mismatch stops the lane. Never committed.

Public input, rule fixed now: token id 760, the first token of prompt p01 of the merged `experiments/20261109-8-qwen-real-weights/prompts.json`. x = that token's BF16 embedding row and w = layer 0's `input_layernorm.weight`, both of the pinned stock revision (`Qwen/Qwen3.8-27B` at 37561816e66b5b9153b1b64c10968c18c1e6f4a0), fetched by HTTP range with the merged `fetch.py` `get()` at the byte ranges of the merged `runs/fetch-stock.json`, each SHA-256 equal to that file's entry (the embedding row is 10,240 bytes and is not a layer-0 tensor; it is the only such fetch). h = x / sqrt(mean(x^2) + 1e-6) * (1 + w) in float64, the formula of the merged `real_head.py` `inproj()`. **a = RNE(2^5 h)** (numpy rint). Why 2^5: the merged `runs/real-stock.jsonl` reports max |h| at most 50.24 over the ten prompts, so 2^5 is the largest power of two that keeps |a| <= 2,047 on them. If any |a_j| > 2,047 for token 760, the lane stops and reports; the rule is not changed. Committed to the repository: the rule, the length, the SHA-256 of a (int32 little endian) and whether the class check passed. **The values of a are not committed to the repository** (they derive from weights). In the proof a is public, not committed: the verifier is handed all of it.

Two things this rule is NOT: a is not the output of an integer norm (it is a float64 norm, rounded), and its scale 2^5 is not the design's stream scale F = 12 (at 2^12 the real normed input, up to 50.24, does not fit DESIGN 3.2's class 2,047). With s_r = e_T the outputs x_r are at a's scale, 2^5. This step proves a linear claim on committed weights; it does not settle the scale question and makes no accuracy claim.

## Metric

Verifier verdict (accept, or reject with its reason string) per run; product-oracle columns, relations, proof bytes (trace and LIN), table commit, prove and verify wall time, peak RSS (getrusage and /usr/bin/time). All labelled measured, unreplicated, one shared host.

## Acceptance threshold

PASS iff all four hold:
1. Honest proof accepted in 5 of 5 runs (prover seeds 1..5).
2. Every negative test N1a, N1b, N2a, N2b, N3a, N3b, N4a, N4b, N5 rejected.
3. Completeness cases C1, C2 accepted.
4. In every honest run the program's own integer computation of the 514 (x_r, rem_r) from M and a equals the values computed independently by the numpy preparation script (the program reads them from a file and stops if any differs). This check is written in the code and its outcome is in each run record.

Negative tests (one complete proof each by a prover that knows the honest witness, unchanged verifier, prover seed 1). r1 = table row 1 (the first q row). j0, j1 = the first two columns with a_j0, a_j1 nonzero and coprime.
- **N1a output cell off by one, v from the trace:** x_r1 + 1 in the trace, bits honestly re-derived (in class), table honest, v computed from the trace cells. The trace is self-consistent; the claim on W is false.
- **N1b output cell off by one, v from the table:** the same cell change, v computed from the table, every trace claim's target replaced by its local value (the hostile prover of `qm3a1.cpp`).
- **N2a weight changed, other key:** M[r1][j0] + 1; proof made honestly over the changed table, with the outputs of the changed table; checked against the key of the unchanged table.
- **N2b weight changed, registered key:** the prover holds the unchanged table (so the transcript is the verifier's) but its output cells are those of the changed table; v from the trace.
- **N3a public input changed after the proof:** proof honest for a; the verifier holds a' = a with a_j0 changed by one (toward zero).
- **N3b proof bound to a', outputs for a:** the prover binds a' as the verifier does, its output cells are those for a; v from the trace.
- **N4a x out of class, linear claim true:** the table's entries (r1, j0) and (r1, j1) are changed (Bezout coefficients, two entries far outside any weight class) so that the field equation holds with x_r1 = 2^23 and the old rem_r1. Trace cell x_r1 = 2^23, bits from an honest decomposition (of another value), targets local. Verified against the changed table's key. Only the class can refuse it.
- **N4b rem out of class, linear claim true:** x_r1 - 1 and rem_r1 + 2^13 in the trace (the same value of 2^13 x + rem), table honest, bits from an honest decomposition, targets local.
- **N5 public input out of class:** a_j0 = 2,048, everything computed honestly for that vector; the verifier must refuse at admission.

Completeness cases (must be ACCEPTED, prover seed 1): the table changed as in N4a so that x_r1 = 2^23 - 1 (C1) and x_r1 = -2^23 (C2), cells and bits honest for those values, verified against that table's key.

If a registered negative test is ACCEPTED: stop, report it as a finding, fix nothing in this step.

## Kill criterion

Hard stop for the lane: 2026-11-29T04:50:02Z. Each registered run: 10 minutes elapsed from its start, else stopped and reported. Stop and report if: the composition needs a change to any existing file (report the missing interface exactly); the product oracle would exceed 2^23 columns or a run's process tree passes 12 GB; the admission check fails for the registered token; a tensor or M.i32 hash differs from the merged record; a negative test is accepted; no honest proof verifies by the hard stop. No widening or weakening of the statement after a failure: a registered item that cannot be built or run is reported as not built, not replaced.

## Runs

Honest: 5 runs, same inputs, prover coin seeds 1..5. What varies: the prover's private randomness (table tails and pads, so the table's root and record; masks; transcript challenges; proof bytes). The table is committed afresh in each run from the same M; there is no stored key file, so "the registered key" in a negative test is the key of the unchanged table in that run, and it is not a root from PR #231. Negative and completeness cases: 1 run each, prover seed 1. Each run's output goes to its own file under `runs/`, written once, with its UTC start time. No registered run before this registration and before its code's amendments are committed.

Debug fixture (never a registered input): the synthetic table of PR #231's `prepare.py synthetic` (numpy seed 9101, "head 1", no real weights), a synthetic public input from numpy seed 9102 (uniform integers in [-2,047, 2,047]), prover seed 9. All development and every debug run of every case uses only these.

Cores 8-13; single-threaded runs; builds and anything over 2 minutes of CPU or 4 GB through the heavy-job gate. The host is shared and loaded.

## Prior art

DESIGN.md (r3) 3.2 and 5.1 state that with a public input in_proj is "directly a linear claim" on the weight table; it is counted there, not built. PR #231 built the table and the tie of the 1,666 trace-read weights and left (c). LIN, FOLDEQ and the committed table are upstream blocks (lin.h cites Greyhound, ePrint 2024/1293, for the form of its row and column claims, with the column combination committed instead of given); they are used unchanged. zkML systems that commit weights (zkLLM, EZKL, Jolt-based provers, Expander-based GKR provers) prove a matmul against a weight commitment by a sumcheck over both indices followed by an opening; what is specific here is small: the input is public, so the column side needs no sumcheck, and the claim rides on a message LIN already sends. New here is only this composition in this fork's research harness and its negative tests.

## Not in this step (M3a-1 parts left out)

Everything of M3a-1 after in_proj: the convolution, the q/k norm, the gates (softplus, exp, sigmoid), the recurrence and its state, the gated norm, the out_proj product, the public output of the statement, and T = 16 (this is one token, and a head computation at one token would also need the conv history, which is not here). The tie of the 1,666 trace-read weights (PR #231) is not repeated in this proof. The matrix weights' range is not proved. There is no soundness level: the trace runs at the research setting (target 10 bits) and LIN on a hand-made plan whose rounds are all unpriced, compiled with the two test-only macros of `lin_world.h`. No hiding claim (v and t are sent in the clear; weights and a are public anyway). That the table is the advertised checkpoint is outside the proof (the manifest, #59). No accuracy claim: a's scale and the float norm are choices of this step, and F = 12 is known to miss the fidelity bar on layer 0. One head, one layer, one token, no replication.

## Amendments

### A1 (2026-11-29 02:36 UTC, after code and synthetic debug, BEFORE any registered run)

Concrete choices the code makes that the registration did not fix. None changes the statement, a threshold, a case or a stop rule.

- **Trace chain.** Transcript label 0x46504d43, run text `research-qwen-m3a1c-inproj-cells-v1`. rho (10 elements) and the second point (13 elements) are drawn in one round named JOIN (23 draws), after the product oracle's root and PSC; v is one scalar sent after it; one tie row. Columns: x_r at column r - 1, rem_r at column 513 + r, then the bits. Counted by the layout (the same for every input): 20,178 product columns, log length 15, 39,328 relations.
- **LIN.** `LinCase` as PR #231 (2^7 table rows, 2^6 matrix columns per table row, 1 record answer, 24 drawn columns, rate at most 1/4, message lengths 4,096, rows high, one request, 12 draws per stage). The row weights are one Tensor written out over the 2^10 row indices (eq(rho, r) at rows 1..514, 0 elsewhere). The (Eval) claim's target t is sent on LIN's first chain; the request's mask entry is joined with coefficient 0, so t and v are not masked. The caller's claim is added to `LinFirst::own` right after `lin_first_prove` / `lin_first_verify`, before the seal, on both sides. It reads W at the 5,120 public-input columns only, through `vector_lay` of W's shape; columns where a_j = 0 get no term.
- **The one plan of this lane's own.** The request's second chain is laid by `second_plan()` in the new file: `toy_plan_iopp` with 6 batched claims ((Eval), the caller's claim, (Dot), three sample claims) where `lin_world.h` has 5. It replaces `LinWorld::second` in this program's own object. No existing file is changed. Like the plans of `lin_world.h`, every round of it is unpriced.
- **j0, j1.** j0 is the first column with a_j0 nonzero; j1 the first later column with a_j1 nonzero and gcd(a_j0, a_j1) = 1.
- **Prover forms.** N1b, N4a, N4b set every trace claim's target to its local value on the tampered trace. N1a, N2b, N3b run the honest prover code on tampered inputs. N2a and N3a prove honestly and are checked under another key or another input. N5 proves honestly for the out-of-class vector.
- **Registered check 4.** The program computes the 514 (x_r, rem_r) in 128-bit integers and compares them with `ref.i64` from `prepare_input.py` (numpy int64) before it proves anything; a difference ends the process with exit 1 and no proof. An honest run's record says `outputs_match_reference: true` only after that comparison passed. Both are computations of the same formula from the same M and a by two programs; neither is a float reference.
- **Run limit.** `run_registered.py` stops a run at 600 s. Each record carries its UTC start time and is written once.
- **Inputs.** Prepared at 2026-11-29T02:31Z by `prepare_input.py real`: the 9 tensor files and M.i32 equal the merged `weights-head0.json`; the embedding row of token 760 (10,240 bytes) and `input_layernorm.weight` (10,240 bytes) were fetched and equal the merged `fetch-stock.json` hashes; the class check on a passed. The summary (hashes, counts, no values) is committed as `runs/inputs-head0.json`.
- **Debug.** The honest path and all 11 cases were run on the synthetic fixture only (table seed 9101, input seed 9102, prover seed 9). Outputs not kept as evidence. No proof has been made on the registered inputs before this amendment's commit.

### A2 (2026-11-29 02:42 UTC, AFTER the 16 registered runs and their summary were seen and committed, BEFORE the run it adds)

One negative test is added. It was not in the registration, and it is added with the results of the 16 registered runs known (all as registered). It is reported as its own item; the acceptance threshold above is judged on the 16 registered runs alone and is not changed by it. The 16 run files and `runs/summary.json` are not touched.

Why: in the three registered tests that LIN refuses (N1a, N2b, N3b) the prover's message W is the honest g^T M and the caller's claim on W is the false one. None lets the prover choose W. The composition's new piece is a caller's claim on a message that the prover sends, so the test that matters most for it is a prover that picks W to make that claim true.

- **N6 output cell off by one, W fitted:** x_r1 + 1 in the trace (bits honestly re-derived, in class), table honest, v computed from the trace cells, as N1a. On LIN's first chain the prover sends W' = g^T M plus a correction in column j0 so that sum_j a_j W'[j] = v holds exactly, and sends as (Eval) target the true value of W' at the second point. So the trace claims, the caller's claim and (Eval) are all true statements about what was sent; W' is not g^T M, and only LIN's (Dot), which ties W to the table at the shared point drawn after W' is fixed, can refuse. Prover seed 1, registered inputs, one run, file `runs/case-N6-output-off-by-one-W-fitted.json`. Must be REJECTED. If it is accepted: stop, report it as a finding, fix nothing.
- Code: one optional argument of `lin_prove()` (the column at which W is fitted) and the case's entry in `main()`; `run_registered.py ... a2` runs this case alone; `summarise.py <runs> summary-a2.json` writes a second summary over all 17 files. The honest path and the 11 earlier cases are unchanged in the source, but the binary is rebuilt; the 16 registered runs were made with the binary built from the previous commit (both binaries' SHA-256 go to ENV.json).
- Debug: N6 was run once on the synthetic fixture (prover seed 9), with N1a and C1 beside it as a check that the rebuilt binary behaves as before. On the fixture N6 was refused by LIN's test on the request's own group, so its outcome on the fixture was known when this was written. No run of N6 on the registered inputs before this amendment's commit.

### A3 (2026-12-01 10:56 UTC, after review; clarification of existing evidence only)

The [Opus review](https://github.com/wakesync/flashprove/pull/242#issuecomment-7251063565) reproduced the verdicts and requested no change to the proof or runs. The [Astra review](https://github.com/wakesync/flashprove/pull/242#issuecomment-7308734369) reproduced the same verdicts but found two errors in their interpretation:

1. All four observed verdict conditions were met, **with a deviation from the registered two-entry construction**: `forced()` updates two addresses in N4a, C1 and C2, but the Astra reviewer found that one Bézout coefficient is zero for this input. Only one entry per table actually changes and is outside the weight class. The reviewer found that all three rows satisfy the rounding equation over the integers without wrap. C1 and C2 passed the full verifier; N4a's out-of-class output failed at trace BASE before LIN tested its table. These are not examples of wraparound. Small weights suffice for a no-wrap bound but are not necessary; integer rounding is not guaranteed without such a bound.
2. The table commitment fixes all addressed entries. This token's products depend only on columns with a nonzero public input coefficient. LIN's table test and evaluations are not restricted to those columns. N2b kept the keyed table unchanged and supplied output cells for a different table, not a changed weight under the same key.

This amendment corrects reporting only. The coverage ID changes to OP-R22 to avoid a collision: this is a row ID rename only, not a new or changed constraint. The PR status is refreshed. No run is added, repeated, changed or removed; the original registration, thresholds, classes, cases and counts are unchanged. N6 remains outside the four registered conditions.
