# PREREG: 20261202-264-qwen-gain-first

Issue #264. 2026-12-02 UTC. Base: `f494736991fb0755994226342e5d6569acb72554`.

## Hypothesis

Using the rounded gate and gain to form a ties-to-even coefficient *before* multiplying by the normalized channel gives the exact stored M2 output at every coordinate of the four-token stock fixture.

## Metric

From sequence start, stock layer 0, V head 0, QK head 0, F=12: tokens 760, 6511, 314, 14898 in that order. Freeze copies of `(S,o,y)` yielded by unchanged `real_head.run_int` before the candidate. Compare the packed trace's state and pre-normalization output to those arrays; compare the decoded legacy and candidate signed-byte outputs to frozen `y`. Count unequal integers per token across all 128 channels and report maximum absolute integer difference. Hash each token's arrays in canonical little-endian order. The denominator (512) is layout arithmetic, not a result.

Read `s` (the independently rounded F12 SiLU gate) and `w` from the legacy trace. Derive `G = RNE(256 * sqrt(128) * gain)` from the norm tensor as in `packed_ref.load_inputs`'s gain check; do not load its table. The new arm takes only `(s,G,w)`. Compute `c = roundTiesEven(s*G/256)` by signed integer division. Store `floor(c*w/4096)` in four balanced radix-256 digits, then decode the stored digits. Require zero remaining high digit, exact recomposition, and `c*w = 4096*y + r` with `0 <= r < 4096` using decoded `y`.

## Acceptance threshold

First reproduce #247: per-token legacy mismatches `[24,2,25,18]`, maxima `[10,3,10,9]`, and zero state and pre-normalization mismatches at every token. Otherwise STOP, **baseline not reproduced**, candidate not run. After this gate PASS requires zero differing decoded coordinates (and maxima zero) on every run, no width, digit, recomposition or remainder failures and all signed controls passing. One wrong coordinate, out-of-width value on the fixture, or failed signed control is FAIL. No second rule or precision change. Preserve the first difference in token then channel order: report index, expected and actual output and a public synthetic analogue instead of revealing weight-derived gate/gain inputs.

Hand checks `(s,G,w) -> (c, y, remainder)`: `(1,128,4096) -> (0,0,0)`, `(3,128,4096) -> (2,2,0)`, `(-1,128,4096) -> (0,0,0)`, `(-3,128,4096) -> (-2,-2,0)` (halfway cases of both signs); `(1,256,-1) -> (1,-1,4095)` (floor not truncation). Wrong-answer tests: for the latter product a stored zero with remainder -1 is invalid; for `(3,128,4096)` changing the low digit of the correct 2 to 3 with remainder 0 is invalid. If either false statement is accepted, stop without fixing it. Synthetic illustration of separate vs fused rounding: gate before rounding `1.49` in scaled units, gain multiplier exactly 2 (`G=512`), `w=4096`: separately rounded `s=1` gives `c=y=2`, while rounding `1.49*2` gives expected 3. This illustration is not a stock coordinate or a measured M2 run.

**What could make this fail, and on which observable that does not depend on the code under test?** The discarded fractions of gate or gain can change the rounded coefficient enough to cross a final floor boundary. The observable is the old M2 function's independently saved `y`, not the candidate's own integer before packing. The signed controls also have answers fixed above without the implementation.

## Kill criterion

On the first input/provenance or baseline failure stop without running the new rule. A stop before comparison is not arithmetic rejection. Hard stop 14:54:08 UTC, including queue time. Budget per fresh comparison 2 minutes elapsed from admission, CPU only, up to 3 cores, expected under 3 GB, hard stop 8 GB tree RSS; no run over a resource or disk limit. On an accepted wrong-answer test stop immediately. If the measured candidate is simply unequal, keep its counterexample and complete the registered deterministic repeats unchanged.

## Runs

Five fresh processes, no warmup, exclusions, stochastic inputs or seed; each recomputes from sequence start. Order fixed: freeze oracle, reproduce baseline against it, signed controls and candidate. Raw run records with UTC start, per-token hashes/counts/maxima and first mismatch. Median, SD and range summarize repeated counts, not population variance or independent replication. No test on the stock data before registration. No debug run planned.

## Prior art

Pinned at the base above: `experiments/20261129-240-qwen-packed-trace-ref/{RESULTS.md,ENV.json,runs/inputs.json}` (#247); `experiments/20261109-8-qwen-real-weights/real_head.py` (#68); `research/operators/qwen_packed_ref/packed_ref.py` (#247). The last two have SHA-256 `aa49a5042adb1ac92b5a509f9f138b8e2a135eaf4cc02930367c78c707076b6f` and `1111904c7611f1d56dc390fd4f963624ff7f006d2e07c82f83cd7ebfe1a8904a`. `IntHead.gated_norm` rounds the combined floating gate and gain, then floors `cg*w/4096`. The packed `trace` first floors `s*w/4096`, then floors `G*t/256`; its `LAYOUT` assigns four limbs to `y`. This step changes only those final two products, not M2 or #247.

**Issue cross-check:** no discrepancy changing the question found. The old manifest's `M_i32` is a table digest, not a tenth tensor to fetch. The stock `stream-stock.json` in #68 puts the nine named BF16 tensors in `model-00001-of-00018.safetensors` (168,847,808 bytes), and the embedding in `model-00003-of-00018.safetensors` (four authorized 10,240-byte rows, bringing the total to 168,888,768 bytes). Use only those ranges on `Qwen/Qwen3.8-27B@37561816e66b5b9153b1b64c10968c18c1e6f4a0`, verified per blob against #247; use neither checkpoint code nor any retained data table. Transfer cap 175,000,000 bytes. Keep weights outside the repository and delete on exit, including failure.

This is not a proof, commitment, lookup-table or BF16-fidelity experiment. It does not settle SiLU widths or measure another token, layer, head or checkpoint. Even a PASS is parity on this fixture only.

## Amendments
