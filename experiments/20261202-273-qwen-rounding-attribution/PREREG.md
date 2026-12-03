# PREREG: 20261202-273-qwen-rounding-attribution

Issue #273, 2026-12-02 UTC. Base `b8c087dbea19c15faf0d98090b71e93d658c23c1`.

## Hypothesis

At each of the seven places where the stored and decoded gain-first output from #266 differs from M2, rounding just the gate gives that actual wrong output and rounding just the gain leaves M2's output unchanged.

## Metric

**Inputs.** Stock `Qwen/Qwen3.8-27B@37561816e66b5b9153b1b64c10968c18c1e6f4a0`. The complete byte operands, in file order within each range, are the named ranges and SHA-256s in #266 `runs/inputs.json` pinned below. Compare to the shard layouts in `20261109-8-qwen-real-weights/runs/stream-stock.json` and #247 `20261129-240-qwen-packed-trace-ref/runs/inputs.json`. The nine layer-0 BF16 tensors on shard 1 are contiguous from payload offsets 0 through 168847807 inclusive: input_layernorm.weight and linear_attn.{A_log, conv1d.weight, dt_bias, in_proj_a.weight, in_proj_b.weight, in_proj_qkv.weight, in_proj_z.weight, norm.weight}. Shard 3 row starts are 152 + token*10240 with 10240 bytes each. Thus 168847808 + 4*10240 = 168888768 bytes, 13 HTTP 206 responses (no whole shard, no M.i32, no retry). Require all ranges, lengths and digests before comparison. Only pinned bytes; no model code. One external copy, removed even on failure.

**Frozen comparison.** Decode little-endian BF16 via the pinned #266 `inputs`: exact conversion to binary64, sequence-start zero history and state, tokens [760,6511,314,14898] in that order. `RH.inproj` uses zero-centred input norm, `x/sqrt(mean(x*x)+1e-6)*(1+norm_weight)` then qkv,z,a,b projections; `RH.heads` maps V head 0 to QK head 0, reverses conv tap order, takes the first 128 z channels and the 128 decoded norm gains. `RH.run_int(IntHead(12,12,H=1),...)` is the definition through state, o, and gated norm. Capture its actual gated_norm inputs and returns without changing its arithmetic, including `zi = RNE(4096*z)` and `cg`, `w`; save read-only copies of state,o,y,w,cg,zi,gain **before any diagnostic**. Re-execute the packed trace and #266 candidate separately. Require token alignment, shape, state,o,w, quantized gate input/decoded gain and actual gated-norm coefficients to agree across the executions; compare all anchored arrays by value where available. Hash int arrays little-endian int64 C-order, packed bytes raw limb-major int8. Check #266 run-1's per-token state, o, M2 y, decoded legacy y, decoded gain-first y and stored bytes hashes, legacy mismatch counts [24,2,25,18], maxima [10,3,10,9], gain-first counts [2,1,2,2], maxima [3,2,3,1], first (token,channel,M2,decoded)=(760,113,-3,0). Require no width/recomposition/floor failures. Select the seven sites only from these actual M2 and decoded outputs.

**Four cells of one table.** At each real site from the frozen operands, in mathematical arithmetic let x=zi/4096, A=4096*x/(1+exp(-x)), B=sqrt(128)*gain, a=RNE(A), G=RNE(256*B), b=G/256. In order (A,B),(a,B),(A,b),(a,b), K=RNE(first*second); for every cell use the SAME frozen w: `(y,r)=divmod(K*w,4096)` in signed exact integers; require `0<=r<4096` and the floor identity. RNE = nearest integer, ties to even. Enclose exp and sqrt by adjacent decimals around a correctly rounded Decimal result at both 80 and 160 significant decimal digits; treat finite decimal endpoints and the exact binary gain as rationals, using interval operations for the remaining products and division. Require both endpoints of each interval to round identically at each precision, and both precisions to agree. Use exact arithmetic for all rational inputs, exact zero factors (and exp(0)=1) and ties of the discrete product. These are certificate precisions for the SAME real cells, not competing fixed-point rules.

Anchor the unrounded cell's K and y against actual `cg` and y of M2 at all positions, discrete cell's K and y against #266 candidate and its decoded bytes, and a,G against actual `s_gate` and `gain_int`. Stop on first reconstruction failure with token/channel and stage; no attribution. If only a historical digest is available, localize to the first token/array rather than invent a channel. Do not equate mathematically equivalent parenthesizations in binary64: the M2 source actually forms `rint((((4096*gain)*sqrt(128))*(zi/4096))/(1+exp(-(zi/4096))))`. It does NOT compute A and B separately in binary64 and then multiply. The issue's endpoint check therefore matters. This qualification does not change the question.

After all gates, score all 512 positions in fixture token order, then by channel 0..127. Also score the original seven separately. For outputs AND coefficients count gate-only departure, gain-only departure, both single factors departing ('either alone'), neither single factor departing (joint effect only if the combined endpoint actually differs). Distinguish exact match to the discrete endpoint from mere departure from the unrounded endpoint. Count unequal coefficients hidden by equal outputs, cell by cell vs M2. Give the four integer output labels and equality indicators per original difference; record the first counterexample to the hypothesis in fixture order. Publish no real factors, coefficients or w, only hashes, counts, indices and integer outputs.

**Hand fixtures (synthetic).** In the same four-cell order, w=4096 makes every y=K and all remainders 0:

* A=149/100,B=2: a=1,b=2; products 2.98,2,2.98,2 round to (3,2,3,2). Gate alone changes output and reaches the wrong value; gain alone stays at 3.
* A=256,B=1+3/2048: 256B=256+3/8 so G=256,b=1; a=256. Products 256+3/8,256+3/8,256,256 all round to 256. Neither departs, combined unchanged (not a joint effect).
* A=512,same B: a=512,b=1; 512B=512+3/4. Both unrounded-gain cells round to 513; the two rounded-gain cells equal 512. (513,513,512,512), gain alone reaches the wrong value.
* A=B=1,w=-1: a=b=1,K=1 in every cell. Each product = -1 = 4096*(-1)+4095: y=(-1,-1,-1,-1), neither departure, combined unchanged. The wrong answer y=0,r=-1 for this product MUST be rejected by the floor checker.
* Signed tie fixtures: A=1,3,-1,-3 in that order, B=1/2,w=4096. All A integral, G=128,b=1/2, hence every cell ties. Each tuple constant with K=y respectively 0,2,0,-2 (even member of {0,1},{1,2},{-1,0},{-2,-1}); remainder always 0, no departure. Coefficient departure categories on each hand fixture are the output categories, including the negative-w case where the common K is 1, not -1.

## Acceptance threshold

HOLDS (PASS) iff all gates pass and on **all seven** y(a,B)=actual decoded #266 y AND y(A,b)=actual M2 y. Otherwise FAIL on a completed, deterministic comparison: one intermediate wrong value, gain-only, either-alone or joint counterexample suffices. No rule selection or threshold change. The 512 denominator follows from layout, not evidence of accuracy. **What could make this fail, and on which observable that does not depend on the code under test?** A discarded gain fraction may cross an integer rounding boundary, or the two discarded fractions together may be needed to cross the final output floor. The targets are #266's historical M2/decoded output hashes and the separately frozen/literally decoded values checked against them, plus the hand answers above, not a comparison of our diagnostic against itself.

## Kill criterion

On input/provenance, signed-control (including an accepted wrong answer), baseline, endpoint, certificate, determinism, resource or other harness fault: STOP, preserve the first receipt, no attribution verdict, no self-retry. No rule for resumption. Hard wall deadline 20:39:58 UTC including gate waits. A fresh comparison has 120 seconds from admission. CPU only, up to three cores, tree RSS strictly below 4 GB, available disk at least 10000 MB, external footprint below 200 MB, payload cap below 175000000 bytes. A STOP is not rejection of the hypothesis.

## Runs

Five fresh serial processes, no RNG or seeds, warmup, exclusions, debug runs or precision tuning. Each freezes its M2 run, replays legacy and gain-first, checks the hand arithmetic and both real endpoints before classification. Identical hashes of the substantive records across repeats, and median, sample SD and min/max of counts across repeats. Five repeats test determinism, not replication. Identical arithmetic rejection does not terminate the repeats.

## Prior art

SHA-256 pins at the base above, under `experiments/20261202-264-qwen-gain-first/`:

```
bdbaee722dfb7b21edad42b71d6724208ef89a29cda28096eec24df29c440a79 PREREG.md
cacc170ec5c3d253dfbc5bbd919b1eb8b8649a0ae68629c8e4ee88457bc262ba RESULTS.md
190a0d5e8ee26b9a4a2d011f6c327d29396f0a313b19c4e8b2b86521f5ec664e runs/inputs.json
7497d6e582e5fef83df288bc3fa89c10b3d9537ca96253750021c8052799b749 runs/run-1.json
f19edefaa588cf9175aed6a1d4ec0f842b92d696722d9aeee0e6907367e0465a compare.py
c8de9c9dd71b24deeb8b3b5d3836336ce529b4cfcf97ae59817fdd2ed2bee57a fetch.py
```

Unchanged `experiments/20261109-8-qwen-real-weights/real_head.py`: `aa49a5042adb1ac92b5a509f9f138b8e2a135eaf4cc02930367c78c707076b6f`. Unchanged `research/operators/qwen_packed_ref/packed_ref.py`: `1111904c7611f1d56dc390fd4f963624ff7f006d2e07c82f83cd7ebfe1a8904a`. The projections and recurrence are shared upstream code, not independently replicated. The [#266 review](https://github.com/wakesync/flashprove/pull/266#issuecomment-7346259001) reported 43 equal coefficients out of 512, not a measurement in that PR's run files or an acceptance bar here. #245 (`20261129-237-qwen-wf-head-table/RESULTS.md`) puts its WF range check on a separate digit-table commitment and does not tie it to the old table or trace. #234 (`20261129-214-fold-constants/RESULTS.md`) derives CPU weight_sums norm/query folds, not this gated norm coefficient; CUDA admission unchanged. Neither provides an input or a proof for this experiment.

This step is not a new coefficient or lookup rule, proof, range or commitment check, BF16 fidelity test, M3 handoff, GPU result or generalization to any other sequence, head, layer or checkpoint.

## Amendments
