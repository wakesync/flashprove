# PREREG: 20261202-274-expert-asymmetric-cap

Issue: #274. Lane: cap274. Date: 2026-12-02 UTC. Base: `b8c087dbea19c15faf0d98090b71e93d658c23c1`.

## Hypothesis

One signed Q16 SiLU table with an upper-only gate cap and an exact symmetric up clamp will match both published routed-expert activation boundaries on supplied synthetic Q8 inputs, within one Q12 unit at every registered pair. It need not match either runtime bit for bit.

## Prior art

Pinned texts inspected as data, not executed. Bytes and SHA-256 are for the unmodified source/config file, not just the cited lines:

- `deepseek-ai/DeepSeek-V4.1-Flash@314113f8a7dadb388215396ba5fbee2c610a04d6`: `inference/config.json` line 19, limit 10.0 (1982 bytes, `2e84f45cf1dac8c7fcbb200e96667d4b913275690668ed496f24c7747207a809`); `inference/model.py` (61669 bytes, `e5decd76fe70fd56ef2f10124d245c6f64fb6a0003cc9068a1d3182a168b8d2d`), lines 836-853, 877-881. The issue's 844-853 covers the body; `Expert.forward` starts at 843. It obtains `w1(x).float()` as gate, `w3(x).float()` as up. With positive limit clamp up both ways FIRST, then gate above only; return boundary here is the intermediate at 850, `F.silu(gate) * up`. Optional weights multiply NEXT, then cast back and w2. A pre-activation float conversion is not the later cast. Neither projections nor conversion is simulated.
- `zai-org/GLM-5.3-Flash@46a050bec13002ad29ee795c16e61cf4fa3c4a9c`: `config.json` (69416 bytes, `bb8f01c42cb92a52ca72e65afb4d5bd8d11aef083cd210e8de25dfb904f23e9f`), `text_config` opens at 5, its limit is 10.0 at 253. `huggingface/transformers@f90e93c4f83974f634860e246cdfd2c68666d605`: `src/transformers/models/glm5_next/modeling_glm5_next.py` (103858 bytes, `9eb13f2de8e481b8edd4d7911d17a47649ce4ce5463f0b67f1e487772a71ca87`), lines 107-117, 131-141. A fused projection is chunked in order `(gate, up)`; `_apply_gate` caps gate FIRST (no minimum), then clips up between minus and plus the limit. The result is `F.silu(gate) * up`. Caller applies down projection, multiplies by route weight and casts for accumulation. No difference from the issue that changes the question. The operations *outside* the boundary are not in the same order as DeepSeek's.
- On main, `experiments/20261129-222-silu-repairs/RESULTS.md` tests high-side clip error and ledger bounds for a different SiLU interface. Here the asymmetry comes from the source; a negative gate below -10 must not alias to -10. No reuse of its table or results.

## Metric

Fixtures are the exact Cartesian product, outer `G=-8192,-8191,...,8191` increasing; inner `U=[-8192,-2561,-2560,-2559,-256,-1,0,1,256,2559,2560,2561,8191]` in that order. Both are supplied signed integers denoting value /256. No routing scores, permutations, random draws, calibration or seeds. 212,992 grid pairs per source per process (layout count). The separately specified anchors below need not be members of that grid; score all three separately in listed order, not in the grid denominator.

**Candidate.** Set `k=min(G,2560)`, `v=max(-2560,min(U,2560))`. At address `k+8192` the sole table entry is `T=RNE(65536*(k/256)/(1+exp(-k/256)))`. Generate at Decimal precision 80, round to nearest with ties to even. Hash SHA-256 over 10,753 consecutive signed int32 little-endian words in increasing k, no header or padding; record digest on first run, require equality thereafter. Do not select or tune a digest in advance. Independently certify EACH word without a second table: bound correctly rounded Decimal `exp(k/256)` at 100 digits by its immediate predecessor/successor; evaluate `65536*x*z/(1+z)` at the two endpoints by exact rational arithmetic (`x=k/256`), order the bounds even when x<0. Both bounds must round to the same integer, and it must equal T. An inconclusive enclosure is STOP, not a licence to change precision. Compute `y=RNE((T*v)/4096)` by exact signed integer division. Layout bounds: |T| <=655360, |v| <=2560, |product| <=1677721600, fits signed 32 bits. Layout arithmetic is not measured proof cost.

**Observable.** Two local scalar Decimal transcriptions at precisions 60 and 100 each. Each starts from original G,U and keeps its own gate/SiLU cache keyed by raw G, never by candidate index. DeepSeek: scale raw gate/up, clip up first, upper-bound gate, compute gate divided by `1+exp(-gate)` then multiply up. GLM: unpack raw pair as gate then up; scale, upper-bound gate, clamp up, use gate times sigmoid (sigmoid as `exp(gate)/(1+exp(gate))`), then multiply up. No fixed-point or intermediate quantization in either; ordinary Decimal precision only. Share no table, cap code, cached operands, activation or candidate result with either reference. Compare the candidate's two clamped operands in real units exactly against both sources; check 60 vs 100 output drift per source and agreement of the two 100-digit translations (absolute tolerance `1e-50`); score absolute real error of `y/4096` against EACH 100-digit output. Subtract at >=150 digits. For each source and variant record failure counts (pair fails either operand or error; separate counts too), first failure and first maximum in grid order with original inputs, cap intermediates, integer output, full Decimal oracle output and error. No failure means null first failure, not a missing comparison.

**Hand anchors, no extra scoring inputs.**

1. `(0,8191)` gives `(k,v)=(0,2560)`, gate 0 regardless of sigmoid, T=0, product=0, y=0.
2. `(-8192,2560)` gives `(-8192,2560)`, real `(-32,10)`. `-2097152/(1+exp(32))` is about `-2.66e-8`, strictly between -0.5 and 0, so T=0, y=0. Wrong symmetric gate floor gives `k=-2560`, `-655360/(1+exp(10))` about -29.75, T=-30; `-30*2560/4096=-18.75`, y=-19. Both the unclipped-gate witness and its output distinguish the error.
3. `(2816,-3072)` gives `(2560,-2560)` or `(10,-10)`. `655360/(1+exp(-10))` about 655330.25 lies strictly between 655330 and 655330.5. T=655330; `-655330*5/8=-409581.25`, y=-409581. Omitting only the lower up clamp leaves `v=-3072`; `-655330*3/4=-491497.5`, ties to even **-491498**. The intended and wrong products use the same gate.

**Controls.** Use the very same table and output rule with (a) a spurious floor `k=max(-2560,min(G,2560))`, (b) `v=min(U,2560)` with no lower bound. Keep both out of the candidate denominator, score each across the same ordered grid and at its named anchor. Require each to violate both the intermediate and the error bar against BOTH sources at its named anchor. The omitted-up control is not subject to the candidate product bound. No alternative candidate, change of precision or follow-up fit.

## Acceptance threshold

PASS iff all table words certified and in range, exact candidate anchors, zero cap disagreements and absolute error <=1/4096 for both sources on all pairs, both controls rejected at the named anchors, reference stability and agreement <=1e-50, and identical canonical result/table hashes in all five processes. The table error contributes at most `10*0.5/65536`, output rounding at most `0.5/4096`; their sum is below `1/4096`. This expectation is arithmetic, not the measured verdict.

**What could make this fail, and on which observable that does not depend on the code under test?** An indexing, clamp, sign or rounding error can produce operands or a decoded product different from the two scalar equations applied directly to raw Q8, even if a table hash repeats. Exact supplied pairs and hand arithmetic also expose wrong semantics. Repeatability alone cannot establish fidelity.

## Kill criterion

A completed valid comparison with any over-bar pair or operand mismatch rejects the candidate (FAIL); report first witnesses and counts, do not fix. An accepted wrong-answer control ends the step immediately as a finding; do not fix it. Source disagreement, missing pin, inconclusive or incorrect table certification, unstable or disagreeing oracle, wrong hand anchor, broken harness, resource stop or inability to complete the five deterministic runs: STOP/no verdict, keep the first receipt, no self-retry. No rule for resuming. No warmup or debug runs. Limit each fresh process to 120 seconds elapsed from launch (if gated, from slot grant), <=1 GB RSS, CPU cores 0-1; no GPU or spend. Stop below 10,000 MB free or at 20:09:41 UTC lane deadline, including waits.

## Runs

Five sequential fresh Python processes, numbered 1-5, each generating/certifying the same single table, checking anchors and named controls, then scoring the ordered grid. First detected STOP is final. No exclusions. SHA-256 of deterministic JSON payload (UTF-8, sorted keys, compact separators, no newline); keep UTC start and elapsed time outside this digest. Save one immutable receipt per run. Report n, median/sample SD/min/max of each candidate maximum error across runs; five repeated processes are not independent samples or replication. No timing/speed claim.

Not in this step: weights, router or sparse addresses, Inkling tanh caps, frameworks or native dtype fidelity, full expert or model execution, proof, verifier, circuit cost, GPU, rentals or performance. These are local equations evaluated at supplied integers, not observed activations.

## Amendments
