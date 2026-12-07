# Full up-axis registration, issue #298 (Class B)

Coordinator-authorized clean restart after a shell approval pause, on base `12ad7696`. No pilot, exclusions, warmup, parameter search or self-retry. Question: does #275's unchanged Q16 table keep absolute real product error ≤198050379/10^12 on each source over both full supplied axes, rather than only 13 up values? The older analytic bound 0.0001983642578125 does not decide this.

## Prior art and pins

Within `experiments/20261202-274-expert-asymmetric-cap` on the base, SHA-256:
```
a7d58b81caac9f787142139f5b87558579abdd45f49c60f8464ccfcd6eede405 PREREG.md
f8f5def468004b13d32bfb8946ef89cca862540d1ea9c2db7951ecf47300ddf4 RESULTS.md
23113641d7d34fdc2dc5b140a65616c1cdf97f8fea52d55e1df99c047ba53338 ENV.json
327dfb2b322c18260e391bc443ae662f55d8fdc04de9a61df5270caedad72596 lowering.py
758be376dde7a4adab2ff5c3185ecbff4eb483f8141d72e0daa61ad871243011 oracles.py
5e059bac3ae40626c6657d67af4865584a2ea3490f1944b8d021034d9b39c903 runs/run-1.json
```
Verified whole-file hashes of the four upstream texts (no publisher code executed): DeepSeek-V4.1-Flash `314113f8a7dadb388215396ba5fbee2c610a04d6`, inference/config.json:19 `2e84f45cf1dac8c7fcbb200e96667d4b913275690668ed496f24c7747207a809`, inference/model.py:843-853 `e5decd76fe70fd56ef2f10124d245c6f64fb6a0003cc9068a1d3182a168b8d2d`; GLM-5.3-Flash `46a050bec13002ad29ee795c16e61cf4fa3c4a9c` config.json:253 `bb8f01c42cb92a52ca72e65afb4d5bd8d11aef083cd210e8de25dfb904f23e9f`, Transformers `f90e93c4f83974f634860e246cdfd2c68666d605` modeling_glm5_next.py:131-141 `9eb13f2de8e481b8edd4d7911d17a47649ce4ce5463f0b67f1e487772a71ca87`. Both limits 10. DeepSeek clamps up then gate; GLM unpacks gate/up then clamps gate then up. End at SiLU(gate)*up; downstream weights, casts and down projections differ.

## Metric and fixtures

Five sequential fresh processes, no RNG. First, each reproduces #275's certified 10,753 words (80-digit generation, separate 100-digit rational rounding certificate per word), signed int32 little-endian SHA-256 `12ba7d14215acc4c174805fef99f827de09430c6a46d07f617d5b57a1682150a`. Reuse its candidate and both original 100-digit readers on raw G=-8192..8191 and ordered U=(-8192,-2561,-2560,-2559,-256,-1,0,1,256,2559,2560,2561,8191). Require exact pinned maximum strings, first max (-3092,-8192), output 2, no cap or Q12-bar misses in 212,992 pairs per source before full scoring.

Full domain order: increasing raw G outer, increasing raw U inner (both -8192..8191 inclusive), DeepSeek then GLM as source tie-break. Both reals are raw/256. k=min(G,2560), v=clamp(U,-2560,2560), T=RNE(65536*SiLU(k/256)), y=RNE(T*v/4096), signed ties even. Independently enumerate each raw axis through each local source's real cap rule, verify membership against the candidate and counts and first raw reps before multiplying. 10,753 gate classes (last count 5,632); 5,121 up classes (first count 5,633; last 5,632); all others one. 55,066,113 distinct products per source represent 268,435,456 raw pairs per source, not model calls. Score operands separately from output.

DeepSeek uses g/(1+exp(-g)); GLM g*exp(g)/(1+exp(g)), no candidate helpers/table in either. At 100 decimal digits bracket each correctly rounded exponential by its adjacent neighbors. Propagate both endpoints exactly with rational arithmetic, order by value and require source intervals overlap. Round gate bounds outward to 2^-46; multiply by signed v (reverse if negative), subtract from y*2^42 over denominator 2^54, bound absolute error accounting for zero crossing. Exact floor cutoff 3567758452259. Straddlers use original Fraction bounds; unresolved is STOP. Also count misses against 1/4096 separately. Stream a gate row at a time; maxima: keep every possible contender whose coarse upper reaches the best certified lower (row then global pruning is equivalent), refine at original precision. Require separated maximum or ties proven by identical inputs or sign symmetry. Preserve exact worst bracket and earliest raw first miss and worst with full oracle interval. Use checked int64: |T*v|≤1677721600, |y|≤409600, each scaled endpoint magnitude ≤10*2^46*2560<2^61, absolute difference <2^62. Cross-check deterministic boundary/hand slices against scalar Python integer and rational operations, including exact RNE ties.

## Hand anchors and kill criteria

Separate from scored denominator. (2816,2) caps to (2560,2), i.e. (10,1/128). Scaled gate between 655330 and 655330.5, T=655330, product 1310660=319*4096+4036, 60 short of 320*4096. y=320 gives 0.078125; reference lies in (0.0781214,0.0781215), error <0.0000036. Truncation y=319 gives 0.077880859375, error >0.0002405; both sources must reject. (0,-8192) must produce (0,-2560) and exactly zero; retaining -8192 must fail the cap comparison despite identical zero output.

PASS iff both sources have zero operand disagreements and zero over-bar errors in all five runs. FAIL for valid misses, retain witnesses and counts rather than tune. Missing pins, baseline drift, accepted control, ambiguous/unstable oracle, harness, repeatability or resource fault: STOP, keep first receipt; no retries. Hash deterministic comparisons and table, record n/median/sample SD/min/max of miss counts and worst endpoints. ≤2 CPU cores, ≤1 GB memory, no grid or private temporary files, stop below 10 GB root free. No GPU, spending, weights, framework or layer execution, routing, Inkling soft caps, casts, down projection, model fidelity, proof or runtime comparison. No assertion upstream projections occupy this domain.
