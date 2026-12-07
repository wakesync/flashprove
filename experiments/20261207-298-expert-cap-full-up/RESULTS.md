# PASS: worst absolute product error on the full synthetic signed-14-bit Q8 grid stays below 0.000198050379 for both local DeepSeek/GLM transcriptions

The 13-up slice already contained a worst case. Expanding it to all 16,384 up integers did not change the first maximum: raw gate **-3092**, raw up **-8192**. The error on both transcriptions is between **0.00019805037805451556** and **0.00019805037805451558** real units. This leaves about **9.45 × 10⁻¹³** below the registered bar. No layer was executed.

| Per source per process | DeepSeek | GLM |
|---|---:|---:|
| Distinct capped pairs evaluated | 55,066,113 | 55,066,113 |
| Raw pairs covered | 268,435,456 | 268,435,456 |
| Cap disagreements | 0 | 0 |
| Raw pairs above 0.000198050379 | 0 | 0 |
| Raw pairs above the older 1/4096 budget | 0 | 0 |

**Baseline.** Before each full comparison, all 10,753 Q16 words were independently certified and matched the [registered digest](PREREG.md). The old 212,992-pair grid reproduced both pinned 100-digit maxima exactly and the same first witness. At that witness the cap operands are (-3092,-2560), the table word is -4 and the Q12 output is 2 (decoded 1/2048). No first over-bar pair exists. The [shared payload](runs/payload.json) records lossless oracle and worst-error rational endpoints separately for each source.

**Why this covers the grid.** In each source all raw gate and up values were checked independently before multiplying multiplicities. Only the upper gate class repeats (5,632); the two extreme up classes repeat 5,633 and 5,632 times. The integer candidate and both real-product enclosures depend only on these checked operands. A row at a time was sufficient. The decision used integer cutoffs and rational intervals, not a rounded decimal maximum. At (2816,2) both sources accepted 320/4096 and rejected truncated 319/4096. At (0,-8192) a missing lower up clamp was rejected by the operand check despite identical zero output. Neither control adds to the denominators.

**Repeat statistics.** For each source, n=5 serial fresh processes. Median/min/max of each mismatch count above: 0/0/0, sample SD 0. For each of the two exact worst-error endpoints, median=min=max is the corresponding `full.<source>.first_maximum.error` entry in the shared payload; sample SD 0. [Five process receipts](runs/receipts.jsonl) reference the same SHA-256 over sorted compact payload JSON. The comparison hash covers the packed tight- and old-bar failure masks, in that order, by increasing gate row. Reproduction command: [ENV.json](ENV.json). Coordinator-authorized clean restart after a shell approval pause; no warmup, exclusions or retries of this registered series.

**Limits.** Measured, unreplicated. Synthetic supplied inputs only, not evidence that upstream projections occupy this domain. Two local readings of pinned text, not native execution or independent replication. No weights, routing, Inkling soft caps, casts, down projection, model fidelity, proof or runtime comparison.
