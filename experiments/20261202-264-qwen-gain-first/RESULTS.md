# Gain-first rounding does not reproduce the stored M2 output

**FAIL, measured and unreplicated.** On stock layer 0, head 0, rounding the gain–gate product first reduced the number of differing coordinates from **69 to 7 out of 512**. The registered bar was zero. The first difference is token **760**, channel **113** (zero-based): M2 returned **−3**, the decoded candidate returned **0**. Reordering the products is not enough to use this rule as an exact substitute for this M2 output. [First run](runs/run-1.json), [five-run summary](runs/summary.json), [registration](PREREG.md).

| Token, in sequence | Legacy: differences / 128 | Legacy max absolute error | Gain-first: differences / 128 | Gain-first max absolute error |
|---:|---:|---:|---:|---:|
| 760 | 24 | 10 | 2 | 3 |
| 6511 | 2 | 3 | 1 | 2 |
| 314 | 25 | 10 | 2 | 3 |
| 14898 | 18 | 9 | 2 | 1 |

Source for all four rows: [`baseline` and `candidate` in run 1](runs/run-1.json). Errors are integer units. Per-token SHA-256 values for the oracle state, pre-normalization output, oracle output, legacy output, candidate bytes and candidate decoded output are in the same records. The comparator decodes four actual signed-byte planes; it does not compare the candidate's pre-packing quotient to the oracle.

- **Inputs PASS.** [Fetch receipt](runs/inputs.json): nine complete tensors and four embedding rows, 168,888,768 bytes read, every range and digest checked. No table was fetched or reconstructed; the per-channel gain came directly from the pinned norm tensor.
- **Baseline gate PASS.** All four state matrices and all four pre-normalization vectors agree with their frozen oracle arrays; all legacy values recompose and match the registered mismatch and maximum-error vectors above. Source: `baseline` in each raw run. `run_int` and the packed trace share input projection and upstream arithmetic. Independence here means a separate oracle execution with read-only output copies *before* encoding any candidate, not independently implemented upstream arithmetic.
- **Signed controls PASS.** All five hand-computed cases gave the registered coefficient, decoded quotient and remainder. The checker rejected both invalid statements: a remainder of −1 for the negative product, and a changed low digit with an unchanged remainder. Source: [`controls`](runs/run-1.json). These are tests of a local arithmetic check, not verifier rejections.
- **Representation and final floor PASS; equality FAIL.** Every fixture coordinate had zero residual high digit, exact recomposition, and the exact floor identity with a valid remainder. Seven decoded coordinates nevertheless disagreed with the separately saved M2 outputs. In [`first_difference`](runs/run-1.json) the fixture index and both outputs are real observations. Its complete `(s,G,w,expected,actual)` illustration is the registered **public synthetic analogue**, not those private intermediate values: rounding a scaled gate of 1.49 to 1 before multiplying by 2 yields 2 rather than 3 at `w=4096`. This illustrates one way roundings can differ; it does not attribute the first real error to gate rounding alone.
- **Determinism PASS.** [Runs 1](runs/run-1.json), [2](runs/run-2.json), [3](runs/run-3.json), [4](runs/run-4.json), [5](runs/run-5.json) match except for UTC start. Median differing coordinates per 512: legacy 69 (sample SD 0, min/max 69/69), candidate 7 (SD 0, min/max 7/7). [Summary](runs/summary.json). No warmup, exclusions, debug runs, amendments or second coefficient rule. Repeated counts on the same input are not estimates across inputs.

## NOT established

No exact M3 handoff, proof, verifier change, lookup table, general SiLU limb width, commitment tie, equivalence to BF16, edited-checkpoint behavior or independent replication. This negative result applies to this rule and fixture; it does not identify a replacement or establish error rates for any other head, token sequence or layer.
