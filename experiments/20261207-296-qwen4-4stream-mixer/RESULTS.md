# PASS: synthetic four-stream residual mixer

The registered Q16 lowering stayed within both error limits on each of three one-token fixtures, for branch mixing and final collapse. The largest relative L2 error was 0.008386 (Gaussian mixed input; cap 0.04). This supports testing the arithmetic on real activations, not adopting it as a proved or faithful decoder. Zero real Qwen4 weights; no full-model fidelity or cryptographic proof. No stacked numerical run, branch computation, native runtime kernel or GPU measurement.

## Fidelity

Entries are relative L2 / maximum absolute error, rounded here only. The independently invoked final mixer had the same mixed output as the combine call; it has no injection/write-back. Reference: pinned eager operator sequence in NumPy, BF16 values and stores, FP32 reductions and linear accumulation. Fixed-point products, accumulations and divisions are integer; public table entries are prepared on demand. See [registration](PREREG.md) for all thresholds and generation rules.

| Fixture | Mixed input | Injection weights | Updated streams |
|---|---:|---:|---:|
| Unit Gaussian | .008386 / .050735 | .006365 / .018829 | .005634 / .076126 |
| Unequal RMS + outliers | .003761 / .014236 | .002216 / .003052 | .002276 / .086578 |
| Near LUT endpoints | .001745 / .002960 | .000184 / .000397 | .001737 / .015625 |

Five fresh serial processes gave identical [receipt bytes](one-run.json), SHA-256 `1756c9a38767872367f3cff77874ac42b062f07e997ed259c34f63ee59a98790`; SD=0 for each reported error across repeats, not five independent samples. A separate scalar Python-int checker using 64-digit decimal LUT math reproduced all 12 integer output digests (same fixtures, not independent replication).

**Controls.** On the outlier fixture, wrong RMS grouping, missing gain offset and omitted down /4 raised mixed relative errors to .69667, .99414 and .21926. Omitting injection /4 and dropping injection doubling raised injection errors to .24345 and .49977. Reversed stream assignment raised write-back error to .09340. All exceeded .04. Both one-past endpoints of all three LUTs and the one-past positive i32 wire and i64 preflight bound were explicitly rejected (8/8).

**Range.** Largest absolute i32 wire 532,676,608 (30 signed bits; 2 spare), largest absolute conservative preflight bound 36,028,797,018,963,968 (57 signed bits; 7 spare). All multiplication/reduction bounds are checked before evaluation; addition/doubling of checked i32 operands uses i64 then a wire check. The saturation fixture reached 127/128 of both activation LUTs' positive domain (127 of 128, 8128 of 8192); no clipping. RMS key peak 390,917 out of 16,777,216. Large tables are a real layout question: inclusive domains have 16,777,217 inverse-RMS, 65,537 SiLU and 4,194,305 sigmoid entries. No table commitment, lookup argument or small-table decomposition tested.

## Mixer operation budget per token

| Count | One combine | Final | One decoder layer | 40 layers + final |
|---|---:|---:|---:|---:|
| Linear MACs | 4,227,072 | 4,194,304 | 8,454,144 | 342,360,064 |
| RMS groups (width 2048) / inverse lookups | 4 | 4 | 8 | 324 |
| SiLU lookups | 256 | 256 | 512 | 20,736 |
| Sigmoid lookups | 8,196 | 8,192 | 16,392 | 663,872 |
| Feature gate products | 8,192 | 8,192 | 16,384 | 663,552 |
| Branch injection products | 8,192 | 0 | 16,384 | 655,360 |
| Residual adds | 8,192 | 0 | 16,384 | 655,360 |

The 80 combine calls each add a four-row injection projection; the 81st mixer has no such matrix or branch. One MAC is one matrix coefficient times one input accumulated into a row. Norm and mean internals are not charged as matrix MACs. Per group: 2,048 squares, 2,047 reduction adds, one mean requantization, one inverse lookup and two scaling products per feature. Per call: 2,048 four-term feature means. Counts are arithmetic requirements, **not circuit constraints, prover time, memory or proof size**. [Shape formulas and independent row traversal](cost.py) agree.

A single-stream dense RMS site has one group, zero mixer matrix MACs, zero SiLU/sigmoid lookups and neither gated product; ordinary branch residual addition still applies. Matched width: 8,192 vs 2,048 carried scalars (4x) and 324 vs 81 RMS groups on the same 81-site schedule. Stock dense Qwen3.8-27B uses width 5,120 instead, so Qwen4 carries 1.6x its scalar state, not 4x. Per decoder layer compare eight width-2,048 norms against two width-5,120 norms, 16,384 vs 10,240 normalized features. Peak carried state is not multiplied by layer count.

**Replay** from this directory: `python3 replay.py`, `python3 -B verify.py`, `python3 cost.py`. Compare outputs to [repeat hashes](repeats.json) and [cost receipt](cost.json); environment in [ENV.json](ENV.json). No tuning or changes to registered gates. Measured, unreplicated.
