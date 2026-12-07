PASS on the three registered synthetic post-lookup PLE fixtures. All 33 split continuations reproduced the integer outputs and nine-row state bit for bit; their prefix caches also matched the zero-padded histories. The independent whole-sequence interpreter matched all raw dots after scaling, signed roots, returned outputs and final states. Each fixture covers 12 tokens, 48 scalar gates and 98,304 output coordinates.

| Fixture | Relative output L2 | Max absolute output error | Max absolute signed-root error |
|---|---:|---:|---:|
| F1 scaled normal | 0.005121 | 0.062347 | 0.055283 |
| F2 zero/tiny | 0.003716 | 0.020264 | 0.0000153 |
| F3 heavy tail | 0.003583 | 0.092651 | 0.012283 |
| Registered limit | 0.020 | 0.200 | 0.060 |

The closest call was F1's signed root, not its output. F2 had pre-root Q32 addresses `[0, 2896, -2896, -741017]` each token; eager tiny gates were ±6.743e-7. Giving zero a positive root changed 12 gates; omitting the floor changed 24. Dilation-1, stale state at split 9, global RMS, missing gain offset and rotated queries all changed returned outputs. Both one-past endpoints of all four LUTs and a deliberately excessive accumulator bound were refused; no honest range violation. [`one-run.json`](one-run.json) has exact counts and errors. The candidate runs both dense projections afresh in each chunk. The checker uses independently encoded, bounded-exact FP64 integer projections, Python integer reductions and direct sequence indexing rather than the streaming cache.

**Per model token:** one PLE site (`layers.1`, not 40). Key/value projection: 16,777,216 + 4,194,304 = **20,971,520 linear MACs**. Three sets of four width-2048 RMS norms; 8,192 dot MACs, four signed roots, four sigmoids and 8,192 shared-value products. Depthwise convolution adds 32,768 MACs, 8,192 SiLU evaluations and 8,192 residual additions. Another 8,192 additions apply the returned injection in the decoder. [Q4a #297](https://github.com/wakesync/flashprove/pull/297) and [Q4c #308](https://github.com/wakesync/flashprove/pull/308) account for 342,360,064 and 1,153,515,520 linear MACs respectively; with PLE the linear-only subtotal is 1,516,847,104. This is not a full decoder budget. PLE carries 73,728 normalized scalars per sequence, 144 KiB BF16 or 288 KiB at signed 32-bit Q16 wire width, plus the two IDs for lookup (#300). This is persistent token history, unlike Q4a's 8,192 live stream elements or Q4c's selected parameter bytes. Python storage is not a packed deployment.

**Reproduce:** from this directory run `python3 -B replay.py` and `python3 -B cost.py`. Five fresh serial processes yielded SHA-256 `5812f5d925821220e56d031468ddce14b8d3f0e725e52a1cbc5442cd9d80d5f6` each, sample SD 0 on all nine error statistics. These repeats test determinism, not independent replication.

Three 12-token synthetic fixtures only; zero real Qwen4 weights; NumPy BF16/FP32 emulation, not native kernel parity. One unpadded post-lookup injection, not lookup or full-model fidelity. Counts are arithmetic, not proving costs. No cryptographic proof or full LUT certification.
