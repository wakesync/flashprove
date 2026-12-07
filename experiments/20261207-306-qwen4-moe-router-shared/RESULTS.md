# FAIL: selecting the right eight experts did not preserve their weights

All four synthetic fixtures selected the same eight expert IDs as the BF16/FP32 eager emulation. The unit-Gaussian fixture nevertheless missed both registered accuracy gates: maximum weight error **0.129486** (limit 0.025) and block output relative L2 **0.266320** (limit 0.06). The full-softmax denominator is not the source of that discrepancy. Keep the eight-exp arithmetic identity; do not adopt this Q16 block as a faithful lowering.

| One-token fixture | Candidate 8th/9th gap (Q16 units) | Max weight error by ID | Block relative L2 | Sum error (Q16 units) |
|---|---:|---:|---:|---:|
| F1_unit_gaussian | 37,289 | .129486 | .266320 | 0 |
| F2_heavy_tail | 1,337 | .000778 | .005792 | 1 |
| F3_tight_margin | 512 | .000076 | .005365 | 2 |
| F4_exact_tie | 0 | .000122 | .004731 | 1 |

**Two distinct rounding effects.** On F1, the integer dot products for IDs 101 and 127 give 129.645065 and 130.173553. Eager stores both logits as BF16 130, giving each a final BF16 weight of 0.498046875. Q16 preserves their separation, assigning weights 24,154/65,536 and 40,974/65,536 respectively. This explains the weight mismatch without establishing what fraction of the output error comes from that site. F1 uses intentionally unscaled unit weights; it is not an estimate of stock-model error.

Separately, even *with identical logits*, FP32 softmax can collapse scores. For $e_i=\exp(z_i-\max z)$ and fixed selected set $T$, $(e_i/\sum_j e_j)/(\sum_{k\in T}e_k/\sum_j e_j)=e_i/\sum_{k\in T}e_k$. On the four fixtures, selected-only vs full-then-renormalized FP32 differed by at most 2.98e-8 before BF16 cast. Exact exp is strictly increasing; rounded probabilities are only nondecreasing. Distinct-logit collapsed probability bins per fixture: 1,0,0,0; no fixture changed top-eight membership from this effect. In the separate boundary probe, scores 0 and 2^-28 *did* collapse after FP32 softmax: ID 8 wins on logits, ID 7 wins on probabilities. Lowest-ID priority is the experiment's tie convention, not a guarantee of native framework topk.

**Checks and controls.** All integer outputs matched the [independent checker](checker.py) using separate matrix contractions, scalar quotient/remainder rounding, 48-digit decimal LUT evaluation and coordinate-wise block reconstruction. No honest domain/overflow refusals. Largest conservative raw dot/product bound 194,289,437,893,459,968 (<2^63); wires checked against signed 48 bits. These are fixture bounds. F2 missing renorm exceeded the weight gate (.138997 vs .025); removing the shared sigmoid gate exceeded the block gate (1.655368 vs .06). Moving the weight before down changed an integer output by up to 32 Q16 units on F1: this detects different rounding placement, not a different real-valued linear map. Swapped rank, duplicate and out-of-range IDs, wrong side of strict cutoff, higher-ID exact tie and below-domain exp all refused. F3 selected ID 8; F4 selected ID 7. The candidate uses sparse public tables, not a small-table argument: full Q16 key domains have 33,554,433 entries each for exp, SiLU and sigmoid.

## Arithmetic budget for one token

| Quantity | One layer | 40 layers |
|---|---:|---:|
| Router MACs | 524,288 | 20,971,520 |
| Routed expert MACs | 25,165,824 | 1,006,632,960 |
| Shared expert MACs | 3,145,728 | 125,829,120 |
| Shared scalar gate MACs | 2,048 | 81,920 |
| **Total linear MACs** | **28,837,888** | **1,153,515,520** |
| Top-k comparison slots | 256 | 10,240 |
| Shifted exp, selected / naive | 8 / 256 | 320 / 10,240 |
| Renorm sum additions / divisions | 7 / 8 | 280 / 320 |
| SiLU / shared sigmoid lookups | 4,608 / 1 | 184,320 / 40 |
| SwiGLU activation products | 4,608 | 184,320 |
| Routed post-down products | 16,384 | 655,360 |
| Shared broadcast products | 2,048 | 81,920 |

The 256 slots budget 7 adjacent ranks + 248 excluded-vs-cutoff comparisons + one pad. Distinctness, ID membership and tie keys also need checking; this is not the cost of sorting 256 scores. Eight instead of 256 exp lookups saves 9,920 over 40 layers. The complete routed BF16 table is 1,536 MiB/layer (256 × 3 × 2,048 × 512 × 2 bytes), **60 GiB** over 40; selected matrix payload is 48 MiB/layer, excluding the shared triple and router. Table size measures bytes to bind, not a commitment or proof. Q4a (#297) adds 342,360,064 mixer MACs (including final), bringing these two components to **1,495,875,584 MACs/token**. No attention, lexical or LM-head costs included. No claim about circuit constraints, proof time or memory.

**Replay:** from this directory run `python3 -B replay.py` then `python3 cost.py`. [Five fresh serial processes](repeats.json) produced identical [receipt bytes](one-run.json), SHA-256 `3fbd65c7b4b7c8fe7e0ca2cb41f90e0d262e9eef38e9014b85d438054a41f260`, SD=0 (not independent samples). [Registration](PREREG.md) unchanged. Synthetic fixtures only, zero real Qwen4 weights; NumPy emulation, not native-kernel parity. No full-model fidelity or cryptographic proof. Measured, unreplicated.
