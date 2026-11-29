# PREREG: 20261129-240-qwen-packed-trace-ref
Issue: #240. Lane: packedref. Date (UTC): 2026-11-29 02:45. Base commit: 02d62eb63760fcaf68f47099c70f42aba04a7707 (origin/main).

## Hypothesis
A CPU reference that lays out the packed DeltaNet trace of one V head (layer 0, V head 0, real stock weights, the first 4 tokens of the fixture prompt, from sequence start) as signed-byte limbs, array by array as DESIGN 7.3 and `research/operators/qwen_m3/count_m3.py` `deltanet_limbs('per_token')` describe, and that also lays out the floor remainders the head's relations need but the design does not list, produces a limb count per V head per token within 10% of the design's 85,861.33, with every limb in its class.

## Metric
The design's count, read from main (checked by this lane, `count_m3.packed(..., strategy='per_token')` reproduces 95,057,841.16 entries per token, DeltaNet mixer share 88.07%, limbs per V head per token 85,861.33, overhead 1.2696):

| array (design) | per V head per token | limbs per value | design limbs |
|---|---|---|---|
| state S' (D x D) | 16,384 | 3 | 49,152 |
| floor remainder of S' (12-bit, committed) | 16,384 | 2 | 32,768 |
| per value channel j: conv out c_v, v, M, delta, o, w, s, t, y | 128 each | 3,3,3,3,3,2,2,3,4 | 3,328 |
| q/k path of the QK head (shared by 3 V heads, /3): conv out q, conv out k, SiLU q, SiLU k, q^, k^ | 128 each | 3,3,2,2,2,2 | 597.33 |
| scalars | not listed by the design | | 16 |
| total | | | 85,861.33 |

The reference (new directory `research/operators/qwen_packed_ref/`, numpy and Python integers) lays out, per token:
- A. every array of the table above, with the design's limb count, filled from the harness head's integer values;
- B. the scalars (the design counts a flat 16 and does not list them). Registered list and widths: a 2, beta 2; output norm sigma 3, Rc 5, e1 3, e2 3, rr 3, gap 3; q norm (the M2 isqrt form of IntHead.l2n, no Rc) sigma 3, e1 3, e2 3; k norm sigma 3, e1 3, e2 3 (42 limbs; the q/k scalars counted per V head, not shared). sigma of q is the isqrt before the factor 46,341. ar, br, z and the conv inputs xq, xk, xv are in_proj outputs, which count_m3 counts in the dense part, so they are not laid out here;
- C. the floor remainders the head's relations need that the design does not list. Registered widths: per value channel, remainders of M (divisor 2^24, 4 limbs), delta (2^12, 2), o (2^12, 2), conv out c_v (2^12, 2), w (2^24, 4), t (2^12, 2), y (2^8, 2): 18 limbs x 128 = 2,304; q/k path (/3): conv remainders of q and k (2^12, 2 each), the L2-norm rounding remainders (IntHead.l2n: 2 u 2^12 s' + s = 2 s k + r, r in [0, 2 s); for q s = 46,341 sigma and the numerator carries 2^12 more, 5 limbs; for k 3 limbs): 12 x 128 / 3 = 512.

Class of a value with n limbs: the balanced signed-byte digits l_i in [-128, 127], x = sum l_i 256^i, produced by l = ((x + 128) mod 256) - 128, x <- (x - l) / 256, n times; the value is in class iff the residue after n digits is 0 (3 limbs: -8,421,504 .. 8,355,711; 2 limbs: -32,896 .. 32,639, the upstream "two limbs end at 32,639" of docs/model.md). A remainder is also checked against its exact class [0, divisor). Every value is recomposed from its limbs and compared with the harness value exactly.

Primary number: built limbs per V head per token = A + B + C, and ratio built / 85,861.33. Also reported: per-array counts next to the design's, max |value| and max |limb| per array, the count of A alone, and the full-model entries per token with the built per-head figure substituted in count_m3's formula (48 V heads x 48 DeltaNet layers / 3 limbs per entry x the planner overhead 1.2696, the dense parts unchanged). That full-model number is a COUNT; the overhead factor and the dense parts are not built here.

Harness values: `experiments/20261109-8-qwen-real-weights/real_head.py` `IntHead` (PR #68, merged; the M2 contract of `research/operators/qwen_deltanet_m2/head_reference.py` on real weights, F = 12, tap scale 2^12), imported unchanged. The reference steps the head token by token with IntHead's own methods to obtain the intermediates (conv out, SiLU, q^, k^, a, beta, M, delta, S', o, w and the norm scalars), and checks that its S', o and y equal `run_int`'s outputs exactly at every token. The design's M3 gated-norm values s, t, y have no harness counterpart (M2 has cg and y = floor(cg w / 2^12)); this reference forms them as DESIGN 5.4 says: s = SiLU(z) at 2^12 by IntHead.silu, t = floor(s w / 2^12), y = floor(gain_int t / 2^8), gain_int = row 0 entries 1536..1663 of PR #231's table M (RNE(2^8 sqrt(128) gain), exponent 8 in PR #231's summary). These three are labelled "derived here, not harness values".

Input: stock Qwen/Qwen3.8-27B at the pinned revision 37561816e66b5b9153b1b64c10968c18c1e6f4a0, layer 0, V head 0 (QK head 0). Weights: PR #231's head-0 data, read only, each tensor's SHA-256 checked against the merged `experiments/20261109-8-qwen-real-weights/runs/stream-stock.json`, and M.i32 against `experiments/20261121-229-qwen-m3a1-weight-side/runs/weights-head0.json`. Tokens: the first 4 of PR #124's fixture prompt `FIXTURE = [760, 6511, 314, 14898, 369]` ("The capital of Italy is", `experiments/20261110-8-qwen-q1-deep-fidelity/q1_forward.py`), so 760, 6511, 314, 14898. Head inputs as PR #68's `inproj` and `heads`: float64 zero-centred RMSNorm of the embedding rows with `layers.0.input_layernorm.weight`, the in_proj matmuls, quantised to 2^12 by IntHead.

## Acceptance threshold
PASS if both hold: (1) 0.9 <= built / 85,861.33 <= 1.1; (2) every limb of every value in A, B and C is in its class, every remainder in its exact class, and every recomposition equals the harness value (and S', o, y equal run_int's outputs). Each is reported PASS / FAIL separately.

## Kill criterion
Ratio outside [0.9, 1.1], or any limb out of class on these real inputs: report FAIL (the issue's negative result) and stop; nothing is changed to make it pass. Could not be built (for example a value the design lays out has no harness counterpart and cannot be formed): report exactly where it stopped. Lane hard stop 2026-11-29 04:50 UTC.

## Runs
The computation is deterministic integer arithmetic, so there is no variance to measure. Registered run: one run on the registered input (runs/real-head0-T4.json), then the same command 4 more times into separate files to show byte-identical counts and maxima (n = 5, all must agree). Debug only, before the registered run: synthetic Gaussian in_proj outputs (numpy seed 240, T = 4) with the same real head weights, into runs/debug-synthetic.json; the registered input is not run before the registered run. Checker controls (also registered, run once): a 2-limb value 32,640 and -32,897 and a 3-limb value 8,355,712 must be reported out of class; a remainder equal to its divisor must be reported out of class; a recomposition with one limb changed must be reported unequal.

## Prior art
DESIGN 7.3 and count_m3.py give the packed count by arithmetic only; no code has laid the arrays out. The upstream GPU prover writes committed cells as signed bytes, three to a packed entry (docs/format/11-1-machinery.md, `LANES`, and "In the programs a cell is a signed byte"). zkLLM, EZKL, Jolt and Expander use their own field encodings and have no Gated DeltaNet trace; nothing comparable exists for this recurrence. PR #68 measured layer-0 maxima (13-token prompts, F = 12) that bound what this run can see.

## What is NOT in this step
No proof, no relation, no CUDA, no sumcheck or lookup arrays: the factor 1.27 and the dense parts of the full-model figure are taken from the design unchanged, not built. Not the low-rank form, not the chunk-boundary handoff, not other heads or layers, not accuracy. Four tokens from sequence start on one head is not a worst case for any range; a PASS says the layout's limb widths hold on these inputs, not on all inputs. The M3 changes other than the gated norm (the 362-scaled q, the cA decay path, function tables keyed on cells) are not applied: the arrays are filled from the M2 harness values, which the design's per-array widths are meant to hold.

## Amendments

A1 (2026-11-29 02:57 UTC, after the debug run on synthetic inputs, before the registered run; nothing registered is changed). The debug run (runs/debug-synthetic.json, synthetic Gaussian in_proj outputs at scale 4, seed 240) put 16 of 512 values of s = SiLU(z) outside the design's 2-limb class (max 48,986 against 32,639). This is recorded now so it is not read as found after the registered run. Note also, from DESIGN 5.4 itself: the pinned SiLU table's largest output is 32,741, which is above the 2-limb class's top 32,639, so even a table-bounded s does not fit 2 signed-byte limbs. The registered widths and the threshold stay as registered: an out-of-class s on the registered input is a FAIL of criterion 2, reported as such. The checker controls ran before the registered run (runs/controls.json, all ok).
