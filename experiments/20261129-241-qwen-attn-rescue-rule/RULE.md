# RULE: V13, one extra bit on the value cell (issue #241)

Status: a rule on paper. It was chosen by the registered procedure of `PREREG.md` from PR #178's committed in-sample records. **It has not been run on any model.** No fidelity number exists for it, in sample or held out. Passing the arithmetic below is not admission of Qwen's attention and not a soundness argument.

Every number in this file comes from a committed run file of this directory: `runs/describe.json` (the registered run), `runs/n4-report.json` (exact integers), `runs/headroom.json` (post hoc, Amendment A2), `runs/implied-clamps.json` (post hoc, Amendment A3). The tables were generated from those files, not typed.

## 1. The rule in one paragraph

Keep upstream's integer attention as it is (`docs/model.md` section 6; PR #178's `int_attn.py`), with three changes to the scales and clamps only:

1. The value cell gets one more bit: values are clamped to -4,095 .. 4,095 instead of -2,047 .. 2,047.
2. Queries and keys use the narrow fallback of `research/operators/qwen_ops/DH256-ROTARY.md` section 2a: clamp 1,665, legacy 32-bit score digit, kFD = 16. This is the layout the rule is stated under (PREREG decision step 4).
3. Every exponent is fitted with a headroom margin: 9/8 for q, 9/8 for k, 5/4 for v.

The alternative (PKV, one value exponent per key-value head with the 12-bit value cell) is section 6. It has no exponent table: the committed records do not contain what it needs.

## 2. Integer definition

Per attention layer, from PR #178's `runs/layers.jsonl` (the same in both of its arms): `mx_q` = the largest |q| / sqrt(256) over the 10 in-sample prompts, where q is the rotated query (the 1/sqrt(dh) of the score is folded into q, as in `int_attn.py`), `mx_k` = the largest |k|, `mx_v` = the largest |v|. They are binary64 numbers and are read as exact rationals.

- Clamps: `CL_q = CL_k = 1,665`, `CL_v = 4,095`.
- Margins: `m_q = 9/8`, `m_k = 9/8`, `m_v = 5/4`. Each is the smallest element of {1, 9/8, 5/4, 3/2, 2} at or above the leave-one-prompt-out overshoot r_t of PREREG definition D3: r_q = 1,725 / 1,553 = 1.1108 (layer 47), r_k = 785 / 737 = 1.0651 (layer 3), r_v = 1,277 / 1,059 = 1.2059 (layer 19); all three on prompt `p03-repeat-word` (`runs/describe.json`, `D3`, `margins`).
- Exponent: `E_t` = the largest integer E with `m_t * mx_t * 2^E <= CL_t`.
- Softmax shift: `sh = E_q + E_k - 8` (rx = 8), moved into 4 .. 12 by changing E_q if needed (PR #176's registered rule). No layer needed the adjustment; sh is 8 or 9 on every layer.
- Quantisation: `w = RNE(x * 2^E_t)` (ties to even), cell = `w` clamped to `-CL_t .. CL_t`. Entries beyond the clamp are clamped and counted.
- The integer core is unchanged: integer scores, row maximum subtracted, `u = floor((M - s) / 2^sh)`, weight `rne(2^12 exp(-u / 256))` for `u < u0 = 2,307` and 0 otherwise, `o = floor((2 * sum(e v) + Z) / (2 Z))`, read at scale `2^-E_v`.

### The frozen table

"headroom" is `CL_t / (mx_t * 2^E_t)`: how far above the in-sample maximum an entry may go before it clamps. The margin is only a floor for it; because exponents are powers of two the real headroom lies anywhere from the margin to just under twice the margin (`runs/headroom.json`). The last column is the same arithmetic under wide33 (q and k clamp 2,047, 33-bit digit, kFD = 17): a second table, not a second rule.

| layer | mx_q | mx_k | mx_v | C2047 fit E_q E_k E_v sh | rule (narrow) E_q E_k E_v sh | headroom q | k | v | wide33 E_q E_k E_v sh |
|---|---|---|---|---|---|---|---|---|---|
| 3 | 0.668039 | 12.2653 | 7.05503 | 11 7 8 10 | 11 6 8 9 | 1.2170 | 2.1211 | 2.2673 | 11 7 8 10 |
| 7 | 0.662265 | 14.2515 | 8.45876 | 11 7 7 10 | 11 6 8 9 | 1.2276 | 1.8255 | 1.8911 | 11 6 8 9 |
| 11 | 0.812793 | 14.5503 | 9.45032 | 11 7 7 10 | 10 6 8 8 | 2.0005 | 1.7880 | 1.6927 | 11 6 8 9 |
| 15 | 0.662047 | 17.9159 | 6.7523 | 11 6 8 9 | 11 6 8 9 | 1.2280 | 1.4521 | 2.3690 | 11 6 8 9 |
| 19 | 0.574431 | 18.1364 | 9.97603 | 11 6 7 9 | 11 6 8 9 | 1.4153 | 1.4344 | 1.6035 | 11 6 8 9 |
| 23 | 0.837149 | 20.2531 | 13.8457 | 11 6 7 9 | 10 6 7 8 | 1.9423 | 1.2845 | 2.3106 | 11 6 7 9 |
| 27 | 0.686449 | 21.6609 | 27.6994 | 11 6 6 9 | 11 6 6 9 | 1.1843 | 1.2010 | 2.3100 | 11 6 6 9 |
| 31 | 0.730817 | 23.0375 | 42.796 | 11 6 5 9 | 10 6 6 8 | 2.2249 | 1.1293 | 1.4951 | 11 6 6 9 |
| 35 | 0.737285 | 19.7726 | 38.3008 | 11 6 5 9 | 10 6 6 8 | 2.2054 | 1.3157 | 1.6706 | 11 6 6 9 |
| 39 | 0.795357 | 20.8431 | 32.1708 | 11 6 5 9 | 10 6 6 8 | 2.0443 | 1.2482 | 1.9889 | 11 6 6 9 |
| 43 | 0.861951 | 20.0702 | 55.1601 | 11 6 5 9 | 10 6 5 8 | 1.8864 | 1.2962 | 2.3200 | 11 6 5 9 |
| 47 | 0.842134 | 18.276 | 50.6574 | 11 6 5 9 | 10 6 6 8 | 1.9308 | 1.4235 | 1.2631 | 11 6 6 9 |
| 51 | 0.837644 | 17.0112 | 49.2379 | 11 6 5 9 | 10 6 6 8 | 1.9411 | 1.5293 | 1.2995 | 11 6 6 9 |
| 55 | 0.905258 | 15.1418 | 34.8955 | 11 7 5 10 | 10 6 6 8 | 1.7961 | 1.7181 | 1.8336 | 10 6 6 8 |
| 59 | 0.950804 | 14.6247 | 94.5129 | 11 7 4 10 | 10 6 5 8 | 1.7101 | 1.7789 | 1.3540 | 10 6 5 8 |
| 63 | 0.888884 | 12.5641 | 133.384 | 11 7 3 10 | 10 6 4 8 | 1.8292 | 2.0706 | 1.9188 | 10 7 4 9 |

Against PR #178's C2047 fit, the rule under the narrow layout gains one value bit on 11 of the 16 layers (7, 11, 19, 31, 35, 39, 47, 51, 55, 59, 63) and none on 5 (3, 15, 23, 27, 43): on those five the 5/4 margin uses up the extra bit. It loses one query bit on 11 layers and one key bit on 6 (table in `RESULTS.md` section 4). The three failing layers 31, 35 and 39 each gain the value bit and lose a query bit.

## 3. Admission arithmetic at dh = 256, redone exactly

Script: `n4_arith.py` (Python integers and `fractions` only; transcribed from `verifier/src/vf_attention_shape.h` `AFork::shape()` and `shd()` at main 02d62eb6). Its 29 unit tests pass and reproduce the constants already on main: PR #176 PREREG's N4 numbers, and the tables of DH256-ROTARY.md sections 2a, 2c and 2d (`runs/unit-tests-n4.json`, `test_n4_arith.py`). No constant on main failed to reproduce.

The script transcribes the tests of `shape()` that depend on the numbers below (the list of PREREG Metric A). `shape()` has further tests on parameters that are not fixed here (for example `af-shape-lmS`); those were not evaluated.

Parameters: ldh = 8 (dh = 256), Ty = 2^18, lt = 10, S = 12, rx = 8 (so u0 = 2,307), shifts 4 .. 12. Rows that depend on the shift are shown at sh = 4 and sh = 12; every shift 4 .. 12 was evaluated and holds (`runs/n4-report.json`, `layouts`, `all_ok`).

### 3a. The rule's layout: q and k clamp 1,665, value clamp 4,095, 32-bit digit, kFD = 16

| narrow-1665, value clamp 4,095 | sh | left side | | bound | holds |
|---|---|---|---|---|---|
| af-policy-kF rows>=u0+nHD | 4 | 65,536 | >= | 45,634 | yes |
| af-policy-kF rows<=u0+2nHD | 4 | 65,536 | <= | 88,961 | yes |
| af-policy-C | 4 | 102,448 | <= | 16,777,216 | yes |
| af-no-wrap-N3 | 4 | 578,748,844,554,200,672 | < | 2,305,843,009,213,693,951 | yes |
| af-no-wrap-N4 | 4 | 4,258,408,032 | < | 4,294,967,296 | yes |
| af-policy-kF rows>=u0+nHD | 12 | 65,536 | >= | 48,511 | yes |
| af-policy-kF rows<=u0+2nHD | 12 | 65,536 | <= | 94,715 | yes |
| af-policy-C | 12 | 9,515,008 | <= | 16,777,216 | yes |
| af-no-wrap-N3 | 12 | 578,748,844,573,025,792 | < | 2,305,843,009,213,693,951 | yes |
| af-no-wrap-N4 | 12 | 4,277,233,152 | < | 4,294,967,296 | yes |
| af-no-wrap-N1 |  | 4,416,003,440,896 | < | 1,152,921,504,606,846,976 | yes |
| af-no-wrap-N2 first |  | 288,232,850,187,354,240 | < | 2,305,843,009,213,693,951 | yes |
| af-no-wrap-N2 radix |  | 262,528 | < | 1,048,576 | yes |
| af-no-wrap-N5 |  | 4,415,297,945,600 | < | 1,152,921,504,606,846,976 | yes |
| af-no-wrap-N6 |  | 565,200,528,932,865 | < | 1,152,921,504,606,846,976 | yes |
| af-no-wrap-N9 |  | 131,072 | < | 1,152,921,504,606,846,976 | yes |

At (lt, S) = (10, 12), all transcribed conditions hold (`all_ok` true). At the largest admitted C (16,711,680) the no-overflow conditions N1 to N9 also hold for every one of the 182 pairs (lt, S) with lt in 2 .. 16, S in 1 .. 14 and lt + S + 1 <= 24 (`superset_failures` 0). This is a superset bound check, not 182 admitted parameter files, and A2 is partly met: the kFD occupancy and C policy rows were not evaluated at the other 181 shapes.

The only condition of `shape()` that moves when the value clamp goes from 2,047 to 4,095 is N6, whose first term is `2 TS b_v`: its left side goes from 565,183,349,063,681 to 565,200,528,932,865, against a bound of 2^60 (`n6_left`; unit test `test_only_n6_moves_with_bv`).

### 3b. The same rule under wide33 (second table): q and k clamp 2,047, value clamp 4,095, 33-bit digit, kFD = 17

| wide33, value clamp 4,095 | sh | left side | | bound | holds |
|---|---|---|---|---|---|
| af-policy-kF rows>=u0+nHD | 4 | 131,072 | >= | 67,796 | yes |
| af-policy-kF rows<=u0+2nHD | 4 | 131,072 | <= | 133,285 | yes |
| af-policy-C | 4 | 102,448 | <= | 16,777,216 | yes |
| af-no-wrap-N3 | 4 | 1,157,497,687,028,016,736 | < | 2,305,843,009,213,693,951 | yes |
| af-no-wrap-N4 | 4 | 6,436,431,456 | < | 8,589,934,592 | yes |
| af-policy-kF rows>=u0+nHD | 12 | 131,072 | >= | 72,144 | yes |
| af-policy-kF rows<=u0+2nHD | 12 | 131,072 | <= | 141,981 | yes |
| af-policy-C | 12 | 9,515,008 | <= | 16,777,216 | yes |
| af-no-wrap-N3 | 12 | 1,157,497,687,046,841,856 | < | 2,305,843,009,213,693,951 | yes |
| af-no-wrap-N4 | 12 | 6,455,256,576 | < | 8,589,934,592 | yes |
| af-no-wrap-N1 |  | 4,416,366,444,800 | < | 1,152,921,504,606,846,976 | yes |
| af-no-wrap-N2 first |  | 288,232,850,187,354,240 | < | 2,305,843,009,213,693,951 | yes |
| af-no-wrap-N2 radix |  | 262,528 | < | 1,048,576 | yes |
| af-no-wrap-N5 |  | 4,415,297,945,600 | < | 1,152,921,504,606,846,976 | yes |
| af-no-wrap-N6 |  | 565,200,528,932,865 | < | 1,152,921,504,606,846,976 | yes |
| af-no-wrap-N9 |  | 131,072 | < | 1,152,921,504,606,846,976 | yes |

All conditions hold under the proposed 33-bit digit formulas of DH256-ROTARY.md section 2c. That layout is not implemented and depends on a 17-bit lookup that does not exist (DH256-ROTARY.md section 2d).

### 3c. For comparison: the legacy layout fails

With one clamp of 2,047 for q and k, a 32-bit digit and kFD = 16, `af-policy-kF` (rows >= u0 + nHD) and `af-no-wrap-N4` fail at every shift, with either value clamp (`layouts`, `legacy-2047`, `all_ok` false). This is the known obstruction of DH256-ROTARY.md; the value cell does not change it.

### 3d. The largest admissible clamp or cell

- q and k, N4, dh = 256, 32-bit digit: the largest clamp is **1,665** for every admitted C (C up to 16,711,680). At the standard softmax's own C for sh = 12 it is 1,668; at C = 0, which is not an admitted configuration, 1,672 (`max_qk_clamp_n4`).
- q and k, N4, dh = 256, 33-bit digit (proposed): 2,360 at the largest C.
- v, N6: the largest value clamp N6 admits is 137,371,580,413 at lt = 10, S = 12, and 68,652,104,701 at the tightest of the 182 pairs (`max_v_clamp_n6`). **N6 does not bind the value cell.** 4,095 is the issue's "one extra bit", not the largest value the arithmetic admits. Wider value cells are not in the registered candidate list and were not examined.

## 4. What changes for the verifier's admission

A list of obligations, read from the code at main 02d62eb6. Not a design, not an implementation, not a soundness argument. Nothing under `verifier/`, `prover/` or `blocks/` was changed.

Today one constant, `CLAMP = 2047` (`vf_attention_shape.h` line 15), serves q, k and v. It enters: `Smax = dh * CLAMP^2` (line 214); N6's first term (line 244); the clamp table FC (`cp_verify.cpp` lines 640 to 641: row `t + 2^28 (clamp(t - 32768) + CLAMP + 1)`); and `CLAMPED_CELL_BOUND = CLAMP + 1` (line 387), which becomes `BC` (`cp_verify.cpp` line 1450) and `BCh` (line 1859).

1. **Three clamps instead of one.** `Smax` must use the q/k clamp (1,665) and N6 the value clamp (4,095). Legacy parameter files must keep their exact verdicts: the new clamps are opt-in and bound to the statement, never a replacement for the global constant.
2. **A value clamp table with a 13-bit output.** Shaped like FC with offset 4,096: row `t + 2^28 (clamp_4095(t - 32768) + 4096)`, 65,536 rows, largest row 2,198,754,885,631, below 2^41 (`fc_row_max`). The layer-side constant of the CV lookup changes from `2^15 + 2^39` to `2^15 + 2^40` (`vf_layers_check.inc` lines 466 to 475 use `2^39` for CN1, CN2, CQK and CV alike).
3. **A q/k clamp table at 1,665** (DH256-ROTARY.md section 2a's FCQK): if it keeps the offset 2,048, the CQK constant stays `2^15 + 2^39`. CQK must actually prove that q and k are that clamp's outputs; putting 1,665 into Smax while FC still admits 2,047 would be unsound.
4. **The site "o"** (`cp_verify.cpp` line 1488: `A = dq * BC * BWw`). o is a rounded mean of values of v and keeps v's bound, so BC for this site becomes 4,096 and A goes from 51,539,607,552 to 103,079,215,104 (dq = 6,144). For every digit form and every shift the KL range test admits, with 4 or 5 residual-stream limbs, the verdicts of U-o and W-o are the same with 4,096 as with 2,048 (`site_o`, `differs` empty; unit test `test_site_o_no_verdict_change`).
5. **Other uses of `CLAMPED_CELL_BOUND`, read but NOT analysed here.** `acc = d * BC * BWw` (line 1450) is the bound used by the sites gate, up, qk, v and lr. By the comment at lines 1444 to 1449 BC bounds "the clamped cells a, m and v"; a and m are norm outputs and keep 2,047 under this rule, so the single constant would have to be split, and which of those sites would need 4,096 was not worked out. `W-xr` (line 1501, profile 3) and the head sub-proof's `BCh` (lines 1859, 1874, 1897) also use the constant; which cells they bound was not traced.
6. **Cell width, NOT analysed.** Whether the committed cell of v, its limbs and the range check that covers it admit a 13-bit value without change was not traced. N6 itself only needs the clamp as a number.
7. **Format, prover and statement.** A parameter-file field or profile value for the clamps, its place in the statement bytes, the prover's matching tables, the forest accounting for one more table: none of this exists or is designed here.

Unchanged by the rule: N1, N2, N3, N4, N5, N9 formulas; the softmax table; kFD = 16; the number of committed limbs.

## 5. What the in-sample records say and do not say

The registered prediction (PREREG "Prediction") for the rule under the narrow layout is at or under 0.01 on all 16 layers; the largest is 0.00939 at layer 43; layers 31, 35 and 39 are predicted at 0.00631, 0.00627 and 0.00756 (`runs/describe.json`, `prediction`, `B`). Read it with these limits:

- It is a heuristic carried over from other layers, not a measurement. Layers 31, 35 and 39 have identical exponents in PR #178's two arms, so the paired arms contain no direct evidence about them. The one-bit value ratio used for them (1.7566) comes from layers 3, 15 and 27, where it is the cost of LOSING a bit (E_v from 8, 8 and 6 down to 7, 7 and 5), applied as the gain of ADDING a bit (E_v from 5 to 6) on other layers.
- The operation it predicts (q and k at 1,665, v at 4,095) has never been run. PR #178's C1665 arm lowered v to 1,665 as well.
- Layer 43 gains no value bit, loses a query bit, and is predicted 6% under the bar.
- It says nothing about the second half of the fidelity bar (max rel_y <= 0.05).

**B PASS is a prediction only; layer 23 is a known miss, as registered in step 5.** Step 5 requires reporting, not adjustment. Only the headroom computation for this finding was post hoc (Amendment A2). At PR #206's layer 23 the held-out value entry is 2,317 against an in-sample maximum of 1,772 at the same exponent: a ratio of 1.3076, more than the registered value margin 5/4. It fits under the rule only because layer 23 happens to have a headroom of 2.31. At layers 47 and 51 the rule's value headroom is 1.2631 and 1.2995: an overshoot of the size already seen once would be clamped there. See `RESULTS.md` section 5. A later run on PR #206's eight prompts cannot test this margin: committed numbers already imply the rule clamps nothing on them (`runs/implied-clamps.json`, `RESULTS.md` section 6).

## 6. The alternative: PKV (one value exponent per key-value head, 12-bit value cell)

Definition: for key-value head g in 0 .. 3, `E_v[g]` = the largest E with `m_v * mx_v[g] * 2^E <= 2,047`, where `mx_v[g]` is the in-sample maximum over that head's 256 channels; query head h reads group floor(h / 6), and its output is read at scale `2^-E_v[floor(h / 6)]`. q, k, sh and the clamps are as in the rule's layout.

- Arithmetic: with the value clamp at 2,047 every condition of section 3a holds (`layouts`, `narrow-1665`, value clamp 2,047, `all_ok` true, `superset_failures` 0). No condition of `shape()` sees a per-head exponent.
- What would change for admission: the o cells of the four groups of 1,536 columns would sit at four different scales, while the o_proj site has one rounding shift per layer (`cp_verify.cpp` line 1488). That needs a layer-side change of its own, which is not designed or listed here.
- **No exponent table can be given.** PR #178's committed records hold `mx_v` per layer and `v_maxw` per layer and prompt, not per key-value head. The alternative is defined; it is not computable from the in-sample evidence on main. A run that wanted it would have to record per-head maxima first.
- What the records do say about where the error sits: on layers 31 and 39 all four key-value groups have a median over 0.01, and on layer 35 three of four (`RESULTS.md` section 3). The error is not concentrated in one group.

## 7. Not established by this file

See `RESULTS.md` section 9. In one line: the rule's fidelity, its range transfer, the soundness of any of the listed changes, and the admission of Qwen's attention are all open.
