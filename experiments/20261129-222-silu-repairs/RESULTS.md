# RESULTS: 20261129-222-silu-repairs (issue #222)

Computed, unreplicated. A desk note with exact integer and rational arithmetic. No model was run, no
weights were read, no proof was built, no token was measured. The run numbers below are in
`runs/run-1.json` unless another file is named (`runs/run-2.json` is byte-identical, SHA-256
`bdafccf5...b4e6`; `runs/table.md` is the 22-row table written by run 1).

Variance standard: the project asks for five runs. This experiment registered two runs of a
deterministic computation, compared by hash. That is an exception, registered in the PREREG; it does
not meet the standard and it is not a replication.

## Answer

1. **By the registered threshold the hypothesis holds.** 9 of the 22 registered candidates meet all
   three items for the MLP's own use of the operator: d0, d1, e1, e2, e3, e4, e5, e6, e7 (every
   branch and every excess candidate). Their worst error against the exact target over
   [2^15, 2^23) is 3 to 26 units of 2^-12 (threshold 32), every recomputed MLP ledger row and every
   new row is below 2^63 (worst 2^55.024, the down projection, unchanged), and the selector or
   excess witnesses are bound by the relations R1 and R2 (argument below, an exhaustive check on a
   toy format, 21 explicit cell assignments at the real format).
2. **The negative part: none of those 9 can be shared with the DeltaNet head's q path as the ledger
   stands.** With the same operator also used where `bounds.py` uses the SiLU image bound outside
   the MLP, the row `q: 362 Rc x - 2^36 q - r` is 2^68.505 to 2^68.507 at the class-edge bound and
   2^67.504 at the exact image bound, above 2^63 for all 9. It is the only shared-use row that
   fails; the gated-norm row `s w - 2^12 t - r` is 2^47.003 to 2^47.006 and stays below. So for a
   shared operator the issue's negative result holds: every candidate that removes the high-side
   clip error breaks a ledger row.
3. **No clip candidate removes the high-side error.** All 13 clip candidates (v1, a, the five b, the
   six c) fail item 1: the error at gw = 2^23 - 1 is 8,126,479 (widest table, c64) to 8,355,866
   (v1). A finer step or a midpoint index changes only the in-domain error. A wider table removes
   the error only up to its own edge; the widest one registered (c64, 32,768 rows, image 262,128)
   leaves the shared q row at 2^62.622, under 0.4 bits below the limit.
4. **For honest branch or excess outputs, B = 34 suffices for h.** Here B denotes the exponent
   in the signed class [-2^B, 2^B). At the independent cell edges the ledger gives B = 36;
   using the exact image of the selector gives B = 34 (derivation below). The down projection
   allows at most B = 36, two bits above the honest sizing bound. Its 2^62.098 row at B = 36
   assumes the class is enforced, which four unrestricted 12-bit keys do not do.

What this does and does not say: the threshold was registered on the MLP use, so item 1 above is the
registered verdict. Item 2 is a registered computation (the shared-use rows are in the PREREG) that
decides no threshold item. Both are reported with the same weight. Nothing here says that any
candidate passes the token bar.

## The exact target (`runs/run-1.json`, `target`)

T(gw) = RNE(gw / (1 + exp(-gw / 4096))) was decided for every integer |gw| < 2^20 by enclosures at
scale 2^192 (0 undecided), and beyond by the tail lemma, whose two conditions the script checked
(`tail_lemma.holds` true): T(g) = g and T(-g) = 0 for g >= 2^20. Inside the enumeration the same
already holds from g = 46,895 on (`T_is_identity_from`, `T_is_zero_from_minus`). The smallest value
is T(-5,295) = -1,141. T(32,768) = 32,757, T(-32,768) = -11.

The 4,096 pinned v1 rows equal the exact target at their grid points: 0 rows differ
(`pinned_v1_rows_differing_from_exact`; also unit test U3 in `unit_tests.json`).

## Ranked table (issue item 4)

Order: candidates that meet items 1 to 3 first, by worst error over the whole class, then by added
cells; then the clip candidates by their in-domain error. This order is the note's, fixed by those
columns. It is not a choice by measured tokens.

Columns: "in" is the worst |s - T| on [-2^15, 2^15), "high" on [2^15, 2^23), "low" below -2^15,
"all" over the whole class with the smallest |gw| that attains it, in units of 2^-12. "mean" is the
exact mean of s - T over the integers of [-2^15, 2^15) with equal weight (not over any measured
distribution). "s u" is the row `s u - 2^12 h - r` and "q" the shared row `q: 362 Rc x - 2^36 q - r`,
both as log2 of the exact sum at the class edges; the verdicts are exact integer comparisons.
"added" is per hidden unit on top of main's 1 function lookup, 3 range cells, 9 keys, 3 gate
columns, 7 relations (`statement_cost.base_per_hidden_unit`).

| rank | name | rows | index | outside | in | high | low | all (at gw) | mean | added per unit | s u | q (shared) | items 1-3 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| 1 | e4 | 32,768 | mid | branch(0) | 3 | 3 | 1 | 3 (5,294) | 0.2532 | 8 keys, 2 gates, 7 relations | 47.006 | 68.507 NO | yes |
| 2 | e7 | 8,192 | mid | excess | 9 | 9 | 1 | 9 (5,288) | 0.2560 | 4 keys, 1 gate, 3 relations | 47.006 | 68.507 NO | yes |
| 3 | e2 | 8,192 | mid | branch(0) | 9 | 9 | 1 | 9 (5,288) | 0.2560 | 8 keys, 2 gates, 7 relations | 47.006 | 68.507 NO | yes |
| 4 | e1 | 4,096 | mid | branch(0) | 11 | 11 | 11 | 11 (32,760) | 0.2568 | 8 keys, 2 gates, 7 relations | 47.003 | 68.505 NO | yes |
| 5 | e3 | 16,384 | mid | branch(0) | 11 | 11 | 11 | 11 (32,766) | 0.2535 | 8 keys, 2 gates, 7 relations | 47.003 | 68.505 NO | yes |
| 6 | d0 | 4,096 | floor | branch(0) | 17 | 11 | 11 | 17 (7,023) | -3.7439 | 8 keys, 2 gates, 7 relations | 47.003 | 68.505 NO | yes |
| 7 | d1 | 4,096 | floor | branch(-11) | 17 | 11 | 11 | 17 (7,023) | -3.7439 | 8 keys, 2 gates, 7 relations | 47.003 | 68.505 NO | yes |
| 8 | e6 | 4,096 | mid | excess | 9 | 18 | 11 | 18 (46,895) | 0.2546 | 4 keys, 1 gate, 3 relations | 47.003 | 68.505 NO | yes |
| 9 | e5 | 4,096 | floor | excess | 17 | 26 | 11 | 26 (46,895) | -3.7439 | 4 keys, 1 gate, 3 relations | 47.003 | 68.505 NO | yes |
| 10 | b12 | 65,536 | exact key | clip | 0 | 8,355,851 | 11 | 8,355,851 | 0.0000 | see note | 38.169 | 60.271 yes | no (item 1) |
| 11 | b10m | 16,384 | mid | clip | 3 | 8,355,854 | 11 | 8,355,854 | 0.2530 | see note | 38.169 | 60.271 yes | no (item 1) |
| 12 | b10f | 16,384 | floor | clip | 4 | 8,355,854 | 11 | 8,355,854 | -0.7467 | see note | 38.169 | 60.271 yes | no (item 1) |
| 13 | b9m | 8,192 | mid | clip | 7 | 8,355,858 | 11 | 8,355,858 | 0.2547 | see note | 38.169 | 60.271 yes | no (item 1) |
| 14 | b9f | 8,192 | floor | clip | 8 | 8,355,858 | 11 | 8,355,858 | -1.7447 | see note | 38.169 | 60.271 yes | no (item 1) |
| 15 | c16m, c32m, c64m | 8,192 / 16,384 / 32,768 | mid | clip | 9 | 8,323,087 / 8,257,551 / 8,126,479 | 1 | same as high | 0.2560 | see note | 39.087 / 40.044 / 41.022 | 60.936 / 61.735 / 62.622 yes | no (item 1) |
| 16 | a | 4,096 | mid | clip | 15 | 8,355,866 | 11 | 8,355,866 | 0.2541 | see note | 38.169 | 60.271 yes | no (item 1) |
| 17= | v1 (baseline) | 4,096 | floor | clip | 17 | 8,355,866 | 11 | 8,355,866 | -3.7439 | see note | 38.169 | 60.271 yes | no (item 1) |
| 17= | c16f, c32f, c64f | 8,192 / 16,384 / 32,768 | floor | clip | 17 | as c16m / c32m / c64m | 1 | same as high | -3.7439 | see note | as the m rows | as the m rows | no (item 1) |

Note on the clip rows' cost: the statement on main does not clip, its lookup rejects a key outside
the table. Carried as it is on main a clip candidate adds nothing per unit and an honest key outside
the table has no proof. Carried with the clip it needs the same new cells as the excess form (4
keys, 1 gate, 3 relations).

Readings of the table, each from `candidates[*].windows` and `means`:
- v1 inside its domain: worst 17 (at gw = 7,023, error -17), signed range -17 to +2, mean
  -245361/65536 = -3.7439, and -122739/16384 = -7.4913 on [0, 2^15). These are exact and agree
  with the issue's float64 orientation figures.
- The midpoint index alone (a) has worst 9 on its own table range and mean 16655/65536 = 0.2541,
  but its table range is [-32,776, 32,759], so the keys 32,760 to 32,767 are clipped and the worst
  on [-2^15, 2^15) is 15.
- Low side: the clip of a 2^15 table leaves 11 units (s = -11 where T = 0, from gw = -46,895 down);
  branch(0) leaves 11 just below the range (s = 0 where T = -11); a 2^16 table leaves 1.
- High side: the identity s = gw is within 11 units of T on [2^15, 2^23) (worst at gw = 32,768).
  The excess form with the pinned rows is gw - 26 from 46,895 on (the last row is 32,741 at key
  32,767).
- At the largest |gw| in the committed range files of the integer MLP runs (236,631, layer 62,
  path FM, prompt p11-chat-long, `honest_gw_files`; no recorded entry reaches 2^18): v1 is off by
  -203,890, c64 by -7, d0 by 0, e5 by -26 (`at_largest_honest_gw`). Those files record magnitudes
  only, so the sign is not known; at -236,631 the errors are -11, 0, 0, -11.

Statement cost for the whole M3a-MLP statement (`statement_cost`, counted through `count_m3.py`
imported unchanged, nothing built): at T = 16 every variant, main's included, has log length 23 and
does not fit 2^22. The largest T that fits 2^22 is 15 on main, 11 with the excess form, 9 with the
branch; an exact 23-bit class on h takes one more T from each (14, 10, 8). Laid columns at T = 16:
4,423,680 on main, 5,816,320 excess, 7,208,960 branch.

## Ledger rows (issue item 2)

MLP use, per candidate (`ledger.mlp_use`): `SiLU key` 2^23.02 to 2^23.13; `s u - 2^12 h - r` from
2^38.169 (v1) to 2^47.003 (branch and excess on a 2^15 table) or 2^47.006 (2^16 table); the down
projection 2^55.024 for every candidate, since it reads h and not s; the r1 control row wraps for
every candidate, as it must (2^64.09 for v1, 2^65.09 to 2^67.09 for the c tables, 2^73.09 for
branch and excess). New rows: R1 2^25.33 to 2^25.35; R2 2^42.0 for a 2^15 table, up to 2^45.0 for
c64; the bit class 2^12.0 (branch only); R5 2^16.0 to 2^19.0 for clip and 2^25.0 for branch and
excess. All below 2^63.

The branch and excess verdicts use the class-edge bound S_edge (16,809,956 to 16,842,749, about
2^24.003: every cell of R5 at the edge of its class, nothing implied). The exact image is 8,388,581
to 8,388,607 (`image_bound_exact`).

Shared use (`ledger.shared_use`), for d0 at S_edge: q/k norm S5 and S6 2^55.017, k 2^60.003,
**q 2^68.505 (fails)**, the three recurrence rows 2^54.033, 2^36.587, 2^53.000, gated norm
2^47.003. With the implied bound instead of the class edge (`ledger_at_exact_image_descriptive`,
registered in Amendment 3 before it was computed, descriptive): S5 and S6 2^53.044, k 2^59.000,
**q 2^67.504 (fails)**, gated norm 2^46.001. The implied bound moves the q row by one bit and does
not change the verdict. For the clip candidates the q row is 2^60.271 (2^15 tables), 2^60.936,
2^61.735, 2^62.622 (c16, c32, c64) and no shared row fails.

**Sizing h.** `ledger.h.bits_needed_for_every_floor_s_u` uses `S_edge_used_in_ledger`, not
`image_bound_exact`: B is 26 for v1 and the b tables, 27, 28, 29 for c16, c32, c64, and 36 for
branch and excess. These widths cover independent cell edges. For honest branch or excess h,
R1, R2 and R5 force the registered s. The largest `candidates[*].image_bound_exact` among those
nine candidates is 8,388,607 in `runs/run-1.json`; `ledger.py` gives |u| <= RNG = 2^23 - 1.
Thus for either sign of the product,

    |floor(s u / 2^12)| <= ceil((2^23 - 1)^2 / 2^12) = 2^34 - 4095 < 2^34.

B = 34 therefore suffices for completeness, two bits below the down projection's limit of B = 36.
This does not replace S_edge in the no-wrap check: the `s u - 2^12 h - r` row still sums its terms
at S_edge and the chosen h edge. With the exact 23-bit class (two 12-bit keys in place of the
range cell), d0's s u row is 2^47.003 and its down projection 2^55.024. An h outside that class
has no proof there; its frequency was not measured.

**Enforcing B = 36.** `ledger.py:h_rows` uses the requested edge 2^36 in the s u and down rows,
then sums four free 12-bit limbs in its `h class` row (`rows_h_exact_23_and_needed`). Those limbs
let h + 2^36 range over [0, 2^48), not [0, 2^37). The recorded 2^48.001 is the term sum of that
four-limb row, not evidence that it enforces B = 36. Without a high-limb restriction the down
projection's 2^62.098 bound does not apply.

Use three 12-bit keys k0, k1, k2 and two more 12-bit keys b, c for the high bit and its
complement, as in the weight-cell class in `research/operators/qwen_m3/bounds.py`. The two
class rows below are derived here, not output by the runs:

- `1 - b - c = 0`: the absolute term sum at the key edges is at most 1 + 2(4095) = 8191.
  The keys are nonnegative, so b is 0 or 1 and c = 1 - b.
- `h + 2^36 - k0 - 2^12 k1 - 2^24 k2 - 2^36 b = 0`: the low three limbs cover [0, 2^36)
  and b selects the lower or upper half. This represents exactly h in [-2^36, 2^36).
  On these representatives the absolute term sum is at most 2^36 + 2^36 + (2^37 - 1) < 2^38.

With that exact edge, d0's s u row is 2^48.586 and the down projection is 2^62.098, both below
2^63. This lowering needs five keys per unit versus two at B = 23; its layout cost was not counted.

## The selector (issue item 1 d, threshold item 3)

Cells and relations are the lowering of PREREG Amendment 1. Write g = gw + off, cmin = -H,
cmax = H - 1, c = w (idx - N/2) + r, so cmin <= c <= cmax by the classes of idx and r, and p, n are
non-negative by their key classes.

Excess and clip form, R2: (cmax - c) p + (c - cmin) n = 0. Both products are non-negative, so both
are zero. If cmin < c < cmax then p = n = 0 and R1 gives c = g. If c = cmax then n = 0 (its factor
c - cmin is 2H - 1 > 0) and R1 gives p = g - cmax >= 0. If c = cmin then p = 0 and
n = cmin - g >= 0. For a given g exactly one of these
is possible, so c = min(max(g, cmin), cmax), p = max(g - cmax, 0), n = max(cmin - g, 0): one
assignment (idx and r follow from c, the limbs from p and n). R5 then gives the registered s.

Branch form, R2: (cmax - c + 1 - bh) p + (c - cmin + 1 - bl) n = 0, with bh inside p and bl inside
n. Again both products are zero. If bh = 1 then p >= 1, so cmax - c = 0; the second factor is then
at least 2H - 1 > 0, so n = 0 and bl = 0, and R1 gives g = cmax + p > cmax. If bh = 0 the first
factor is at least 1, so p = 0; then bl = 1 forces c = cmin and g = cmin - n < cmin, and bl = 0
forces n = 0 and g = c. So bh = 1 exactly when g > cmax, bl = 1 exactly when g < cmin, one
assignment for each gw, and R5 gives s = gw above the range, C below it, the table row inside.

What this rests on: the argument above is this lane's, written by hand, read over the integers
(each relation's sum at the class edges is below 2^63, the rows R1, R2, R5 above). It is checked by
an exhaustive search over every witness of a toy format (unit test U6, `unit_tests.json`: 3,918,186
assignments, 8 toy candidates, in the full variant 0 gw with any accepted s other than the
registered one) and by 21 explicit cell assignments each for d0 and e5 at the real format
(`relation_cases`: 9 honest accepted with the registered s, 12 hostile refused, each with the check
that refuses it). It is not machine-checked at the real format and has not been reviewed.

If the selector is not bound, as accepted sets (`unbound`, computed from the definitions at 7 probe
keys for d0, d1, e1, e5; a statement about the relation, no program):
- R2 without its two bit terms (the excess form's R2 under the branch's R5): above the range the
  relation accepts both the excess value and the branch value, {gw - 26, gw} for d0 and d1,
  {gw - 18, gw} for e1; below it {-11, 0} for d0 and e1; inside the range one value. Largest
  deviation 26.
- R2 removed: s is free over about 2^24. For d0 at gw = 0 the accepted s run from -7 to
  16,777,253; at gw = 2^23 - 1 from 8,387,451 to 16,809,994. For e5 the largest deviation is
  16,777,215.
- The plain multiplexer of the issue (s chosen among table row, gw and C by a selector no relation
  ties to gw): at gw = 2^23 - 1 it also accepts s = 0, and at gw = -(2^23 - 1) it also accepts
  s = -8,388,607, a deviation of 8,388,607 each; at gw = -32,768 (honest -11) it also accepts
  -32,768 and 0.

## Which single CPU measurement would test each candidate

One measurement means one path in the harness of `experiments/20261114-201-mlp-stage` (abliterated
layers 31 to 63 from the layer-30 reference state, the 10 frozen prompts, KL and top-1 against the
float64 reference), with `mlp_int`'s SiLU replaced by the candidate's integer function, read
against that experiment's M31 (table, KL median 1.466e-3) and M31-S (exact SiLU, 1.83e-6). None of
these was run here.
- e5: the pinned rows, floor index, clip replaced by the excess. It changes only the outside
  behaviour, so it separates the clip from the step, which that experiment did not.
- a: the midpoint index with the clip kept. It tests whether the in-domain bias (-3.74 to +0.25)
  matters by itself.
- b10m (or b12): a finer step with the clip kept. It tests the step alone.
- c64m: a wider table with no new cells in the recorded range (largest recorded |gw| 236,631 is
  inside it). It tests clip removal for the recorded keys and is the only repair here that keeps
  every shared row.
- e6, e7, e1, e2, e4: the combinations, in rising table size; e7 is the cheapest with worst error 9.
- For any branch or excess candidate, in the same run: the count of |h| at or above 2^23, which
  decides whether the 23-bit h class is enough or a wider one is needed.

## What is NOT established

- No token measurement. No claim that any candidate passes the token bar, or is better than v1 on
  tokens, or that the order of the ranked table is the order by tokens.
- No proof built, no prover, verifier or `bounds.py` change. The statement cost is counted from the
  lowering written in the PREREG; the lowering is not implemented.
- The selector binding at the real format rests on a hand argument, a toy-format exhaustive check
  and 42 explicit assignments. It is not a soundness proof of a built statement.
- Whether the q path can be given its own bounded operator (for example keeping v1 there) while
  the MLP uses a repaired one. The note shows only that the SAME operator in both places breaks
  the q row. A split has its own cost and was not counted.
- How often honest |h| reaches 2^23 under any candidate; whether a per-layer input scale would do
  better (the alternative the issue names for the negative case).
- Anything about the m class. Anything about gw at or beyond 2^23 (outside the range-checked class).
- Not replicated: one lane, one calculation, run twice.

## Deviations from the registered plan

1. Unit tests ran three times. Run 1 failed on a condition the lane's test code had added (a text
   search that matched the softplus row), run 2 failed because the fix and the rerun were sent
   together and the rerun used the old file. Both outputs are committed unchanged
   (`unit_tests.run1-failed.json`, `unit_tests.run2-failed.json`); the registered comparisons had 0
   mismatches in all three. Amendments 2 and 3 record this.
2. Amendment 2's header says 02:42Z; its commit is 7b7b7d9 at 02:40:39Z. Recorded in Amendment 3.
3. **Amendment 3's header says 2026-11-29T03:00Z, which is later than the run it says it
   precedes.** The real order, from `git log` (committer times) and the push record: Amendment 3
   committed in 9322248 at 02:55:58Z and pushed at 02:56:19Z; registered run 1 started at about
   02:56:34Z and run 2 ended at about 02:57:14Z; both committed in 6e25a70 at 02:58:47Z. So the
   amendment was committed and pushed before the run started, and the header time was written ahead
   of the clock, as in item 2. The run times are from the lane's file times (run-1.json written
   02:56:47Z, 12.88 s elapsed per `runs/run-1.time`); they are not in a committed file, the commit
   order is. The committed header is not edited. An uncommitted edit of that header to 02:56Z was
   found in the working tree after the interruption below and was discarded. A dated note is
   appended to the PREREG.
4. The lane was interrupted at about 03:09Z by a restart of the host service that runs lanes, after
   the registered runs were committed and pushed. This file, ENV.json, README.md and the results
   row were written by a continuation of the same lane from the committed run files. Nothing was
   rerun.
5. Hostile cases: the PREREG lists the boundary pair at -2^15 - 1 / -2^15 under each selector
   value. The real-format list has the selector lie at -2^15 - 1 (first key below, bit flipped) but
   not the one at -2^15 (first key inside, selector claiming below). That case is covered only by
   the argument and by U6 on the toy format.
6. Statement cost: the rows of the public table are listed per candidate and are not in the
   layout count. Only the two-key, B = 23 h class was counted. The corrected B = 36 class needs
   five keys per unit (three limbs, a bit and its complement); it is not in the count. Added
   relations are counted at 3 terms each.
7. The unbound-selector sets were computed for d0, d1, e1 and e5 at 7 probe keys, not for every
   candidate and key. The real-format cases cover d0 and e5 (as Amendment 1 registered).
8. Two runs, not five (registered exception, see the top).

## Raw data

- `runs/run-1.json`, `runs/run-2.json` (identical), `runs/table.md`, `runs/run-1.time`,
  `runs/run-2.time`.
- `unit_tests.json` (run 3, all pass), `unit_tests.run1-failed.json`, `unit_tests.run2-failed.json`.
- `debug/toy.json`: the driver's toy-mode output (class 2^10, synthetic target), used for debugging
  before the registered run. It holds no SiLU value.
- Code: `silu_core.py`, `ledger.py`, `relation.py`, `unit_tests.py`, `compute.py`. How to rerun:
  `README.md`.
