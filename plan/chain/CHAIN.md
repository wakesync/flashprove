# Using the chain

spec/LONG.md says what the chain proves, and tests/long/chain.py is a whole example.

    from plan.chain import Function, Push, Region, Run

This Function is that of README.md with exact rules and binary roots. Its option chain={...} changes chain.Settings.

## A layer

    Region(F, name, held, g, tokens, heads, features, v, v_unit)

- held: the tables that fix its pairs and labels.
- tokens, heads, features: tuples of axes. The tokens' sizes are powers of two, and the first is F.card. Band and block i are the g tokens from g i on. Head i belongs to card i mod cards, as seat i div cards.
- v: a tensor on (tokens, heads, features), whose entries are multiples of v_unit.
- copied: held tables that each card has. The audit wants a rule that makes them equal.
- If v's table isn't held, name it in others=[...]. After the layer's stage, hash a table of the sums of c v / v_unit, rule that it is right with carry.Residues(features, r.carried.c), and set r.keys to it, on (tokens, heads).

| | |
|-|-|
| r.total(unit, bits), r.mix(unit, bits) | The implicit sums on (tokens, heads) and (tokens, heads, features). unit is a weight's, and bits bounds the integers. Like a stored "late" tensor, each needs a step .make that writes its .array. mix may have a step .fold(c, out), which writes the sum of c x mix by row; then its array isn't needed. All rules on a layer's sums are batched in within one stage. |
| r.write_fold(a, c0, c, out) | Supplied. a: shared field (head, band); c0 (1) and c (features): shared field. Read all as integers. out: int (m, 24 words), 5 digits, "each": the sum over this card's rows of a x (c0 total + sum c mix), with total and mix counted in their units, as the sum of word w x 2^(32 w). Only the last word may be negative. |

## The run

    Run(F, hi, lo, pushes, groups, layers=None, second=None)

- hi and lo: integers. A weight is hi[x div len(lo)] lo[x mod len(lo)] units.
- Push(X, lift, D, classes, phi, back): X is a multiple of 64 x the cards, or a list of such, one a class. phi lists the values on this push's table of the phi of the push that is "back" before it.
- A group is (key, bands, blocks, pages, seats): the tiles' bands and blocks, the pages of a lot, and the seats whose first trees are in memory together. Its tiles are filled up to whole pages of page / g tiles. run.band_of, .block_of and .exists list all tiles, and a lot has .first (its first page) and .pages.
- A second curve: r.other(unit, bits) is a further sum on rows, and Run(..., second=(hi, lo)) its curve, on the pieces behind the first's. c0 then has two entries, for total and other. write_u is called three times a lot, with limbs on all pieces.
- Unit seat x layers + layer. Buffers of cells lie as (unit, k, page, place) and have the hint "units" with their group's key; the config's "live" is the function's.
- run.prove(*tables) takes steps 1 to 7. It returns two tables, which must close later, as must the held ones.

Settings for the prover's memory: again = (n, n') lets the last lots' u and e wait on the host (or, with parks = False, be made anew), and lends makes Y twice so that e can stay.

A subclass supplies these steps.

| | |
|-|-|
| write_u(lot, limbs, out) | limbs: shared field (3, g, J). out: int (unit, 3, page, place). |
| take(lot, states) | states: g127 (unit, page, place). It comes for all lots in turn, after the last one's trees, or with takes_at_once = True after each lot's own. |
| push(m, i, factor, out) | Applies the factors of the round before and writes this card's sums to out: g127, "each", class after class. factor is that round's whole table, shared, or None. A call may read run.z (m, push, 2) and run.undo (m, J) in its place; run.states lists the lots' states. |
| write_e(lot, t, out) | t: shared field (m, push, 2: t and t', 2 halves). out: int (unit, 2, page, place). |
| link(on_unit, on_half, on_page, on_place) | Takes the term on e with these weights, modulo p. on_unit is "each". run.e lists the lots' e, and run.fold_e adds them up over cards, units and halves. |
| write_W(r, terms, out) | Optional: out is field (seat, token), "each", the residues of r.W = c0 + sum c v / v_unit. |
