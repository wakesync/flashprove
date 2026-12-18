# The far function's calls

model.py defines them, and format.py has the numbers. All other calls are those of ../exact and tokens.py. A slot is a chunk, and tokens.parts gives each slot's request and its place there. Arrays lie on the tokens' cards as (token, head or source, 128), unless said otherwise. A *row* is a token with a head. picks lists each head's source. A row *sees* its source's keys as in FUNCTION.md, section 1, by the layer's word far (bf16; entry 0).

A table has *runs* of 32 lanes, and args["abreast"] runs in a place: plane i of run s is word (s div abreast) x R + (s mod abreast) x width + i, with R = abreast x width rounded up to 4, and zeros in the spare words.
- By entry: run 4 x vector + j has coordinate 32 j + l in lane l.
- By row: run s x heads + head has token 32 s + l in lane l. Keys have sources for heads.

A field of n planes is an unsigned number, lowest bit first. A one-hot has no plane for its state 0.

The buffer sources holds the layer's word heard. picks has 2^16 for a head whose row of it is 0. Such a head is *dead*: it has no pairs.

A call that *refuses* a row marks its chunk and goes on safely, and the proof is dropped at the end. The CPU prover stops.

## The pass
**far_attend** reads q, k, v, sources and far. It writes words (factor, above = factor - 2^24, under, over), cells and distances [far_mixed], out and picks as exact_attend does, and tops, a list with r + 2^16 for each row. FUNCTION.md has r, P and the factor. A dead row has r = 0, T = 1 and o = 0. It refuses a row whose factor reaches 2^32. It must be safe for rows out of reach, whose outputs don't matter.

A bf16 number has the exponent bits X, M = 128 + its seven mantissa bits, h = (M - 128) div 16 and a sign, which is 0 for a zero. For each source and request, n is the largest X - 126 among its keys' entries, but at least -99. An entry's *rank* is X - 113 + n for q (its source's n, or 0 if dead) and X - 99 - n for k. An entry with rank <= 0 is *tiny*: all its rounded products are 0. Its *scale* is 4^max(rank - 12, 0) for q and 4^max(rank - 18, 0) for k, and its *top* is (h + 9)^2. A vector's *square* is its sum of scale x top.

**far_reach** {abreast: {rows, keys}} reads q, k, tops, sources and far. It refuses a row if a field has no room for its number. The tables are held.

| writes | | |
|-|-|-|
| rows | by row | plus (7), minus (7): max(r, 0), max(-r, 0). left (7): 126 - abs r. square (45). room (62): 2^48 left^2 - longest x square, with longest 0 if dead |
| keys | by row | lift (8): n + 99. longest (34): the largest square of the source's keys in the request. room (34): longest less the key's own |
| copies | run head x sources + source, abreast = sources | on (1): the word sources, in all lanes. far (1): the word far |
| q_lifts, k_lifts | lists by row | n + 99 |

**far_codes** {side: q or k, abreast} comes just before the stage. It reads in, carries (tokens.py) and lifts. It writes mantissa (int 2: M with its sign), power (int 1: 2^max(p - 1, 1)) and bits, by entry with width 20, which are held. It refuses an entry with X = 0 that isn't tiny.

| bits | |
|-|-|
| 0 to 3, 4 to 6, 7 | low = M mod 16, h, the sign |
| 8 to 10 | p: the sign if X = 0, else 2 + (X - 1) mod 4 + 4 x the carry |
| 11 to 18 | the rank's size (at most 27 if rank > 0) |
| 19 | 1 if rank > 0 |

The *lifted* numbers are q' = +-M 2^(rank - 21) and k' = +-M 2^(rank - 35), and 0 if tiny. They have the rounded products of q and k.

**In the stage,** two calls read cells, distances, words and picks. Let total be T in units of 2^-179 (0 if dead) and mix the sum of P v in units of 2^-312, that is o's sum divided by the factor.
- **far_sums** {part: total, mix or fold} (late) writes out, the residues of their true sizes, by row or by entry. Part fold reads c (shared, 128 residues), and writes the sum of c x mix by row. Only checks use part mix.
- **far_values** comes after the stage. It reads v and c (shared, 128 integers under 2^126), and writes table: for each token and source 16 u32, the lowest first, of 2^400 + the sum of c x v x 2^133. It is hashed with the next layer's held tables.
- **far_fold** {g} also reads a, c0 and c, and writes out as plan/chain/CHAIN.md's write_fold says.

## The run
plan/chain/CHAIN.md has the buffers. Here tokens are numbered card after card, as they lie, and band or block i is the tokens from g i on. Head i is seat i div cards on card i mod cards. The config has g, pushes (labels, classes, lift), offset, mid, curve and the private live. A lot's calls have the args key (near or far), bands and blocks: its tiles in order, -1 where there is none. A tile has pairs if its unit's head is live and, where band and block lie in different chunks, far is 1. Then it has all g x g, with class 1 where band = block and the key is later than the row. FUNCTION.md, section 3, has the labels. store, cells and rings are raw, and stand for what the prover keeps.

| call | reads | writes | |
|-|-|-|-|
| far_heads {abreast: {q, k, rows}} | q_bits, k_bits, rows, copies | q, k (raw bf16 [seat][token][128]), tops ([seat][token]), picks ([seat]), far (1) | By head. Lifted numbers; k has the card's sources in order of first use, then zeros, and picks counts in that order. tops is r + 2^16. |
| far_hold {layer, g} | these five | store | With several runs, each has its own store, cells and rings. layer then counts from the run's first, and the args first and layers give its range. Its unit seat x layers + layer has the number seat x (all layers) + first + layer in live. |
| far_u | store, limbs | out | u[k] adds limbs[k][m][y div 256] x curve[y mod 256] over the pairs of class 0 with y < 168 x 256. A label off its table is refused, here or later in the run. |
| far_take | store, states | cells | |
| far_push {m, i} | store, z, undo; in toys also factor | cells, rings, out | |
| far_e | store, t | out | It also serves *helper* tiles, whose block comes later in the band's strip. All their pairs have class 0, and their labels may lie off the tables. |

## The held stages
**far_lay** {side, abreast} reads bits. It writes scale (int 4), top (int 2), looks (raw, a u16 an entry: bits 0 to 7 of the code, and from bit 8 the rank, 0 if tiny) and table, by entry with 75 planes: high (one-hot of bits 4 to 7; 15), low (one-hot; 15), both (low if the sign is 1, else 0; 4), power (one-hot of p; 6), rank (one-hot, state 0 if tiny; 27), slack (the rank's size if tiny, else 0; 8).

**The link.** A chunk has some strips of L positions. on_strip is shared, on (card, slot, strip). Outputs are field, "each". Only entries with rank > 0 count, each with its sign.

| call | reads | writes |
|-|-|-|
| far_rows | looks (q's), picks, on_head (heads), on_strip, coarse, fine (L each) | out = X [slot, strip, source, 128, 27, 128]. An entry of a live row at position i of its strip adds w fine[i] at (its source, coordinate, rank - 1, M - 128), and if rank >= 8, w coarse[i] at rank - 8, with w = on_head x on_strip. |
| far_keys | looks (k's), on_key (L), on_strip, copies | K, of that shape: an entry adds on_key[i] at (rank - 1, M - 128). W[s] adds up on_strip[s'] K[s'] over the strips s' <= s of its chunk, and if far is 1 over those of the request's earlier chunks. out[.., a, A] = the sum over b, B of W[.., b, B] x near((128 + A)(128 + B) 2^(a + b - 42)). That is 0 for a + b < 26 and exact from 42 on. |
| far_look {side, part} | looks and weights | out, a number an entry. Part high: +-high[h] (8 weights). low: low[M mod 16] (16). mantissa: their product. rank: for k, rank[rank - 1] (27), 0 if tiny; for q, fine[i] rank[rank - 1] + coarse[i] rank[rank - 8], the latter if rank >= 8. |

The term is the sum of X x out. One sum-check runs over all of X's axes, one over (b, B), and then entrywise ones on rank x mantissa and on high x low.

## The total program
FUNCTION.md, section 5. The config has total = true, 66 pushes (with back, which earlier push phi serves). Scores and r are long integers.
- **far_attend**: words are factor (2), above (2), under, over and margin (6 each), with margin = 256 T + revived - 1 - 2^-179 in units of 2^-179. tops has 9 entries a row: R = r + 2^257, low word first. It refuses nothing.
- **far_reach** reads tops, sources and far, and writes rows (by row, 258 planes: R) and copies.
- **far_codes** reads in and carries, and writes mantissa (int 2, 0 for a zero), power (int 2: 2^(p - 1), 0 for a zero) and bits of width 19: low (4), h (3), the sign, p (4), rank div 4 (7). A zero has all bits 0. A subnormal number is shifted up until M >= 128. p = rank - 4 x the level of the store's cell, which is (X - 1) div 4 less the carry, or 0 if X = 0.
- **far_lay** writes looks (a u32 an entry: M - 128, the sign at bit 7, the rank from bit 8; 0 for a zero) and table with 112 planes: high (17 states: 0 for a zero, else 1 + h + 8 x the sign; 16), low (15), both (4), power (12), rank (one-hot of rank div 4; 65).
- **far_sums** has part revived, in units of 2^-179. In **far_fold** c0 has a second entry, for revived. **far_u** has limbs for 176 pieces.
- **far_heads** writes the true q and k, and tops with 9 entries a row.
- **far_rows** reads coarse on (65, L): an entry adds w coarse[l][i] at rank - 4 l for all l <= rank div 4, and w fine[i] at rank + 7. out has 272 ranks, and K has 264, both counted from 0. out of **far_keys** has 272.
- **far_look**: high and low as before, 0 for a zero. With up (68 or 66 weights, on a div 4) and down (4): part rank is the entry's whole weight, as far_rows adds it, under up[a div 4] x down[a mod 4]. Part above is above[rank div 4], part below is below[rank mod 4], and part stepped is stepped[i][rank div 4] (weights on (L, 66)).
- **far_tally** {side} reads looks, on_chunk ("each", by head and the first two parts of a coordinate's number) and on_lane (32). out (field, "each") on (token, 66) adds on_chunk x on_lane over the token's entries with that rank div 4, zeros at 0.
