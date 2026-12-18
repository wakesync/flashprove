# The exact function's calls

model.py defines them, and format.py has the numbers. Arrays lie as (token, feature), in the sizes of the public bounds. RN is a store's value. A site's codes are two raw buffers, the roles Xcells and Xdistances, written X* here; sums have only distances. A site's name is in brackets.

**A normed input** isn't rounded or stored. It is x r gain, from the roles "in" and "gain" (bf16) and "factor" (a list: r = m 2^(NORM_GRID + e), as m + 65536 e, with m of exactly NORM_BITS bits).

## The pass
| call | reads | writes | |
|-|-|-|-|
| exact_norm | in, numbers | factor, words | width is the sum of numbers[0:4], and T that of numbers[4:8] and all x^2. r is the largest with r^2 T <= width. |
| exact_qkv | normed, q, k, v | q_sums, k_sums [bare_sums], v_* [value], v_out | |
| exact_turn | sums, turn, layout | out, or * [turned] | turn lies as (position, 64 pairs, cos or sin, 2 pieces to be added). Neighbours a, b give a cos - b sin and a sin + b cos. |
| exact_attend | q, k, v, sources, layout, last | score_* [score], words, * [mixed], out, picks | picks lists each head's source. Scores lie as (slot, tile, query, head, key). Their sum is reference - q.k / 8, or -q.k / 8 if the key is masked. The reference is the least multiple of 8 that leaves no seen key's sum negative. With T the total of the values P, the factor is 1 / T rounded down to 2^MEAN_GRID, and o's sum is the factor times the sum of P v. |
| exact_add | stream, in, weights; routed_in, routed_weights, choice | * [stream, or with a choice long_stream], out | The sum is the stream plus the products. |
| exact_route | normed, router, dense | gap_distances, words, choice, share (lists) | The first largest logit wins. The gaps below it are a margin site, with zeros up to a multiple of 128. With t that logit plus dense[0] 2^LIFT, the share is the bf16 code of the last pair in config.sigmoid whose first number is at most 2^20 t, or 0. |
| exact_neurons | normed, gate, up; routed_gate, routed_up, choice, share | gate_* [gate], up_sums [bare_sums], * [neuron], out; the same with routed_ ahead | A neuron's sum is its gate's value times its up sum. Both routed sums include the share. |

A turn whose pieces don't add up to a float32 number takes longer. Expert e lies on card e div (experts / cards). layout and last are as in functions/ends/layout.py, and may be absent.

## Row words
- **norm,** for each token. mantissa = m - 2^13, spare = 2^14 - 1 - m, step = 2^e, costep = 2^(223 - e), factor = m step, low = factor^2, high = (factor + step)^2, total = 2^266 T, under = 2^562 width - low total, over = high total - 2^562 width - 1.
- **query,** for each token and head. factor and under are the quotient and remainder of 2^193 by 2^155 T, and over = 2^155 T - under - 1. The word reference is the reference / 8 + 2^260. others is one less than the number of keys whose code's key is under 8.
- **route,** for each token, in units of 2^NORMED_GRID: best = the best logit + 2^LIFT, under = t - its step's least, over = the next step's least - t, less one unit. The ends are -2^LIFT and 2^(LIFT + 1). first = 2^choice, bit i of ties says that gap choice + 1 + i is 0, sigmoid is the share in units of 2^GRID, the word share is that times the norm's word factor, and step = 2^(the number of pairs in config.sigmoid up to t).

## The proof
| call | args | reads | writes | |
|-|-|-|-|-|
| exact_lay | sites, slots | 0*, 1*, ... | table, bits | A slot has each site's fields in turn, and rows are rounded up to 4. A copy's second entries are a table of their own. bits are the rows that a binary root takes of one store; the argument parities lists them. |
| exact_restore | sites, slots | bits | table or 0cells | Makes either again. The scores' cells come from their table or its copy. |
| exact_squares | words, sites: [{site, entries, row}] | 0distances, ... | table; 0grids, ... (blocks.cu) | Each block's sum of phi (1 - phi), site after site, then zeros. A block is 128 neighbouring entries of 32 neighbouring rows, and blocks are numbered as they begin. A copy has rows of 128, and its last block may be short. |
| exact_draw | site, entries, run | places (a list), in_* | *, second_* | Gathers runs of so many entries. The second entry's sum is phi. Sums have no second. |
| exact_part | site, part | * | out | Residues modulo the stage's prime. |
| exact_words | words, first, count | table | out | The same for each row's number in these words. |
| exact_fold | sites, J1, A, J2, slots | 0*, ...; ROLE_weights | ROLE_fold | As the instruction lanefolds, modulo the prime. A ROLE is a site's number and a part, as 0edge. |

Parts, at their true sizes: psi (phi - 1/2), distance, D, B, B1 and B2, of the distances; E, E1, E2, edge, line, size, rate, mantissa (size rate), value, highest and masked, of the cells; and sum, of both.

The entrywise products are psi^2 (weighed only by block), distance x B, B1 x B2, edge x E and size x E (mostly in one sum-check), and E1 x E2. A gate has mantissa for size, and also size x rate and value x the up sum's distance. A norm has x^2. Generic sums read the scores' value, the distance of sums, and the routed gates' sum.
