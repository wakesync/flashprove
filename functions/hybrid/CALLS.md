# The hybrid function's calls

Those of ../exact/CALLS.md, and these. model.py and the files *_model.py define them.

| call | reads | writes | |
|-|-|-|-|
| hybrid_add {site, parts} | stream; for each part P: Pweights, and Pin (bf16) or Pcells (a square's values, times Plift[0]) | * [site], out | The sum is the stream plus all products. P is "", routed_ (with choice), latent_, shared_ or scan_ (with scan_gain and scan_factor). |

## Experts
Experts lie as (expert, input, output), expert e on card e div (pool / cards). Lists and neurons lie as (token, pick, ...).

| call | reads | writes | |
|-|-|-|-|
| experts_rank | normed, sorter, bonus, live, scale | score_* [sigmoid], rank_* [rank], share_* [share], words, pick_words, picks, choice, share (lists) | Below. |
| experts_shared | normed, latent_in, latent_gain, shared_up, shared_gain | latent_* [latent], latent_out, shared_* [shared] | |
| experts_picked | in, picked_up, choice | * [picked] | The latent row through each pick's expert. |
| experts_gather | in_cells, picked_down, choice, share | * [gathered], out | The sum over picks of share x the down sum of the values. |

**experts_rank.** Seats fill the pool up to a multiple of 128, with the logit 0. A key is the score's value plus four pieces of bonus. With k ones in live[0:chosen], the k largest keys are chosen, the first on ties, and the edge is the least of them. A rank's sum is key - edge, or score - 1 on a spare seat. choice has the chosen in rising order, then pool - 1. picks has their one-hots, on (slot, span, pick, expert) with a lane for each position. A share's sum is scale[pick] x factor x the pick's score, in rows of 128 that end in zeros, and the list has the value's bf16 code.

- **rank,** for each token, in units of 2^SCORE_GRID: edge = the edge + 2^RANK_TOP, total = the live picks' scores + 2^LEAST. factor and under are the quotient and remainder of 2^-(SHARE_GRID + SCORE_GRID) by total, and over = total - under - 1. With Z the sum of 2^seat over the keys on the edge, last = 2^(the last of them that is chosen), lower = Z mod last, spare = last - lower - 1, higher = Z div (2 last).
- **pick,** for each token and pick: score; share, in units of 2^GRID; rise = choice - the one before - live (choice itself at pick 0); seat = choice x live.

**Cells.** *square* has the further part F2, mantissa = size x size, value = 2^-42 F2 x mantissa and boundary = 2^-20 E2 x edge; generic sums read its value. *sigmoid* has no edge; config.sigmoid_keys lists for each key its start and width in cells, a, b, E2 and E1's exponent: line = start + (n + 1) div 2, size = a + m and rate = b + m, with m = n less its last bit. *either* has the key 0, and n = 1 for a negative sum.

## State space
Heads lie as (group, member), and bc as (token, B or C, group, state). steps, curves, state, marks, floors and counts have a lane for each position, on (slot, span, head), (slot, span, head, edge, mark) or (slot, span, B or C, group); scan_format.fields lists their planes, and config.scan has the curves.

| call | reads | writes | |
|-|-|-|-|
| scan_in | normed, z, x, bc, step | z_* [gate], x_sums, bc_sums, step_sums [bare_sums] | |
| scan_steps | sums, bias, rate, layout | margin_distances [scan_margin], steps, curves, state, marks; lists key (m + 2^16 (e + 40)), query (2^19 u + 2^24 jump), down (k), high, low | Margins: t less its cell's start for each head, then the cell's end less t, then zeros. |
| scan_conv {x} | sums, taps, bias, layout, key | gate_* [scan_gate], * [scan_x], out | The last tap is the token's own. |
| scan_conv {bc} | sums, taps, bias, layout | gate_*, * [scan_whole], out (integers), floors, counts, floor | The unit is 2^(floor - 133). |
| scan_scan | x, bc, skip, key, query, down, floor, z_cells | y_distances [scan_sums], * [scan_gated], out | |
| scan_norm | as exact_norm | | On rows (token, group). |
| scan_divided | in, query, floor | out | Late: in over u and C's unit. |
| scan_states | x, bc, weights, key, query, floor | out | Late: on (token, group, state), the sum over members and keys of weight, window, 2^e, x and B. |
| scan_reach | weights, query | out | Late: for each key and head, the sum over queries of weight x window. |

Late arrays on heads lie as (slot, span, head, position). *whole* has the parts line, size and highest, and no E. Generic sums read y and the values of [scan_gate].
