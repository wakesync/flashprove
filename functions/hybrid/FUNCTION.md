# bfloat16 with further kinds of blocks

../exact/FUNCTION.md holds for norms, attention, gated neurons, entries and ends. A layer has one or two mixers and up to two second halves, as the setting kinds says: middle = RN(x + the mixers' updates), x = RN(middle + the halves' updates), and the commit proof leaves one of each pair. It opens one stage, from which the tables below count theirs. rules.py has the shape, which Llama 4 Maverick's 48 layers fill, and so do Nemotron 3 Super's 88 blocks. spec/MIXED.md argues the rules. Errors on this page are computed or sampled, not proved; spec/LIMITS.md tells how the forms were picked, and guide/performance.md the accuracy. If all rows take the scan's slow route, a layer took 2.5 s for 0.06 at 8K (once, on made-up values).

## Experts
| step | |
|-|-|
| score | s(router sum). s never falls, is 0 under -88 and 1 from 18 on, and errs from the sigmoid by 2^-12.4 of its size from -4.8 on, 2^-10.4 from -8, 2^-8.4 from -10, 2^-6.4 from -16, 2^-4.4 from -60, and else 2^-2.3. |
| picks | The k largest of score + bonus, the first on ties. k and the bonus are words. |
| share | RN(scale x score x factor). The factor is 1 / (the picks' scores + 2^-66), rounded down to 19 bits or more. |
| latent | RN(W n), with a gain of its own |
| h | max(a, 0)^2, taken at the middle of a's cell, which has 8 to 11 bits. It isn't rounded again. Sums under 2^-13 round toward 0, in steps of 2^-20, and from 2^15 on h stays just under 2^30. a is W latent for a pick's expert, and W n for the shared one, with a third gain. |
| y | RN(the sum over picks of share x W h) |
| update | W y + lift x the shared W h |

Between those ends h errs by at most 0.8 of what rounding a and its square may, and below by under 2^-32. The converter (experts_frame.py) divides the two gains by powers of two, and puts their squares into scale and lift. They bring the usual sum of a layer's longest line a little under 1. It refuses a model that isn't made up if any a could then reach the clamp, or if lines under 2^-11 of that carry over 2^-12 of a quiet expert's usual terms, its loudest sixteenth left out. The share's rounding stands for that of each expert's output. A GPU has float32 scores, but of a rounded input; s keeps within what that may move a score, plus 2^-13 of it. So near ties may go otherwise.

| stage | prescribed | hashed | weights that close |
|-|-|-|-|
| 0 | picked and shared neurons (56 and 66 planes) | scores, ranks, shares, y, their words | the downs |
| 1 | middle | latent, the picks' one-hots | the ups |
| 2 | | | router, latent's lines |

Limits: one group of experts, one shared expert, at most 32 picks of 1,024, a scale of 8 bits, powers from 2^-24 to 2^24, no bits of a bonus under 2^-133. Nothing shows how gains, scale and lift were picked. On h the floor lies 93 octaves over bf16's and the clamp 98 under, so other words can make h 0 or a step. Picks past k read the last expert, with the share 0.

## State space
A Mamba-2 block with heads of 64 channels, 128 states and four taps. s is the gate's curve, and logarithms count octaves.

| step | |
|-|-|
| a | bias + four taps x W n, not rounded, and nothing from before the text's first token |
| B, C | s(a), to the nearest multiple of the row's unit: the least power of two from 2^-133 on that leaves 128 entries under 2^14 units |
| l | The logarithm of softplus(W n + bias), within 2^-16.5. The step is held between 2^-40 and 2^14.5. |
| decay | 2^(l + rate) octaves, within 2^-16.8 of its size, 0 under 2^-30 and 24 from 32 on. The word rate is the logarithm of exp(A) / ln 2. |
| depth | The depth before + decay - 8 jump, in [0, 8), exact. A text begins with depth 0 and jump 3. |
| u; m 2^e; k | 2^-depth within 2^-11.3; 2^(l + depth), with m in [1 - 2^-13, 2) within 2^-12.3; 1 / m alike |
| x | RN(s(a) m) |
| y | u x the sum over keys j <= i of window 2^e (C . B) x, + skip k x. The window is 2^(-8 b), with b the jumps since the key, and 0 from b = 3. |
| g | RN(s(W n) y), but to a multiple of 2^-29 |
| update | W (g r gain), with a norm's factor r for each group |

A GPU rounds all four sums, x, B, C, the pair's weight, y and the normed row. Here u, m, k and the decays keep within a quarter of the weight's rounding. But s may cost two roundings beside its input's, four times over, so a term's worst case is about four roundings over a GPU's.

| stage | prescribed | hashed |
|-|-|-|
| 0 | z (146 planes), x (227), B and C (198) | margins, steps, state, marks, counts |
| 1 | | curves, floors |
| 2 | | g (101), the norm's words |

The words have 940 planes a head at 1K, and about 2,300 at 8K (counted). g's rule is batched in at stage 0, so no copy reads the scan.

Limits: a key is dropped 16 to 24 octaves of decay back, however large it is; an entry of B or C is off by up to 2^-14 of its row's largest; g has 8 bits only from 2^-22 on, and its norm's epsilon is at least 2^-20, so a normed entry is off by up to 2^-20, which shows where a whole group is far smaller than 1; the step's two clamps aren't reported; nothing ties rate to a bf16 number; Nemotron's least step (0.001) isn't kept; at most 8,192 positions a slot, no nested chats, and a norm's group is that of B and C.
