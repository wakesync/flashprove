# Layers with normed updates

**An extra:** no spec names this family, only toys run it, it has had no verifier key, and Lean doesn't cover it.

A family of the menu (functions/menu) for models such as Gemma 4: norms on q, k and v and on each half's output, gains for each channel, heads of 128 to 512, windows, GELU, and capped logits. It uses the gadgets of functions/super. format.h has the widths, and rules.py is the exact definition. [a] is the nearest integer, n is the word "count", and H is the Hadamard matrix on blocks of 256 channels.

## The stream
Such models have channels that differ by 2^16 in size, and gains that a rotation can't absorb. So the stream is held in the model's own channels, each times a scale that only the converter knows, and is rotated for its code. It is x, of rms 1,448 in 14 bits, and a step d. A half of a layer has the exact sums y of its last matrix, and words for each channel: keep, gain and weight.

    L = the least integer with L^2 > the sum of weight y^2 + epsilon,   f = [target / L], or 0 if L > 2^46
    V = d keep (H x) + f gain y,   d' = the least integer with 2^43 n d'^2 > |V|^2
    x' = [H ([2^30 d / d'] keep (H x) + [2^30 f / d'] gain y) / 2^45], boxed

Later halves read d' held under 2^29, and a safeguard reports half of this cap. The first V is a word times the embedding. keep serves residual gains, layer scalars and the change of scale. Both halves hash their x. The first is the menu's stream, with Super's three features; the second has two.

x is cut by its plain length. The model's own norm is T, the least integer with T^2 > the sum of true_weight (H x)^2, and its factor is [true_target / T], held under 2^14 on the gates and 2^13 on the head's input. Nothing else needs it: q, k, v and the updates are normed.

## Attention
A line of q, k or v has a scale up to 16. With y a head's scaled sums and r the least integer with (64 r)^2 > the sum of head_weight y^2, the head is [[reach / r] y / 2^shift]; q and k are first turned by one of two tables of angles. Gains lie in the lines, and head_weight undoes them. Scores, tops and weights are those of Super, with 2^19 to a step. The word past[s] hides the keys s spans back that aren't later in their span than the query, and those s + 1 spans back that are. Folds beyond a window have no entries. With b the bits of a position, o = [[2^(25 + b) / the weights' total] x the sum of weights x v / 2^(22 + b)]. The converter turns v and o's columns by H in each head, and k = v takes two matrices.

## Neurons
The factor r splits into j = floor(r / 2^9) + 1 and [r / j]. The gates' lines read floor(([r / j] x + 8,194 x 2^9) / 2^12) in the inner code. A gate is j x a scale up to 8 x its sum, and counts 2^-20. s is GELU there, in straight pieces and units of 2^-15, held at 68; h = [s u / 2^21]. The pieces were fitted to where Gemma's gates lie on chats written by Claude, mostly from -4 to 0.

## The head
It reads [factor x / 2^12]. If the word "capped" is set, a logit is gain x tanh(sum / 2^26), in straight pieces and units of 2^-20. In a class with this family all models lay that curve, at 0 if they have no cap.

| prescribed table | planes | reads, besides weights and hashed tables |
|-|-|-|
| a cut's rest | 57 | o or h |
| o; scores; q; k and v | 32; 64; 32; 64 | the next |
| the neuron; the gates' input | 64; 23 a channel | the input; nothing |
| the head's input; the cap | 12; 51 a token of the vocabulary | nothing; the input |

## Bounds
The commit proof (ranges.py) shows each line's length, gain^2 <= 8 n weight for each channel, the weights' total under 2^32, target <= 2^26 sqrt(epsilon), head_weight >= 4,096, and that keys more than half a slot back are hidden where the last fold is off. Then for all texts:
- |gain y| <= sqrt(8 n) L, so |f gain y| <= 2^55 sqrt(n), and |V| < 2^56.5 sqrt(n) fits the root.
- Rounding the two factors moves x' by at most 8 (|keep H x| + |gain y|) / 2^45, under 1/32 of its length since L <= 2^46 wherever f isn't 0. So x' fits its box, and sums on features fit three digits.
- q and k are shorter than 6,200, v than 2,935, and o's heads than 25,000. h fits three digits, and y 47 bits.

## Running it
convert.py converts a checkpoint on a GPU. score.py compares the function with float32.

## Limits
- A class with this function has been audited whole only at a toy size.
- F departs from real arithmetic by its roundings and curves, by the box, the caps on d, on the true factor and on s, by dropping an update with L > 2^46, and by giving no weight to keys 12 nats under the top. The norms on q, k, v and the true norm have no epsilon. That of the norms behind a block is bounded from below alone, and a large one parts the update from the model's.
- Its widths and pieces were picked on Gemma 4 31B, by searches that aren't here. A model fits if its scores stay within 51 nats, its layers are dense, a window is a multiple of 32, and two tables of angles serve all layers. Without a cap, a line of the head times the root of the width stays under 460 nats.
- The class's first token takes the place of the vocabulary's last.
- The cap's pieces don't join: at a cap of 30 the curve drops by up to 0.04 nats above 0 and 0.2 below. Nothing bounds gates to GELU's reach, and a gain may be 0.
- A safeguard reports the cap on d, but not the box, the held factors or a dropped update.
- A class's setting "parts" is the grain of heads.
- Requests that share slots ran only on the CPU prover.
