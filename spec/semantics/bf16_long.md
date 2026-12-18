# numerics = bf16, softmax = rounded_scores

Parts are from Alessandro Chiesa, Giacomo Fenzi and Guy Weissenberg ([CREDITS.md](../../CREDITS.md)).

All is as in bf16.md but the rows softmax and o. It is offered in one form, with L = 8,192: each layer has mask = chunked(L) and the model's one RoPE, with period = L and without scaling, or else mask = causal, pos = none and the one temperature, none or log_position(floor = L, rounding = apart). The text says which; listed are layers 3, 7, 11, ... with scale = 0.1.

near(x) is the nearest integer, with ties away from 0, and M[i] = near(4,096 x 2^(-(i + 1/2) / 256)) for i < 256.

| step | |
|-|-|
| score | s_j = the sum over the 128 entries of near(2^12 q k_j), in 2^-15 octaves |
| weight | for an integer r, y_j = (2^18 r - s_j) div 128 and P_j = M[y_j mod 256] x 2^(-12 - y_j div 256), but 0 from y_j = 168 x 256 on |
| reference | r is the least integer at which the sum of P is at most 1 |
| o | RN(F x the sum of P_j v_j), with F = cut(1 / the sum of P, -24) |

**The member in an opening.** turn_k and turn_q have L rows; q's pieces lie from -2 to 2. In causal layers they hold (1, 0), in the first piece, and (R(c), 0), in multiples of 2^-117. Further words of a layer are far (8 times 1 if its mask is causal, else 0), heat (256 x 2 pieces, multiples of 2^-16 from -2 to 2, of which the first 17 sums are R(g), or all are 1) and heard (a head's row of sources, or zeros, and then zeros in o). All models with chunked masks have this opening, so the variants with exact_scores and rounded_scores have the same members (argued; ../MODELS.md), and are two functions.
