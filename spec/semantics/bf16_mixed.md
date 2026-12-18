# numerics = bf16: Mamba2 and MoE with latent

Parts are from Alessandro Chiesa, Giacomo Fenzi and Guy Weissenberg ([CREDITS.md](../../CREDITS.md)).

All of bf16.md holds, and this adds two blocks. The tables are in bf16_mixed.json. functions/hybrid/FUNCTION.md has their errors against the real curves, which aren't proved.

If a text names one of them, each layer is [Attention or Mamba2, MLP or MoE], or its first block alone, which may be all that a place offers. Each block reads n = x r g, the output of its RMSNorm.

## Curves
| function | value |
|-|-|
| relu2(a), min_step_bits = 20, clamp_bits = 15 | the square of: 0 for a < 0; cut(a, -20) under 2^-13; mid(a, w) under 2^15, with the least w = -20, -16, ... that has a < 2^(w + 11); and else 2^15 - 8 |
| sigmoid_lut(t) | with c = floor(2^13 t), held to -720,897 .. 147,456, the last row [start, a, b, factor, shift] of the table score with start <= c, and o = 2 (c - start): (a + o) (b + o) x factor x 2^shift. It is 0 under -88, and 1 from 18 on. |
| poly_X(i, r) | for the table X: q = coefs[0][i], and for step j = 0, 1, ... with [read, drop]: q = round(q (r >> (places - read)) + 2^read coefs[j + 1][i], drop) |
| pow_X(z) | for an integer z: poly_X((z mod 2^20) >> places, z mod 2^places) |
| logstep(t), dt_clamp = [-40, 32768] | t under -40 counts as -41, and over 2^15 as 2^15. With the last row [start, i, e] of the table cells with start <= t: poly_step(i, floor(2^(22 - e) (t - start))) + 2^20 e |
| RG(x), gate_grid_bits = 29 | the nearest bf16 number that is a multiple of 2^-29; ties and saturation as in RN |

## MoE with latent
The other fields are router = sigmoid_lut, selection_bias, normalize = chosen, weight = on_output, input_gains = separate, and relu2 without gate in expert and shared.

| step | |
|-|-|
| picks | s_E = sigmoid_lut(W_router n); the top_k experts with the largest s_E + bias_E, the first ones on ties |
| share | RN(gain x F x s_E), with F = cut(1 / (the sum of the picks' s + 2^-66), -24) |
| latent | u = RN(W_in (x r g')) |
| y | RN(the sum over picks of share x W_down,E relu2(W_up,E u)) |
| x | RN(x + W_out y + shared_gain x W_down relu2(W_up (x r g''))) |

The input gains g' and g'' are weights of the block. With gain and shared_gain they let a converter move sums between relu2's floor and clamp. Nothing tests how they were picked.

## Mamba2
Head h lies in group h div (heads / groups), and t is the row. head_dim, state and conv are 64, 128 and 4. l, z and w count 2^-20 octaves, and decay and depth 2^-48.

| step | |
|-|-|
| conv | for each line of W_x, W_B and W_C: a_t = silu(bias + the sum of tap[conv - 1 - j] x W n_(t - j) over j = 0 .. min(t, conv - 1)) |
| B, C (bc_bits = 14) | each of the two, for each group and row: U floor(a / U + 1/2), with the least U = 2^-133, 2^-132, ... that has -2^14 U <= a < 2^14 U in all its 128 entries |
| l | logstep(12,102,203 x 2^-23 x (W_step n + bias)), for each head |
| decay | with z = l + 2^20 rate and o = z >> 20: 0 for o < -30, pow_decay(z) 2^(o + 30) up to o = 4, and else 24 x 2^48 |
| depth, J | both 0 at t = 0. With D = depth_(t - 1) + decay_t: depth_t = D mod 2^51, J_t = J_(t - 1) + D div 2^51 |
| u, e, m, k | with d = depth >> 28 and w = l + d: u = pow_query(d) 2^(-12 - (d >> 20)), e = w >> 20, m = 2^-13 pow_up(w), k = 2^-14 pow_down(w) |
| X | RN(a m), for the lines of W_x |
| y (decay_cutoff = 24) | u_t x the sum of 2^(e_j - 8 (J_t - J_j)) (C_t . B_j) X_j over j <= t with J_t - J_j < 3, plus skip k_t X_t |
| G | RG(silu(W_z n) y) |
| x | RN(x + W_out (G r' g)), by the block's norm, with a gain g for each channel and dim = width: r' = root(S / (the sum of G^2 over the group + 2^-64 eps)) |

So the step is held between 2^-40 and 2^14.5, and a key is dropped after 16 to 24 octaves of decay. Nothing tells of these, or of relu2's ends.

## Ranges
Taps, biases, skip and gains are bf16 numbers, any of them. S is head_dim x heads / groups.

| value | range |
|-|-|
| top_k | from 1 to experts |
| bias_E | the sum of four bf16 numbers; if experts is under its bound, over the least one, -1020 x 2^120, which pads |
| gain, shared_gain | a bf16 number from 0 to under 2^56, a multiple of 2^-64; a member's written form has 2^64 times it |
| rate | for each head the sum of four bf16 numbers, multiples of 2^-20; these and the sum lie from -128 to 128 |
| Mamba2's eps | as in bf16.md with S in place of B, and at least 2^44 S. It isn't tied to the model's. |

## The member in an opening
A layer has the arrays and words of the blocks that the longest stack offers there (those of both MLP and MoE without latent for either), with the ranges of both pages. Rows are inputs in routed experts. The member has all experts, neurons and entries of latent that the text allows: zeros stand for fewer, also for a missing second block, and the least bias for an expert that is never picked.

| words | |
|-|-|
| tenants (two bits a layer, at 2 i and 2 i + 1 of one word, which has bits up to a multiple of 8) | The first is 1 for Attention: W_z, W_x, W_B, W_C and conv's biases are 0. At 0, Mamba2, W_q, W_k, W_v and awake are 0. The second is 1 for the blocks of bf16.md, where both W_up of relu2 are 0, and at 0 all W_gate and W_up of silu are. What else the other block has isn't read. A bit isn't read where the layer has blocks for one value at most, and the word is missing if none is read. |
| awake (heads) | bits; at 0 the member has zeros in o for this head |
| live, scale, lift (32 each) | top_k ones and then zeros; gain x live; shared_gain in all places |
| both W_out, the shared W_down | zeros in channels from d on, in all layers |
