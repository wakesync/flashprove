# numerics = int_hybrid

Parts are from Alessandro Chiesa, Giacomo Fenzi and Guy Weissenberg ([CREDITS.md](../../CREDITS.md)).

README.md has the notation, and class.md sizes, ends and require lines. Names in capitals, codes, curves, lower and segment_weights are keys of int_hybrid.json. The words sigmoid, exp, relu2_routed, relu2_shared and silu_tables name the functions below, and no test or theorem says how near they are to the real ones. D is d_model. A layer is [Mamba2, Attention], [Mamba2, MoE], [Attention] or [MoE]. Each block names the norm behind its residual sum. Names of fields stand for their values at the place.

## Steps
**hold(a; bits, held, middle)** is a code in uint(bits). With l = bits - held and b = a + middle, it is 2^l min(max(b >> l, 0), 2^held - 1) + b mod 2^l. So the high bits saturate and the low bits stay (overflow = clamp_high_bits). **clamp(a; k, int(b))** = hold(round(a, k); b, 2, 2^(b-1)) - 2^(b-1).

**cut(S, e; grain, top, shift, cap; box)**, for a row S of n entries: d = isqrt((the sum of S^2 + e) div (grain n)) + 1, code = hold(round(S (2^top div d), shift); box), step = min(d, 2^(cap+1) - 1).

**Pieces.** The piece of a in a list starts is the last i with starts[i] <= a, or 0.

**curve(a)** for LOG_STEP and SIGMOID (point, closer; curves.log_step, curves.sigmoid): i is the piece, u = a - starts[i], k = point - 12, and the value is slopes[i] (u >> k) + constants[i] + (slopes[i] >> closer) ((u >> (k - closer)) mod 2^closer). The first and last slopes are 0, so both are constant under their second start and from their last one on.

**silu_NAME(a)** (cut, slope, shift, held; curves.NAME), one table for each format of input. s = 1 and m = a if a >= 0, else s = -1 and m = -1 - a. u = min(m >> cut, the last start + 2^held), i is its piece, and w = ((m >> (cut - slope)) mod 2^slope + 1) >> 1. The value is round(slopes[i] (u - zeros[i]) + s (2^(slope-1) u + w), shift). Widths: x X_CONV, finer_x FINER_CONV, bc BC_CONV, z GATE, finer_z FINER_GATE.

**pow_NAME(a)** for DECAY, WEIGHT, GAIN (point, low, high, coarse, bits, steps). o = a >> point, j = (a >> (point - coarse)) mod 2^coarse, r = (a >> (point - bits)) mod 2^(bits - coarse). The value is (steps[j] + r) 2^(min(o, high) - low) if o >= low, else 0. Under scan = extended and low - 8 <= o < low, DECAY and WEIGHT are factors[i] short[j] + means[i] of lower.NAME, with i = o - low + 9.

**relu2(a)** has the table ROUTED (relu2_routed, in expert) or SHARED (relu2_shared, in shared) (top, coarse, fine). l = top - coarse, b = a + 2^(l-1) + 2^(l-fine-1), p = min(max(b >> l, 0), 2^coarse - 1). The value is p (2^(fine-1) (p - 1) + ((b mod 2^l) >> (l - fine))).

**exp(gap)**, with the lists of curves.fall: coarse[0] (within[0] + lifts[0]) at 0. For gap > 0, u = gap - 1 and i = u >> 17: coarse[i] (within[(u >> 10) mod 128] + lifts[i + 1]) if i < 15, else 0.

## Constructs
**Linear:** W . a is the sum of products of each line of W with the row a. ref_row_norm bounds lines at the scheme's reference sizes 4,096, 8, 96 and 5,376 (Ranges). **CodedLinear** is W . F(a). input and bytes name the code: stream (uint(12), 3), up (uint(11), 2) or finer_up (uint(11), 3). With t_k the bits of an entry, byte i is constant[i] + the sum of coefs[i][k] t_k, and F has byte 0 of all entries, then byte 1, and so on. It needn't be linear in the entries, and can add a constant. **PackedLinear** has five lines for four outputs (MoE).

**RMSNorm** gives each row a code for each channel (out = uint(14)) and a step, by a cut with the box (14, 2, 8194). x = code - 8194, and F = F(code >> 2) in the code stream.
- In **Embedding**, S = 2^12 x the token's line and e = eps, with the cut AFTER_NARROW.
- In a block with the update U, S = residual_scale step x + U and e = 2^point x the sum of eps' eight entries. The cut is AFTER_WIDE in Mamba2 with precision = high, AFTER_EXPERTS in MoE, else AFTER_NARROW.

**Head** (input = codes): class.md with X = F.

**For constraints.** Taps are x at the start and after each layer, and the places up to Λ repeat the last. A row is *capped* if a step of its stream, from the start to the last block, is at least 2^18. No clamp counts, nor the latent step.

### Mamba2
Head h has head_dim = 64 channels and is in group h div (heads / groups). in_proj is the format of the matrices Wx, Wbc, Wz and Wdt. precision = high takes the tables finer_x and finer_z, the end WIDE and out = out_high; low takes x, z, NARROW and out_low. The block has no weights for the other one. f is 0 under scan = standard, and 4 under extended. With conv = 4, state = 128 and act = silu_tables,

    conv_W[i] = the sum over t < 4 of taps_W[t] (W . F[i - 3 + t]) + 2^12 bias_W,     rows under 0 give 0
    X = silu_x(conv_x),   V = silu_bc(conv_bc), on (group, B or C, 128 states)

curves.shorter has limits, factors and exponents. With q the sum of V^2 over the states, times 16 for B, and i the number of limits up to q (at most 47: the last limit is out of reach): B or C = round(V factors[i], 15), and e_B or e_C = exponents[i].

**The walk**, for each head, from depth = -2^29, total = 0 and bucket = 0, row after row:

    l      = curve_LOG_STEP(dt_scale (Wdt . F) + dt_bias),   H = l + e_B + 44 x 2^22,   L = e_C - 22 x 2^22
    depth  = depth - pow_DECAY(l + 16 rate)
    a      = (H - (depth >> 4)) >> 22,   level = ((depth >> 4) + L) >> 22
    jump   = max(1 if total >= 12 x 2^34 else 0,  (a - 18) div 8 + 1,  -((level - state_floor) div 8))
    depth  = depth + 2^29 jump,   bucket = bucket + jump,   old = total >> 8 if jump > 0 else total
    total  = old + pow_WEIGHT(H - (depth >> 4))
    near   = (total >> (17 - f)) - (old >> (17 - f)),   far = (total >> (25 - f)) - (old >> (25 - f))
    G      = pow_GAIN((depth >> 4) + L)

**Scan and gate.** w[i, j] is near[j] if bucket[j] = bucket[i], far[j] if bucket[j] = bucket[i] - 1, else 0. The end has length_cut, root, bits, cut and plus.

    y = round(the sum over j <= i of w[i, j] (C[i] . B[j]) X[j] + 2^f ((2^41 skip) div G[i]) X[i], 30 + f)
    g = y silu_z(gate_scale (Wz . F))
    length = round(((isqrt(the head's sum of g^2) >> 6) + 1) G, length_cut)
    d = isqrt(the group's sum of length^2 + norm_eps) + 1
    m = ((((2^55 root) div d) G) >> (69 + length_cut - bits - cut)) + plus
    U = out . round(m g, cut)

### Attention
By q, kv and qkv_out: q = clamp(Wq . F; 9, int(12)), k = clamp(Wk . x; 18, int(13)), v = clamp(Wv . x; 18, int(15)), in heads of head_dim = 128. Head h reads key head h mod kv_heads, and a score is q . k, without a scale or a position (pos = none). top is the row's largest score on rows j <= i (mask = causal). U = out . (all heads' o).

- softmax = exp: o = round((2^41 div the sum of P) (the sum of P v), 41), with P = exp(top - score).
- **blockwise:** a row's keys lie in blocks: those of its own chunk in one (own_chunk = whole), and those of earlier chunks in aligned runs of block keys. A block whose best score is b has e = max(ceil((top - b) / 2^17) - 1, 0), G = segment_weights[e] (0 past the list), and P = curve(top - 2^17 e - score). With T the sum of G P, M that of G P v, n = 41 + rescale_bits + guard_bits, and s = guard_bits in the first chunk, else 0: o = round(2^s (2^n div (2^s T)) M, n).

### MoE
With router = sigmoid, selection_bias, normalize = chosen and weight = on_output,

    code, step = cut(latent_in . x, 0; LATENT; LATENT_BOX)
    score = curve_SIGMOID(router_scale (router_proj . x)), for each expert
    chosen: the top_k largest of score + 2^8 bias
    share = round(score gain ((2^24 step^2) div the chosen scores' sum), 43)
    z = the sum over the chosen of share (down . (neuron_scale relu2(up . F(code)))),   five runs z_0 .. z_4 of latent / 4
    t = clamp(4 z_i + z_(i-1) + BRAID[i] z_4; 25, int(23)) for i < 4, one after the other, with z_(-1) = 0
    U = latent_out . t + out_scale (down . relu2(up . F)), the last by the fields of shared, which has out_scale

An **MLP** stands only here, with hidden neurons and no gate.

## Ranges
Each matrix has the format of its field weights, and each line keeps N x the sum of its squares <= N_0 ref_row_norm^2. N / N_0 is D / 4096 for in_proj, q, kv, router_proj, latent_in and shared's up, groups / 8 for out_high and out_low, heads / 96 for Attention's out, hidden / 5376 for shared's down, else 1. There the squares count times out_scale^2. "Within b" is -b .. b. Numbers keep these ranges also where they are public.

| value | one for each | range |
|-|-|-|
| eps | | uint(69) in Embedding, else eight entries in 0 .. 2^22 |
| residual_scale | | within 256; 4,096 at precision = high (a public one only if its block doesn't offer low) |
| dt_scale; state_floor | head | within 31; 0 .. 9 |
| gate_scale | channel | within 64 |
| norm_eps | model | 2^20 .. 2^33 - 1 |
| router_scale; gain | expert | bytes(1); within 640 |
| neuron_scale | expert and neuron | bytes(1); an expert's squares add up to at most 389^2 |
| out_scale | channel | within 3,900 |
| taps (weights) | line | bytes(2); the four sizes add up to at most 30,400 (x), 30,720 (bc) |
| conv's bias (weights) | line | within 5,000,000 (x), 2^22 (bc) |
| dt_bias, rate; skip (weights; Mamba2's A_log and D) | head | bytes(3); the same, within 32,735 x 2^state_floor |
| bias (weights) | expert | within 2^22 |

top_k is at most experts. Head's squared length (class.md) is 2270^2 D / 4096.
