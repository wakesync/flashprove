# numerics = int_general

Parts are from Alessandro Chiesa, Giacomo Fenzi and Guy Weissenberg ([CREDITS.md](../../CREDITS.md)).

README.md has the notation, and class.md sizes, angles, ends and require lines. The scheme is wider than any standard architecture, and converters lay models into it. D is d_model and H heads = kv_heads, so each head has its own keys and values. A layer is [Attention, TiledMLP]. Each block names the norm behind its residual sum. Names of fields stand for their values at the place. Byte codes, Linear, sigmoid11, cells and piecewise_bits are those of int_transformer.md.

## Steps
**clamp(y, b, k)** is the value of clamped(bits = b, saturating_bits = k) (overflow = clamp_high_bits). No clamp counts.

**CodedLinear** with input = int(11) reads F(n) in code11x3 (bytes = 3) or code11x2 (2). The *constant channels* are the last 32 of the run of 512 with the number bias_block. There n is replaced by 512 before coding, which gives lines a bias.

**exp(y)** is below[j], within[j] or above[j] of int_general.json for y >> 22 under, at or over 0, with j = (y mod 2^22) >> 11. **sigmoid** is sigmoid11(32).

**RMSNorm** of a row V (out = int(11)), with (length, shift, top) = (110,592, 24, 4) in Embedding, (122,880, 37, 5) in Attention and (110,592, 39, 4) in TiledMLP:

    L = max(isqrt(|V|^2 + eps) + 1, min_rms),   y = clamp((((2^shift length) div L) V >> shift) + 2^13 + 4, 14, top)
    n = (y >> 3) - 2^10,   x = 2 y - 2^14 - 7,   carry = min(round(residual_gain L, 32), 2^24 - 1)

residual_gain is none just in Attention's norm.

**Factors.** On squares S, **HeadNorm** and **OutNorm** give target div (isqrt(S + eps) + 1), and **Scale** gives by.

**Neurons.** A tile has tile = 128 neurons. h = round(act(gate_scale x gate) up, 22), with numbers for each tile, and steps = [[3, 15], 3 * [[1, 16]], 2 * [[1, 17]], 4 * [[1, 18]], 2 * [[1, 19]]], so Q = 27 and P = 14.

**RoPE** (table = recurrence) is two tables of class.md, Angles, for even and for odd heads (head_sets = 2), with private rotation and amplitude. A model has at most two, as variables.

## Constructs
**Embedding:** (n, x, carry) = norm(the token's line).

**Attention**, in heads of head_dim = 128:
1. Sq, Sk, Sv = qkv's three matrices on F(n). In row 0, Sk and Sv are weights of the format first_kv.
2. For X = q, k and head h, y = factor x SX[h] by X_norm, where HeadNorm's S is the sum over heads g of norm_groups[h, g] x the sum over entries of weight[g, e] SX[g, e]^2. With (cos, sin) of pos at the row, h mod 2 and pair e < 64, or (1, 0) at none: X[e] = round(X_scale[h, e] (cos y_e - sin y_(e+64)), 31), X[e + 64] = round(X_scale[h, e] (cos y_(e+64) + sin y_e), 31).
3. v = clamp(round(Sv, 8) + 2^14, 15, 6) - 2^14 (v_out = int(15)).
4. Row i sees the keys j <= i (mask = causal), under window(W) those with i - j < W. score = pair_mixing[h, 0] q_a.k_a + pair_mixing[h, 1] q_(a+1).k_(a+1), where a = h - h mod 2. P = exp(top - score - 1) (softmax = exp), with top the largest score seen. With T the sum of P, m = (2 pv_scale + T) div (2 T) and o = round(m x the sum of P v, pv_shift).
5. V1 = carry x + factor x (out . o) by out_norm, where OutNorm's S is |Y|^2 for Y = stats . o, which has D lines in both blocks. The norm gives n' and x'.

**TiledMLP** has t = dense_tiles own tiles, and k = top_k chosen of E = experts experts with g = expert_tiles tiles each. h comes from gate_up's two matrices on F(n'). V2 = residual_scale V1 + parallel Y + factor x (down . (tile_scale h)) + the experts' part. The factor is out_norm's, with S = |stats . h|^2, and parallel Y is that of Attention's OutNorm, which has this field, or 0 under Scale. The norm of V2 gives the next n, x and carry.

**Router**, read if k > 0 (else the block has no weights of router and experts, and their numbers just keep their types), with R = max_top_k and rule = routing_coefs. l_e = proj[e] . x' + logit_bias_e - 2^41, best is the largest and e* the first that has it. z_e = l_e - logit_offset - [e > e*].
- s_e = sigmoid(z_e), p_e = exp((best - l_e - [e <= e*]) >> 10), level_e = z_e >> 16.
- Ranks 0 .. R - 1 go by the largest sigmoid_rank_weight s_e + selection_bias_e, then the largest l_e, then the least e. s_r, p_r and level_r are those of rank r's expert.
- score_r = rule[0, r] + rule[1, r] s_r + rule[2, r] p_r. total_r = rule[3, r] + rule[4, r] x the sum of p_e over all experts + rule[5, r] x the sum of all R scores + rule[6, r] N_r. N_r is 0 for r >= 2, and else the sum of p_u over ranks u >= r with 50 level_u >= 49 level_r or 49 level_u >= 50 level_r.
- share_r = score_r 2^32 div total_r.
- All experts read F(round(sigmoid(best) x', 15)). The part is the sum over r < k of share_r x (down . (expert_tile_scale h_r)), with the weights of rank r's expert, expert_gate_scale and expert_act.

**Head** (input = values): class.md with X = (x + 3) >> 3, and 1,024 on the constant channels.

**For constraints.** Taps and *capped* are as in int_transformer.md.

## Ranges
Each matrix has the format of its field weights. Numbers have these types, also where they are public: eps uint(90), target uint(60), logit_bias and logit_offset uint(46), residual_gain and pv_scale uint(44), routing_coefs uint(38), min_rms uint(34), coefs int(25), by uint(20), q_scale and k_scale uint(16), both tile scales uint(11), norm_groups uint(1), Head's scale uint(7), all others uint(22); both gate scales divide 96 (the experts' at k = 0 is any 96 div (1 + j), j in uint(7)), bias_block is under D / 512 (if public, for the least D), and W is at least 1,024. ref_row_norm = implied: *helpers*, which no step reads, must exist with all of the following. Their bits are in brackets, and the least values serve. M = 17,179,868,928, A = 7,900,000, p = 2^23, rows is context rounded up to 32, w [8] and r [7] have w^2 >= D and 4 (r + 1)^2 > D, Z1 = (13,826 + r)^2 + 9,770 D, Z2 = (15,362 + r)^2 + 225 D, and B(k) = 127 (256^k - 1) / 255. Facts on experts hold where k > 0.

*Lines.* With y as under max_sum in int_transformer.md, |y|^2 <= cap [44] in qkv and <= cap' [44] in gate_up; cap Z1 <= (1024 A)^2; cap' (Z2 + p) <= (1024 A)^2; Z1 + p <= often [16] 2^20; cap (Z1 + p) <= σ^2 2^20; 2^22 <= σ <= 8,257,120. Lines of out and Attention's stats are no longer than λ_o and λ_s [16], the experts' lines of down than λ_e [28], and the own ones, times tile_scale, than λ_d [28].

*Norms* for inputs up to a length I: (2^shift length >> 40)^2 <= eps and I^2 + eps < G^2. In Attention I = middle and G = 2^53 - 1. Else G = longest >= min_rms, with residual_gain longest < (2^50 - 1) 2^32; in Embedding I = 4,227,200 w and G < 2^40, in TiledMLP I = end and G < 2^55.

*Factors.* Each of the four has φ [20]: by <= φ, or root^2 <= eps and target < (φ + 1)(root + 1) with root [46].

*q and k.* τ [14] is at least the longest (cos, sin) of pos, or 1 at none. A head has most [44], ρ [40], reach [22] and a bit squared, which is 0 under Scale. If squared, each entry has least [19] with least^2 <= 2^16 norm_groups[h, h] weight, 2^8 target <= most least and scale target <= ρ least. If not, and a scale of the head isn't 0: φ <= 2^8 and 2^8 σ <= most. Always 1449 scale most τ <= (2^15 - 131) 2^41 and ρ τ < (reach - 10) 2^23. An integer matrix Q with entries within 2^40 has Q Q' within 16 ρ, at each entry, of (ρ^2 - 2^11 ρ) I - (1 - squared) S (often Y Y' + u u') S, where Y has the head's y, S its scales, and u is its Sk of row 0, or 0 for q.

*Scores.* The sum over b of pair_mixing[h, b] x both reaches of head a + b is at most M, under a window M - (2 M + 2^23 + 2) div 3.

*o.* pv_scale + (8,273,920 rows) div 2 < peak 2^(pv_shift - 14), peak < 2^15, and pv_scale >= 8,257,536 min_reciprocal rows.

*Tiles* keep the lines "each group" of int_transformer.md with s = A and shift = 22, and most A < peaks [24] 2^22. 128 x the sum of the own peaks^2 is at most η^2 [31], and that of (expert_tile_scale peaks)^2 at most loudest^2 [40].

*Router.* E >= R (by the steps that check takes, as heads are even), (245,760 + 2 w) w 2^15 <= 1,099,511,627,520, logit_bias <= 2^42, logit_offset <= 2^41, sigmoid_rank_weight 2^11 + selection_bias <= 2^14 - 2, and the bit flat is 0 unless sigmoid_rank_weight and all selection_bias are. With score(s, p) as above: score(2^11, 2^23) < 2^24; total < 2^56 at p = 2^23 for all E experts and these scores, with N = R 2^23; rule[3, r] + rule[4, r] + rule[5, r] (rule[0, 0] + rule[2, 0] flat) >= 1; and at the four corners s = 0, 2^11, p = 0, 2^23: score 2^32 <= largest_r [16] (rule[3, r] + (rule[4, r] + rule[6, r] [r < 2]) p + rule[5, r] score).

*Sums.* O = a peak, with a^2 >= 128 H and b^2 >= 128 t [8]. Under OutNorm the bound U, which is λ_s O <= B(5) in Attention and 128 b η <= B(6) in TiledMLP, has w^2 U^2 + eps < 4^51. (221,184 + w) 2^24 + w φ_o λ_o O <= middle <= B(6), and residual_scale middle + w (parallel λ_s O + φ_d λ_d η + λ_e loudest x the sum of all R largest) <= end <= B(7). *Head:* class.md, with the squared length (27,649 + w)^2 + 4 p.

Under these every text has a pass, and no value leaves its bits (argued).
