# numerics = int_transformer

Parts are from Alessandro Chiesa, Giacomo Fenzi and Guy Weissenberg ([CREDITS.md](../../CREDITS.md)).

README.md has the notation, class.md sizes and require lines, and int_transformer.json the tables. D is d_model, H heads, K kv_heads, and a *group* is 128 neurons. A layer is [Attention, MLP] or [Attention, MoE]. Each block names the norm *behind* its residual sum, whose output the next block or the head reads. Names of fields stand for their values at the place. The scheme has no word silu, gelu or bias.

## Formats
**clamped(bits, saturating_bits, flag).** For an integer y, top = saturating_bits and l = bits - top, the *excess* is e = (y >> l) - min(max(y >> l, 0), 2^top - 1), and the value is y - 2^l e. So the top bits saturate and the low bits stay. The clamp *counts* if e is outside int(top) (flag = signed), if |e| >= 2^(top-1) (symmetric), or never (none).

**Byte codes.** A code has r inputs of b bits and f bytes. A row n is cut into r equal parts. With t_ik bit k of (entry j of part i) + 2^(b-1), byte m of place j is constant[m] + the sum of coefs[i][m][k] t_ik. F(n) has byte 0 of all places, then byte 1, and so on.

| code | r, b, f | coefs, by input and byte, lowest bit first | constant | across | strays |
|-|-|-|-|-|-|
| code10x2 | 1, 10, 2 | 0 0 1 2 3 6 12 24 49 97; -1 -2 0 0 -4 -8 -16 -32 -60 -124 | -97 124 | 1 4 | 100 |
| code9x3 | 2, 9, 3 | 1 0 0 0 0 2 4 8 16; 1 -1 -2 -4 -8 -13 -26 -52 -104; 2 0 0 0 0 4 8 16 32 / 1 0 2 2 6 10 20 40 80; 1 -1 1 -1 1 -1 -2 -4 -8; 1 -2 0 -4 -4 -12 -24 -48 -96 | -96 112 64 | 2 3 4 | 49 |
| code11x2 | 1, 11, 2 | -1 -2 1 2 4 3 6 12 24 48 96; 1 2 0 0 0 4 8 16 32 64 128 | -96 -128 | 5 -4 | 225 |
| code11x3 | 1, 11, 3 | 1 -1 1 2 1 1 6 12 24 48 96; -2 3 -1 -2 3 7 6 12 24 48 96; 1 -1 1 2 1 2 7 14 28 56 112 | -96 -96 -112 | 1 -1 0; 2 2 -3 | 9,770 |

## Lookup tables
**exp16(shift), exp18(shift)** at a gap a >= 0, with the table T of that name: T[0] at a = 0, T[1 + ((a - 1) >> (shift - 6))] up to a = 32 x 2^shift, and 0 beyond. The tables fall by 16 and 17.7 octaves.

**sigmoid10(shift), sigmoid11(shift)** give a share of 2^s, s = 10 or 11. With b = a + 2^(shift-1) and j = (b mod 2^shift) >> (shift - s - 1), the value is below[j], within[j] or above[j] for b >> shift under, at or over 0.

**bit_curve**, for toys alone, turns a into bits, named by kind and number. A *form* is a list of [kind, i, c], rising in (kind, i) and with c ≠ 0. Its value is the sum of c x bit. Kind 0 is the constant 1, and bit i of kind 8 is (form i of gates) >> 1, on the bits before it.
- With cells = none, w = (a + offset) >> shift. Kind 1 has the bits of (a + offset) mod 2^shift, 2 is w > 0 and 3 is w < 0.
- Else each cell [code, p, width] gives the units (code, p + j) for j < width, U in all. With (code, p) the unit max((a - 1) >> shift, 0), kind 1 has the bits of (a - 1) mod 2^shift + 2^shift p, 6 those of code, and 7 is a = 0. The first form reads kind 6 alone, and gates kind 1. Kind 1 has bits under shift + pins, and kind 6 as many as lengths has entries. The values of lengths and rule are hints for Derive, which tests them.

As softmax it is the product of its two forms, and 0 for a > 2^shift, with cells a > 2^shift U. It is refused if the forms give another value there, or with cells read kind 1 under bit shift - 6. As gate it is its one form, a share of 2^s with s = out_bits.

**Cells.** steps = [[bits, step], …], where no step is under the one before. Cell 0 has start 0 and code 0. Each entry adds 2^bits - 1 cells, each with start + 2^step and code + 2^p, where p is the sum of the earlier bits; P is the sum of all. For an integer a let z = a, sign = 1 if a >= 0, else z = -1 - a, sign = -1. j is the last cell with start_j <= z, and c_i bit i of its code. An activation is s(a) = A B + Z, with numbers for each group.
- **piecewise:** curves has a row [cut, line, lag, slope, lift] with line = [half, base, odd, up to min(cut, 5) more], where missing entries from odd on are 0 (../TAKEN.md has their ends). For a list l of P + 1 numbers, l_j = l[0] + the sum of l[1 + i] c_i. With w = z >> cut, A = sign (w - lag_j), B = sign slope_j - odd (a < 0), Z = sign (half w + lift_j) + base + the sum of line[3 + i] x bit cut - 1 - i of a.
- **piecewise_bits:** coefs has three rows, for A, B and Z. Each has a constant, then coefficients on the Q low bits of z - start_j, on (a < 0), and on c_0 … c_(P-1). If a < 0 the first and last bits are turned over (1 - bit). Q is 27.

**RoPE** is a table R on (p, pair i < 64), with p = t mod period, or t. φ_i = theta^(-i/64), with scaling = llama3 times 1 + (1 / factor - 1) min(max((high_freq_factor - φ_i original_context / 2π) / (high_freq_factor - low_freq_factor), 0), 1). A model has one value of RoPE.
- table = nearest, without scaling: the integers nearest to amplitude x cos and sin of p φ_i. Lean reads 64 equal entries 2^31 a as the amplitude a; keys take a number alone here.
- table = recurrence: class.md, Angles. z_i is rotation[i], or has the integers nearest to 2^46 cos and sin of φ_i. A_0 is 2^31 amplitude for a number, and else amplitude has A_0 for each pair.

**log_position** (scale = 0.1, offset = 1): W_t is the integer nearest to 2^11 (1 + scale ln(1 + (t + offset) div floor)). A spec is refused if a number of R or z lies too near a tie: within 2^-100, in Lean within the error of its arithmetic (units of 2^-82 for z; ../TAKEN.md for R). eval lists W's 33 values.

## Constructs
**Linear:** W . a is the sum of products of each line of W with the row a. **CodedLinear** is W . F(n), in the code of the norm that gave n, with one weight for each byte. It is affine in the bits of n, so it needn't be linear in n, and can add a constant.

**RMSNorm** of a row V, with B = out.bits = b + 3 for its code. It has no mean and no gains.

    L = isqrt(the sum of V^2 + eps) + 1,   y = out((((2^shift target_norm) div L) V >> shift) + 2^(B-1) + 4)
    x = 2 y - 2^B - 7,   n = (y >> 3) - 2^(b-1),   carry = min(round(residual_gain L, 32), 2^24 - 1)

residual_gain is none just in Attention's norm. All other norms have one code.

**Embedding:** (x, n, carry) = norm(the token's line). Unused tokens have lines too.

**Attention**, on (x, n, carry), in heads of head_dim = 128:
1. q~, k~, v~ = qkv's three matrices on F(n). At t = 0, k~ and v~ are weights of the format first_kv, whatever the token.
2. Entries i and i + 64 of a head, (a, b), become (a cos - b sin, b cos + a sin) by R, unless pos = none. q = round(q_scale a, q_shift), with a scale for each head and pair; under log_position round(q_scale W_t a, q_shift + 11). k = round(k_scale a, k_shift). With h = 2^(v.bits - 1), the value is v(round(v~, v_shift) + h) - h.
3. Head g K + j reads key head j. A key's score is score_scale x q . k. A row sees all rows up to its own (mask = causal), or those of its own chunk (chunked), and top is the largest score that it sees.
4. Each key has P = softmax(top - score). total and mix are the sums of P and P v, and f = 0. With S = 2^f pv_scale for the head, m = (2 S + total) div (2 total) and o = round(m mix, pv_shift + f).
5. V1 = carry x + out_scale (out . o), and (x, n) = norm(V1).

**blockwise** changes step 4 for t >= chunk. The keys that the row sees are cut into aligned *blocks* of block keys, also in its own chunk (own_chunk = blocks). With c = the curve's shift + 1 and best a block's largest score, e = max(top - best - 1, 0) >> c, G = rescale_factors[e] (0 past the list), and P = curve(top - 2^c e - score). total and mix sum G P and G P v, and f = rescale_bits + guard_bits. A row that sees one block, or has t < chunk, takes step 4 with the curve. The curve is in cells, block divides chunk and is one for the model, and rescale_factors[0] = 2^rescale_bits if a row sees two blocks. All Attention of a model has blockwise with one chunk, which is RoPE's period, chunked's length and log_position's floor, or none has, and then these aren't written. context has up to 32 chunks, RoPE takes chunked, and log_position pos = none.

**MLP** (gated, with hidden neurons) on an input u: h = round(act(gate_scale (Wgate . F(u))) (Wup . F(u)), shift), by gate_up's two matrices, and the output is down . (down_scale h). gate_scale, act and down_scale go by groups. As a block, V2 = residual_scale V1 + output(n) and (x, n, carry) = norm(V2).

**MoE** (top_k = 1, weight = on_input): the expert is the first with the largest r = router . x, and n' = round(gate(r) x, s + 4). V2 = residual_scale V1 + shared's output(n) + that expert's output(n'), and the norm follows. Experts have weights of their own, and share all fields.

**Head:** logit[v] = (scale (proj[v] . X) - 2^mask_bits unused[v]) >> shift, in 2^-10. X is F(n) for CodedLinear, and (x + 3) >> 3 for Linear. unused[v] is 1 from used_tokens on, or private (class.md).

**For constraints.** Taps are x at the start and after each layer, and the places up to Λ repeat the last. A row is *capped* if round(residual_gain L, 32) passes 2^24 - 1, where the last norm counts just if the model has under Λ layers, and *clamped* if a clamp counts (constraints.md has row 0).

## Ranges
Each matrix has the format of its field weights, and the head's lines of unused tokens are 0. Numbers have these types, public or private: eps uint(90), q_spectral_bound and k_spectral_bound uint(46), residual_gain and pv_scale uint(44), q_scale and k_scale uint(16), coefs int(25), score_scale, out_scale, down_scale and residual_scale uint(22), Head's scale uint(7); gate_scale divides 96. range_check picks among the further rules, and no step above reads it. "Before" is the norm whose output a matrix reads.

- *max_sum:* for each place j let y_j have the products of the line's f bytes with each input's last coefficients, and with 64 across. The sum of |y_j|^2 is at most cap = (max_sum 2^(b-1))^2 div (l^2 + (D / r) strays), with l = (target_norm >> 3) + isqrt(D) div 2 + 2 of the norm before. So no sum passes max_sum (argued).
- *nonlinearity_bound = standard:* the sum of (across . the bytes of place j)^2 is at most D / r times 121 (code10x2, code11x2) or 225 (code9x3); in code11x3 12 for the first across, and 20 for the second less 5 times the first; four times that in Head. ../../statement/FIXES.md says what constant this leaves.
- *q_spectral_bound, k_spectral_bound:* for a head with the bound ρ let M = (often Y Y^T + u u^T) times its scales on both sides, with Y its 128 lines' y, u its first sums of k (0 for q) and often = max_sum^2 / cap, rounded up. With d the bits of the field's largest entry, some integer matrix T (the diagonal keeps it in int(d + 1); d is 40 under commit_proof) has all entries of (ρ^2 - 2^(d+11)) I - M - T T^T in int(d + 5). none (both fields or neither; toys alone) sets no rule, and then nothing bounds a score. Else no eigenvalue of M passes ρ^2 (argued).
- *max_logit* (under keygen, toys alone, and not in eval): a line's squares add up to at most max_logit^2 div ((target_norm >> 2) + isqrt(D) + 2)^2.

**range_check = keygen.** All numbers are public, act is piecewise, and these rules hold as written. The steps have a value on every text (argued). ../TAKEN.md has the numbers' ranges.

**range_check = commit_proof.** act is piecewise_bits. Fields that can't be private have one value (../TAKEN.md). *Helpers*, which no step reads, must exist with all of the following: for the model w uint(8), r uint(7), turn uint(14); for each layer cap, cap' uint(44), often uint(16), root uint(14), peak uint(22), middle, end, longest uint(56); for each head ρ uint(40), reach uint(22); for each group grain uint(22), half int(22), far uint(27), most uint(24). s is max_sum, N = (target_norm >> 3) + r + 2, rows is chunk, or context rounded up to 32, and T the softmax's table. Lines of qkv keep cap and lines of gate_up cap', and the bounds are implied: the rule above holds with these ρ and often, 2^11 ρ for 2^(d+11), and entries in -16 ρ .. 16 ρ.

    w^2 >= D,   4 (r + 1)^2 > D,   cos^2 + sin^2 <= turn^2 in all of R,   root >= turn (1 at pos = none)
    cap (N^2 + D strays) <= (2^10 s)^2 for the norm before, cap' alike,   s^2 <= often cap
    scale (root (isqrt(2 max(s, 2^22)^2) + 1) + 1) < (2^15 - 130) 2^shift,   ρ root < (reach - 10) 2^shift      for q and k
    blockwise, pos = none:   2764 q_scale (s + 1) < (2^15 - 130) 2^(q_shift+11),   2764 ρ < (reach - 10) 2^(q_shift+11) for q
    score_scale x q's reach x k's reach <= 17,179,868,928
    pv_scale + (rows T[0]) div 2 < peak 2^(pv_shift - v.bits + 1),   peak < 2^15,   pv_scale >= min_reciprocal rows T[0]
    middle >= 2^24 (2 target_norm + 2 w) + 2^16 w H out_scale peak,   with the norm before
    2^shift end >= 2^shift residual_scale middle + 2^16 w (the sum of down_scale (most s + 2^shift)),   over shared's and expert's groups
    (2^39 + 2^31 H out_scale) (residual_scale + 1) 2^shift + 2^16 ((2^29 + 2^26) s + 2^shift) (the sum of down_scale) <= 2^(shift + 57)
    each norm:  (2^shift target_norm >> a)^2 <= eps,   I^2 + eps < M^2
        Embedding:  I = w (2^22 + 32,896),  a = 22,  M = longest < 2^29,  residual_gain longest < (2^17 - 1) 2^32
        Attention:  I = middle,  a = 28,  M = 2^44 - 1
        MLP, MoE:   I = end,  a = 36,  M = longest < 2^53,  residual_gain longest < (2^36 - 1) 2^32
    each group:  gate_scale s <= 134,217,472;   on the Q bits B's coefficients are 0, Z's are half times A's, and 0 <= A's x grain <= 2^i
                 (Q + P + 2) x a row's squares <= 2^38, 2^20, 2^52,   0 < (far + 1) grain - gate_scale s + the last start <= 2^28
                 |act| <= most at both ends of each cell, on both signs,   most s < 2^(23+shift)
    Head:  class.md, with the squared length ((target_norm >> 2) + w + 1)^2 of the blocks' norm

The last cell's far end counts as A B + Z + sign (B + half) far at its start. The programs also bound each other line's difference from above, by a power of two that these types already keep.
