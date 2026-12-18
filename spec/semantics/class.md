# What framed models in integers share

Parts are from Alessandro Chiesa, Giacomo Fenzi and Guy Weissenberg ([CREDITS.md](../../CREDITS.md)).

This page holds for int_hybrid, int_general, and int_transformer with range_check = commit_proof, alone or in a union. README.md has the notation.

## Sizes
A private size is a multiple of its step within its bounds. Members also keep the single values and greatest sizes of ../TAKEN.md, have one value for each size that it names so, and keep these rules.

| scheme | rule |
|-|-|
| int_transformer | heads / kv_heads is whole, from 1 to 16. hidden of an MLP block or of shared is 128 p g for some p <= 4 and g <= 64. |
| int_hybrid | heads / kv_heads is 4, 8, 12 or 16. Mamba2's heads / groups is even, up to 16. |
| int_general | dense_tiles is p g as above. |

Where an array by group or tile is public (and no bare integer), p is the least one, and require weights (by Lean any line but causal_layer) is refused, also beside a bare integer, if another has a smaller p (1 + 2 {g / 32}). So heads <= 252 with kv_heads = 8 admits 128. There are Λ + 1 taps, and final is the last.

## Ends
- Embedding has a line for each token under vocab, also for unused ones, which a text may hold.
- unused[v] is 0 under used_tokens = all, [v >= n] under a number n, and under private a bit for each token, with unused[0] = 0. The head's lines are 0 where unused is 1.
- Head: logit[v] = (scale (W[v] . X) - 2^31 unused[v]) >> shift, for the scheme's input X.
- max_logit: a helper in uint(44) is at least each |W[v]|^2, and scale^2 x it x the scheme's squared length of X is at most max_logit^2.

## Angles
A table of recurrence has as many rows as period, or as context rounded up to 32. Each pair has a complex rotation z in int(48) and a real A_0 in uint(46). With r(a, k) = round of both parts:
- B_0 is 0 if z is, else 2^46, and -2^48 <= |z|^2 - B_0^2 < 2^48;
- 2^6 A_0 >= B_0, so the amplitude A_0 / 2^31 is at least 512, or the pair is 0 in all rows;
- B_(u+1) = r(B_u z, 46) for u < 32, with B_1 = z, in int(48); A_(s+1) = r(A_s B_32, 46), in int(47); and row 32 s + u has cos + i sin = r(A_s B_u, 77), in int(14).

## Require lines
They cut a class far under the product of its bounds. Behind a union they hold for each family, which itself takes causal_layer alone. A member keeps all of them, which are inequalities on its sizes. The costs are constants of the schemes, which were counted on the listed keys (../LANGUAGES.md, section 5).

| predicate | holds if |
|-|-|
| activations | with a = head_weight and c = causal_weight, A(s) <= max, C(s) <= checkpoints and R(s) <= row_scalars at each stage s; A(Λ + 1) <= tail[0], A(Λ + 2) <= tail[1], A(s) <= tail[2] from Λ + 3 on; G(g) <= merge for each g |
| weights | X, Y and Z of each pair under P = (Λ + 3) div 2 are at most the entries of pair, and those of pair P at most the entries of last |
| causal_heads | in each aligned run of group layers, also a last short one, the heads of Attention with mask = causal add up to at most max (not offered in int_general) |
| causal_layer | each whole aligned run of group layers has one with mask = causal (offered in int_transformer alone) |

**Activations.** Layer i's cost with lag k counts at stage i + k, and A, C and R are the sums at a stage. A counts blocks of about 128 values a token. w = d_model / 512, h = heads / 4, E = experts, t = top_k and u(x) = x / 128. [q], [k], [o] and [d] are 1 where q_norm, k_norm and the two out_norm aren't Scale. A(1) has 4 w more, and each i < Λ adds w to C(i + 1), also past the depth.

| block | A, lag 1 | lag 2 | lag 3 | lag 4 | C, lag 1 | R, lag 1 |
|-|-|-|-|-|-|-|
| int_transformer layer | 4 w + 4 h | a h + u(hidden, or shared's) | 2 h + kv_heads + 4 w | | h | 4 h + 4 |
| … with MoE, more | | u(expert's hidden) | 4 w | | | E / 4 + 1 |
| int_general layer | 4 w + 4 h | a h + dense_tiles | 6 h + 4 w | | h | 4 h + 4 + 6 h ([q] + [k]) + 2 ([o] + [d]) |
| … with t > 0, more | | t expert_tiles | 4 w | | | 42 |
| Mamba2, m = heads / 2 | 4 w | 2 m | m + 4 groups | | w | 3 m + 4 groups + 2 |
| int_hybrid Attention | 4 w | 4 h | a h | 4 h + 4 kv_heads | | 4 h + 2 |
| int_hybrid MoE, v = expert's hidden / 256, or / 384 if 256 doesn't divide it | 4 w + 8 | shared's hidden / 256 + 8 | v t | | 2 | 3 t + 6 |

With blockwise, and just then, c is at least 2. With j = i mod 4 and g = i div 4:
- In int_transformer lag 1 has 8 h for 4 h, 2 h + kv_heads becomes 4 h + kv_heads at lag 6 - j, and R has 12 h for 4 h, and (4 c - 4) h more if causal. int_hybrid's Attention has 16 h at lag 2, max(6 - j, 4) for lag 4, and (2 c + 3) h for 4 h in R.
- A causal Attention adds 128 h to G(g).
- If j = 0 < i, A's costs of lag 2 go to G(g - 1), but int_transformer's a h, and those of lag 3 take lag 2. If j = 3, those of lag 3 go to G(g), but int_hybrid's a h and those of lag 6 - j.

**Weights** count tiles of 2^24 (X), 2^22 (Y) and 2^20 (Z) cells. A cost at stage s is in pair max(s div 2, 1). {x / d} rounds up. p and g are those above, one pair a layer for all lines. r is u(expert's hidden) or expert_tiles, e = E / 8, b the bytes of up, and Mamba2 has q groups of 2 o heads.

| block | lag 1 | lag 2 | lag 3 | lag 4 |
|-|-|-|-|-|
| int_transformer layer | | Y p w (1 + 2 {g / 32}) | Z {w / 4} (4 h + 6 kv_heads / 4) | |
| … MoE | | X w (e / 4) ({r / 8} + 2 {r / 4}); Z {e / 16} | | |
| int_general layer | Y p w [d] | Y p w (1 + 2 {g / 32}); Z w {h / 4} [o] | Z 9 {w / 4} h + w {h / 4} | |
| … t > 0 | Z {e / 16} | X e ({w / 8} {r / 4} + 2 w {r / 16}) | | |
| Mamba2 | Y {w / 2} {o / 4}, twice at precision = high | Z 3 q o + 3 q | Z 3 q o + 3 q {w / 8} | |
| int_hybrid Attention | Z w {kv_heads / 4} h / kv_heads | | | Z 2 kv_heads + 3 {w / 4} h |
| int_hybrid MoE | Y w; Z {w / 4} + 2 {w / 2} | Y 3 w; Z {v / 8}; X 5 {e / 16} {v / 2} | X b {e / 8} v | |

At step 384 that MoE has Z {v / 4} and X 5 {e / 16} v at lag 2, and X 3 b {e / 16} v at lag 3.

## The member in an opening
reference/opening.py reads it, and held.py there has each field's name. Masks of a kind that the text lacks are free, and unread.
- *Weights*, by name. This tree's files hold them as signed bytes d_i, with the value the sum of d_i 256^i, so two digits end at 32,639, short of int(16).
- *Words* hold the numbers, private or public, and the helpers. One of more than 48 bits has two parts.
- In int_general, and in Lean's tensors of int_transformer, the experts lie in eight runs, and expert c (E / 8) + j is entry j of run c.
- *Masks.* An axis has a public *room* and a number of *live* entries, the first ones, which gives a size. A *switch* has room 1, and gives a choice or the family. Words past the live entries are in their type, and nothing reads them. Weights have live entries only, but a probe's lie on 8,192 channels, of which the first d_model count.
