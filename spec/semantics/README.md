# What a spec computes

Parts are from Alessandro Chiesa, Giacomo Fenzi and Guy Weissenberg ([CREDITS.md](../../CREDITS.md)).

A spec (../LANGUAGES.md) names a function on integers or bf16 numbers, or a class of such functions. Lean's eval (lean/KL/Eval*.lean) is its definition. These pages print it, with all roundings and saturations, and reference/ runs it. No word means a function on real numbers.

| page | |
|-|-|
| int_transformer.md, int_hybrid.md, int_general.md | the three schemes in integers |
| class.md | what their framed models share: sizes, ends, angles, require lines |
| bf16.md | the scheme bf16 |
| bf16_long.md | its rounded scores |
| bf16_mixed.md | its Mamba2, and MoE with latent |
| constraints.md | score and bits |

The field numerics names the *scheme*, and in a scheme a word is one function. Numbers on these pages and in their JSON files are constants of the scheme. The fields constants and scales only say where a model's values are written (../MODELS.md). A model runs embedding, the blocks of its layers in turn, and head.

**Values.** A *public* value stands in the text or in a file that it names, and programs hold it with equality where its place is live: in its family, under the depth and in the chosen alternative. A *private* value is committed: all weights, and what the text marks private. The *members* of a spec are all choices of private values that keep formats, ranges and require lines, and a proof says that the commitment fixes a member, whose function gives the revealed values. Ranges may tie values to each other, also over layers, and read the bounds of the text. Public numbers can leave no member, which check finds only in part; then no commitment is proved.

**Notation.** x >> k and x div n round down, mod is never negative, round(x, k) = (x + 2^(k-1)) >> k, isqrt is the root, rounded down, and [..] is 1 or 0. Sums and products are exact unless a rounding is written. int(b) is -2^(b-1) .. 2^(b-1) - 1, uint(b) is 0 .. 2^b - 1, bytes(n) is -128 u .. 127 u with u = (256^n - 1) / 255, and range(a, b) has both ends. A *row* is a token's position t, and a *line* a row of a matrix. Λ is the greatest depth that the file admits, over all its families. Rows, layers, heads and experts count from 0, and ties go to the least number.

**Versions.** The number in a digest's tag (../LANGUAGES.md, section 2) names these pages. It rises whenever a text, with the same files and private values, gives other logits, scores or bits, or has other members.

**Limits.** That the programs accept just the members is tested on toys, and ../../guide/what-is-proved.md says how far theorems show it of Lean's own definitions. eval has its tables as literals, which theorems tie to the rules that Lean checks. No theorem ties pages, JSON files or reference/ to eval: runs on toys compare reference/ with it bit for bit (tests/lean_eval.py; lean_tables.py does so for tables, noise, scores and costs, and ranges*.py for ranges; they have met passes up to 1,536 tokens and single layers at real widths, on made-up weights, and no whole listed model), and where they differ eval holds. The pages speak of texts that check takes; on others eval may have no member, or another value. This tree's provers serve fewer members than the programs take (../TAKEN.md). ../ENDS.md, section 9, says how far members can lie from common networks.
