# The menu: one function for all models of a class

The class round is the spec hidden (examples/hidden.model), and the class rooms is hidden with length keys up to 8K (hidden-8K.model). The class far is hidden from 8K to 128K (hidden-128K.model), and its section says what has run there. In format IV Maverick and Nemotron Super were committed and proved in round at full size, under one verifier key, and so in rooms. Phi-4 and Granite 3.1 3B were proved in another format alone ([history](../../HISTORY.md#leans-passes)). lean/RUNS.md has Lean's passes. In IV klq passed the 48 shapes of classes/class-1k-round.shapes for hiding at equal scores and bits. Scores were read on builds of other formats, whose logits this tree is built to keep. In IV scores were equal on 2,352 lines of Maverick and Nemotron (1,112 in each class at 1K, 96 at 4K, 32 at 8K), and in V on 2,270, in far on 30. A quarter of these have no bound, and some keys have no such lines (run/RATES.md).

A layer has the *kinds* that the spec offers there, in listed classes all. A model's words switch kinds on, and give its sizes and fitted numbers (spec/HIDING.md, section 6). The kinds are those of functions/ints and functions/super, with their rules, calls and kernels.

## Use
    python3 run/member.py CHECKPOINT [FOLDER] --class CLASS              says whether the model fits, and fills FOLDER/weights (guide/your-model.md)
    python3 -m functions.menu.rules CLASS FOLDER OUT                     plans a batch
    python3 -m functions.menu.ranges CLASS FOLDER OUT                    plans the commit proof
    python3 -m functions.menu.crowd CLASS FOLDER ...                     lists members' shapes for Lean's check of hiding (klq shapes=FILE)

The 48 shapes are those of the 56 models whose sizes fit round, nine of them from recalled configs.

| CLASS | Families | Layers | Slots a card |
|---|---|---|---|
| round, published | ints, super, wide, packed, with round budgets of pages, tiles and words | 48 | 36 |
| rooms, published | as round, for three lengths | 48 | 36 of 1,024, 6 of 4,096 or 2 of 8,192 positions |
| far, published | ints and super, for requests of 2 to 16 slots of rooms' longest | 48 | 2 of 8,192 positions |

look.py says from a checkpoint's config.json whether its sizes fit a class. Keys take their class from the spec (host.py, spec/COMPILER.md), and CLASS is PK/class (the file class.json without its ending), a model's file or an example's name. narrowed.py adds the text's lines to the commit proof, and least.py finds a small member. crowd also takes the texts of members in ints and super, or --least. Sizes below are those of the table's classes.

## Kinds
A kind has its own slots, which are all live or none. The setting cut names the kinds that a layer lacks: their switch is 0 and no word, and their tables, weights, calls and rules fall. Stages and trees stay those of the class with all kinds, which budgets count. Lean's line-up then has "kinds", the depth, and for each layer the bits of its kinds (classes.py, KINDS).

| Family | Kind | Tables |
|---|---|---|
| ints | block | attention (turning by the word "turns"), both norms' words, dense neurons, the stream's rest |
| | plain, experts | the block's inner table; with experts also the router, the share on the input and the routed neurons |
| super | layer | none |
| | state_space, through | Mamba up to its scan, or a copy of the stream |
| | narrow, wide | Mamba's x, gate and cut |
| | attention, experts | the second block and its cut |
| | two_bytes, three_bytes | the experts' latent features |
| gained | block | a layer of functions/gained, if the class has this family, which no spec gives |
| wide | block, plain, experts | as ints, with the wide shape's windows, joined heads, floors and constant channels; experts are ranked, and each chosen one has its neurons |
| | q, k, o, down | the words of a further norm; o and down also have a second matrix |
| | identity | none: the code is that of the layer before |

*Once:* one family; in each layer one of block, layer and identity, within the family; each kind has just one of its parts; the first layer is no identity, and only identities follow one; a live kind's axes aren't empty.

## What is common
- **The stream's code**, 14 bits, hashed. x and the features are the family's forms of it. The kind that is on pins it.
- **The ends:** 2^18 tokens with a bit for the unused, margins of 32 bits, and a nat of 2^21 by the word "gain". The head reads up to three bytes a channel. The safeguard's lines cover the public bound.
- **Axes.** An axis with a public bound is the slowest part of its split, is one object for all tables, and lies in chunks only. Channels come in 512s, key heads of ints in 4s, neurons in 128s (ints) and 256s or 384s (super). A class may count dense, routed and shared neurons in parts of equal size, on two axes. Neurons that don't fill a grain are padded with zeros. super's width must fill it, and its latent row is the class's.
- **Tables** have all tokens (or spans) along, a power of two of slots or 12, and at most 256 rows.
- **Scores** lie in the folded triangle (folded.py): S rows of S / 2 + 1 tiles.
- **Experts** are numbered up to the bound. A one-hot digit has slots for its whole bound, and a rule puts its one among the live.
- **Stages.** A table waits for all that read it. Hashed tables of one root close together, and the start has a root of its own. A class may prescribe the experts' totals, which super hashes.

## Words
ints: those of functions/ints/frame.py, with its limits. super: counts, and the epsilons that aren't weights. A block's eight words keep are equal, a group's epsilon is at least 2^20, and a token picks at most 22 experts (24 in round). ranges.py shows their limits, and bounds lines by the live sizes: a line on more inputs than Super's is shorter.

wide: those of functions/ints/wide.py, but that a model has two tables of angles, and a layer picks one or none. broaden.py gives a converted model this form at its own sizes, and classes.as_frame tells the converter the width.

**Angles** (angles.py, with the key "fixed": W, the least window, 1,024 in all classes but toys). Signed words, for ints on C and for wide on (angles, parity, C): within_cos and within_sin on pos, step_cos and step_sin (48 bits, unit 2^-46), span_cos and span_sin on the spans (47 bits, unit 2^-31). With B = within, z = B[1], b = within_cos[0], A = span and complex products, the commit proof shows, without a switch: 0 = b (b - 2^46) = within_sin[0] = span_sin[0]; and, in so many limbs of 7 bits, 2^6 span_cos[0] - b (8), |z|^2 - b^2 + 2^48 (7), 8 (B[u] z + 2^45 - 2^46 B[u + 1]) for u < 31, 8 (B[31] z + 2^45 - 2^46 step) and 8 (A[s] step + 2^45 - 2^46 A[s + 1]) (7 each), and A[s] B[u] + 2^76 - 2^77 table[s, u] (11), each for cos, then sin. Each is a floor, so a table follows from z and A[0]: a pair turns, with |z| within 2^-45 of 1 and an amplitude of at least 512, or is 0. angles.py makes words and tables from integers, with the z nearest to the model's turn; for 2 to 4% of bases an entry is 1 off the rounded one.

**Windows** in wide. With F = (2 M + G + 2) div 3, M the limit of scores and G = 2 x 2^low of exp: far (F - far) = 0; far[d, e] (F - far[d, e + 1]) = 0 for e < 63; far[d + 1, u] = far[d, 32 + u]; far = 0 at the distance min(W, longest) - 1. The bounds on far_most give F - 2 x bound >= G, so a layer sees all, or a true window from W on.

**The class rooms** has round's kinds, curves and tiles. In ints and wide the multiplier that divides o has three more bits (one for each doubling of the length, picked among three forms on 50 seen texts), a row's totals are wider, and the commit proof shows a floor under o (18 on the flattest row of 8,192 keys, the bar of statement/FIXES.md). So their logits differ a little from round's at all lengths; super's don't. One converted folder serves both classes, unless o lies under the floor. Angles, distances and bounds are made for 8,192 rows, shorter keys read the first spans, trees close as under the longest, and all texts have the context 8,191, since the last row is shut (spec/ENDS.md, section 6). The head takes 16, 4 and 1 slots a turn. exp ends 16 octaves under a row's top. One list of about 30.3 M words, under a bound of 2^25 and numbered by size and name, has the labels of all three lengths, whichever keys are made; a member's follow from its masks. Each batch ties the whole list, and the commit proof tests all labels, with one more bit of work. The rules end in "finer 1". Pages for tokens: 576, 1,024 and 1,664, with 24 hashed; for spans 1,280 and 384. Each length has its own matrices and price of a byte (classes.py). RESULTS.md has sizes and bits.

## The class far
Its rooms take requests of 16K, 32K, 64K and 128K tokens. A batch has 16 slots, and a slot holds one *chunk* of 8,192 positions. Weights are laid as in rooms. The family wide is off.

- **The deal** (deal.py) is public. A request of n chunks lies on n / 2 cards, each with chunks j and n - 1 - j, so all cards have n - 1 pairs of a chunk with an earlier one. The ends are spread (spec/LONG.md, section 11), and one map of spans moves the embedding, the probes and the head's input (long_ends.py).
- **Attention** follows "Past a chunk" of functions/ints/FUNCTION.md with live = 22 and finer = 5. Segments have 2,048 keys, but a request's first chunk is one for its own rows, and in super every row's own chunk is. ints has the class's curve. super has its own, with steps of 2^17 and weights that fall as the curve does. In both the divisor has these five bits more on rows that see several segments, which goes by position. On a request's first chunk both are built to be the attention of rooms bit for bit, but for the factor on queries in its last row, which tests/far_first.py and far_first_super.py show on toys alone.
- **The kind far** of a layer has the tables of earlier chunks, in *pieces* of two segments (far.py, far_super.py). In ints a block is near or far, a far one doesn't turn, and 32 words scale the queries of layers that don't turn, by the chunk of position + 1. In super every attention block is far.
- **Far ticks.** Four layers form a *group*. After it, public ticks close piece after piece, each for all four layers and both families, in pages for one layer. The labels are built to hide which layer that is, or that there is none. The tables of q and k wait for these ticks.
- **Mamba** goes by groups, one on each card, at all tokens of the batch (scan_far.py). The sums of x, B and C, z and the step cross as stored copies, and o comes back so. The walk's ages have up to 17 bits, its depth one more bit, and an edge four digits. Two settings make the walk finer than in rooms, by one rule for all tokens, blocks, heads and members. With lower = 1, decays and weights count eight octaves further down, to 2^-25 and 2^-14: four octaves with a factor that is four bits shorter, and four by their means (gadgets.Lower). With scan = 4, near and far read four more bits of the total, k is multiplied by 16, and y is cut at 2^34. So short texts too get other logits than in rooms.
- *Once:* the facts of rooms, and that far layers don't turn, that each whole group of ints has one (aligned groups: up to three last layers need none, six in a row may lack one, and super needs no attention), that the words on queries are Llama 4's table or all 2^11, and q's bounds under the largest.

exp ends 15 to 16 octaves under a segment's best key (16.2 to 17.4 in super), where fastest has 16.6 to 17.7. So results past 8K differ from fastest's, and WHOLE.md's bounds on dropped keys don't carry over. By a count from bars that no key tests, later keys without weight hold up to 29% of what the others hold and 1/16 of the best key's weight (in ints 7% and 1/32). No theorem joins these to keys (lean-spec/ ties those of ints to members), and what faint keys move on made-up rows is unread. Lean's bars on the walk's tables, apart from keys, are 1/64 and 2^-22 on decays, 2^-11 on weights, at all rows, where the tables go to 2^-25 and 2^-14. No theorem shows the scan's four finer bits: what a row reads keeps a bar of 1/31 and five steps a key, which isn't summed over keys, and they are measured only.

Mamba's buckets keep their sizes (functions/super/FUNCTION.md), so slow heads have coarse weights: in a replay of a variant, on two seen texts, in the 7% of heads whose outputs were most off, up to a fifth of the exact weight lay on tokens with weight 0 at 128K, and two fifths just past 8K. Heads at their floor have more. The two settings were picked on these texts (a book with planted lines and a made-up table; the number of variants isn't recorded), in a variant § that has them only past the first chunk ([history](../../HISTORY.md#hidden-past-8k)). There, in an emulation with only the walk in integers, gaps from float32 were 0.81 to 0.90 times those of PyTorch's bf16 from 28K to 128K (mean and 99.5th percentile, one try), and up to 2.1 times without the settings. The prover's calls for § read 0.86 to 0.97 there (mean 0.90 to 1.01). A step held at 2^-26 has weight; in § two heads, whose sums hardly count, had 1.2 and 2.2 times their exact total. The join's other settings, work and prices were set by hand, and budgets follow the two members' sizes.

The protocol's steps are those of rooms, with their own work and bits for positions (classes.py). One line is added: the setting read_at_join reads a paged copy's rule coins when the copy joins, so that the audit tests their age also in members whose kind is off.

Giving a card an early and a late chunk, and fetching keys and values ahead of attention, is Llama 3's context parallelism (2024, section 3.3.2). Striped Attention (Brandon et al., 2023) evens the load by another deal. Crossing by groups is like DeepSpeed-Ulysses's all-to-all by heads (Jacobs et al., 2023). Scans in runs are parallel prefix sums (Blelloch, 1990).

**What shows:** the room; chunks and segments; that the layers of a group which see earlier chunks have 40 heads at most in all, and that other attention stays in its chunk; budgets close to the two members' needs; eight groups in Mamba. Of public models this leaves about Maverick and Nemotron Super. Time shows the member, and so can the revealed bits (unclear read 20 against 0 of 1,098). Weights can mute earlier chunks. The ID is another than those of round and rooms, and Lean's line-up is "menu far". classes/class-far.shapes has the two members' shapes.

| length key | to16K | to32K | to64K | to128K |
|-|-|-|-|-|
| places | 8 | 4 | 2 | 1 |
| bits by the audit, with commit proofs, links and twin: worst round; in all; without work | 129.1; 120.7; 99.3 | 129.1; 120.4; 98.9 | 129.9; 120.4; 99.4 | 129.9; 120.3; 98.7 |
| in all, by Lean's count; without work (least) | 121.0 | 120.6 | 120.7 | 120.5; 98.7 |
| proof, MB; at most, counted | 26.75; 26.81 | 29.71; 29.78 | 34.98; 35.05 | 45.15; 45.24 |
| seconds to prove a batch: Maverick; Nemotron | 19.0; 13.7 | 23.1; 16.8 | 31.1; 23.4 | 50.2; 38.1 |
| Maverick's gap to float32 §; over vLLM's bf16's, and on the mean | 0.106; 0.89, 0.79 | 0.112; 0.83, 0.75 | 0.126; 0.92, 0.78 | 0.116; 0.77, 0.69 |
| Nemotron's; over PyTorch's bf16's, and on the mean | 0.120; 0.95, 0.94 | 0.126; 0.91, 0.92 | 0.144; 0.93, 0.94 | 0.135; 0.94, 0.92 |

**What has run.** This and the table, but for gaps, are of format IV, under its keys and commit programs (the new keys have one batch a length and model, by hand; under V's each model has commit proofs and two batches a length by hand, of which klv and the verifier took one, with IV's scores on 30 lines and, on quiet machines, about its times; RESULTS.md has the served calls). At full size klv accepted 25 batches by hand, on both models, with commit proofs and links (on the same copy, with batches behind them at 16K alone), and an earlier tool (thin) 69 more (54 of these 94 on trees of the weights that a build of III made, sealed anew). No proof was refused (32 of the 86 given replies that klv read lay over limits set by hand; lean/RUNS.md), and klv took 126 served batches too. Times are of one start a key, on replies that weren't the model's own. Commit proofs take up to 6.5 MB and links 3.9 (counted). Rows marked § are of that variant. run/ROOMS.md has the rest, and spec/LIMITS.md, "Machines", the checks of memory.

**Accuracy.** The gap is that of ../planes/WHOLE.md, at the 99.5th percentile, on the later half of each length. It was read with bars set ahead, in one try, by the prover's calls without proofs, on prompts of English books, reports and code that don't hold the two texts above. Both met the bar, that no band is shown coarser than bf16, on builds of other formats, whose logits this tree is built to keep. All texts were then proved in format III (29 batches).
- Maverick was read in §, where its compared outputs were equal: 43 texts in their tenth use, 12 of them past 32K, under the keys for 32K and 128K alone. Sums of what ran weren't filed ahead, and a planned test of the tool wasn't run. Of two setups of vLLM the harder one counts. The upper end at 64K is 1.03 (90%; near 1.05 at 95%), and code there had 1.4 to 1.5 times bf16's gap (mean 1.1; 3 texts). By the mean, single texts had up to 1.25, and 1.49 under 8K. Against vLLM's FP8 the gaps were 0.46 to 0.52 (mean 0.43 to 0.47; that code 0.87).
- Nemotron is level with PyTorch's bf16 or a little finer, on texts in their second use, after their totals in § were seen. vLLM's wasn't run; up to 8K PyTorch's gap read 1.00 to 1.04 of it. The row is of 6 texts under the key for 128K, with upper ends up to 1.03 (95%). From 4K to 8K these read 0.95 with ends of 0.74 and 1.13, which decides nothing, and under 1K nothing was read. On 12 others, under the key for 32K, it had 0.86 to 0.97 (mean 0.89 to 0.95; upper ends up to 1.05, so from 4K to 8K only within 10%).
- Replies, chats, other languages, crafted texts and recall are unread. Short requests are built to get the function of rooms in ints, and in super one with the finer walk; the limits below hold for both.

**Idle code.** far_wide.py, far_model.py's Turning and arms of far.cu and far_project.cu (joined heads, losses by distance, a second turn, scores without cells) serve wide past a chunk, which no class offers. Only tests on toys reach the Python (tests/far_first.py with a model of wide), and the arms have never run on cards. So idle are the steps for a class in which only some rooms serve wide (classes.shut_out). So are the forms with only one of lower and scan. scan_far.py's FarSuper serves tests/super.py alone. The folder needs functions/planes.

## An open program
With is_open, the same code plans only the model's kinds, at its sizes and with public words. It gives the words and the calls' arguments, the Python model, and the checks of plan/check.py, unique.py and forced.py.

## A new kind
A family (kinds.py) lists its switches, its parts, its weights and its forms of the code, and writes a layer into the next stream. A tensor of another kind enters a product through local(). A rule that must hold where one of its terms is off names its axes (on=).

## Limits
- The commit key names the model's text and the layout (spec/LANGUAGES.md, section 4), which covers W. W is the digest of the list of words, which a first pass finds and numbers by size (the largest first) and name, and which names a page's label by its form, whatever the slots. The class's name H, in programs' first lines, covers its settings, but for slots, layout, memory, prices and the safeguard (slots, packed, at_once, fewer, room, engine, safeguard), and the constants in its families' files and angles.py, with the floor under o. tests/formats.py holds the digest of these constants to the generator's number.
- The commit proof doesn't bound the stored digits of ints' two sums. member.py refuses a model that could pass them, so such a model loses proofs, not soundness.
- The GPU prover takes less than the public bounds: in ints and wide at most 5,632 channels and experts in eights, in super groups of 2, 4, 8 or 16 heads, and of words and curves only the forms that the converters write. look.py refuses most of the rest; under settings by other means some batches fail.
- Listed classes leave angles, amplitudes, windows' lengths and scales free, and crafted weights keep a bias by position (spec/ENDS.md, section 9).
- Whole slots (but past 8K, where there are no others), a classifier and a judge aren't offered.
- A head must keep all logits under 991 nats for any input, which Llama 4 Scout's doesn't.
- Requests have at most 1,024 positions, with the safeguard's question, or 8,191 in rooms, whose members must keep their own rule up to there and fit the pages of all lengths: 40 of round's 56 do, by sizes (35 shapes, classes/class-rooms.shapes). Nothing ties a commitment in round to one in rooms, or either to one in far, which takes up to 131,072.
- In rooms faint keys can move 13% (ints), 11% (wide) or 4% (super) of a made-up row of 8K. It was scored once, on Maverick, without proofs, and had three times round's gap on one set of Python (guide/performance.md).
- Widths of tables, norms' targets and super's latent row come from Maverick, Phi-4 and Nemotron Super.
- No test compares time, memory or files across families. Pages are untested with bundles, one card and coded tables.
- Labels of pages lie among the model's words, so another length or budget of pages is another class and commitment. The audit sees only the kinds that a model's program has: audit models that have all kinds between them.
