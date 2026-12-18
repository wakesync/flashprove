# Derive

Derive turns a spec and its parameters into programs (statement/derive.py). It reads the texts, the files that they name and this tree's constants, and no name, example or list of digests but the three that give circuits and labels to listed programs (MACHINE.md, section 13). It walks the text block by block, runs the planner, and hands the result to Lean's check, whose no ends it without keys (but for toys and --unkept). What is refused on the text is in TAKEN.md, and guide/your-model.md says what has run, also of specs that another AI system wrote without sight of the generator.

| model | programs |
|-|-|
| int_transformer with range_check = keygen | functions/ints, past a chunk functions/planes, with all numbers in the programs |
| other models and unions in integers | a *frame*: a class of functions/menu, with the families ints, super and wide for the three schemes (section 4) |
| bf16 | a bounded shape of functions/exact |
| bf16 with chunked | the layout and commit program of functions/far, and batches by softmax |
| bf16 with Mamba2 or latent | a bounded shape of functions/hybrid |

Frames and shapes are sized by the text's bounds, and commit sizes, choices and numbers as *words*. The commit program holds these to the text: in frames bounds and choices by the lines of section 2, require lines by budgets, and each public value by an equality; in bf16 by pins on d_model, eps, used_tokens, kv_heads, kinds, tables and top_k, with other sizes read at their bounds. A public architecture is a class of one, and runs at a class's speed. The constraints of each kind of block are written by hand, once for each scheme and road.

## 1 Views
A *name* stands for the sum of a run of words: mask/query is the number of live entries, mask/layer3/ints/plain a switch. NAME@j is entry j of the run (of far: the entry for distance j), and NAME+ is NAME + 1 - NAME@0. A *bit* is a name, or !NAME for 1 less it. Each family of the frame has a *view* (statement/views.py): a model in the words of its scheme, with the frame's formats, shifts and curves, and these further values.
- count(unit, masks, most, least): unit x the product of the masks, from least (unit, or 0 for top_k in int_general) to most where the place is live.
- cases[(bit, v), ...]: where the place is live, the frame makes just one of the bits 1.
- free(place): committed numbers, which read as private.
- once(home, v): v, on words that all layers share (tables of angles, temperature, norm_eps).
- stack[(bit, v), ...]: the places for layers. The live ones come first, and the first is live.

The free places follow. [a, b] names the masks on their axes, outer first; other axes are full. L is layerI/FAMILY.

| scheme | field: place |
|-|-|
| all | used_tokens: head/unused; Head.scale: model/gain |
| int_transformer | q_scale: L/q, pv_scale: L/o [query, head0]; k_scale: L/k [head0]; score_scale: L/boost; out_scale: L/weight; residual_scale: L/keep; eps: L/inner_eps, L/outer_eps; residual_gain: L/gain (Embedding: start/ints/outer_eps, gain); gate_scale: L/times, down_scale: L/counts, coefs: L/silu [dense, dense_groups], of the expert L/routed_.. [routed0_groups]; rotation: model/ints/turn, that is within_cos and within_sin at row 1; amplitude: model/ints/amplitude, that is span_cos at span 0 |
| int_hybrid | dt_scale: L/step_scale, gate_scale: L/z_scale, state_floor: L/floor [group, member0]; router_scale: L/router_scale, gain: L/expert_scale [expert]; out_scale: L/shared_down_scale [d0]; residual_scale: L/X_keep (eight entries, which the frame holds equal), eps: L/X_least, for X = wide_out or out by precision, o, shared_down; Embedding's eps: model/super/start_epsilon; norm_eps: model/super/group_epsilon. Those under L are small tensors among the weights |
| int_general | as int_transformer, on its own masks and under start/wide, for the fields that it has (rotation and amplitude take no pin), and min_rms: L/.._floor; pair_mixing: L/join, weight: L/X_weights, norm_groups: L/X_together [wide_head0]; eps, target, Scale of a further norm X: L/X_eps, X_target, plain_X; parallel: L/aside; tile_scale: L/loudness; logit_bias: L/bias, selection_bias: L/bonus [wide_expert]; logit_offset: L/lift; sigmoid_rank_weight: L/by_sigmoid; routing_coefs: L/rule, with a last row of 0; mask: L/far; bias_block: model/wide/last |

Cases go by the switches of kinds (plain, experts; state_space, through; attention, experts; wide, narrow; two_bytes, three_bytes; q, k, o, down; far, near) and by the words turns, heats, still and pick@j.

## 2 Matching
The result is a list of lines, without repeats (statement/narrow.py). A *gate* G is a list of bits, which are multiplied.

| line | constraints |
|-|-|
| word NAME LO HI | a further committed word with these limits |
| off G | G = 0 |
| one G P1 .. Pk | G = P1 + .. + Pk |
| same G A B | G (A - B) = 0, for products of a number and names |
| most G N A | G (N - A) is the sum of limbs of advice |
| lever tokens model/head G n | G (unused - [the token's number >= n]) = 0 |
| lever pin PLACE G c1,..,ck,x1,.. | k is the number of masks, or 1. If the c are 0, G (x - x1) = 0 on all live entries x. Else G (mask_j - c_j) = 0, then G (x - P) = 0 on live entries (in int_hybrid under the block's switch), where the public table P has the numbers in rows on the live corner. A word of over 48 bits has an equality for each part |

enter(g, h) is g with h behind it; if h is a switch, only picks, state_space and through stay, since a switch implies the others above it. match(s, v, g, path), for a value s of the text and a value v of the view, gives lines or *fails*. Paths grow by each key, index, /cJ (case) and /aJ (alternative). The first item that applies:
1. v is closed or free, and s is its reading: no line.
2. cases: each j under enter(g, h_j). One that fails gives off enter(g, h_j). It fails if all do.
3. A choice s: those that fail are dropped. None left: fail. One left: it, under g. Else words path/pJ, one g of them, and each under its word alone.
4. once: s is public, or a variable, whose value is matched. A home has one variable, and a variable one home; tables of angles take homes in the order of the text. A variable with a choice of sizes counts so where the masks are the model's.
5. count e: s is a number, a bound or a variable, within least and most, in multiples of unit (a unit of 384 takes numbers alone). A number n gives same g e n. If the step is unit and all places of s read one e, then with one mask M an upper bound B < most gives off g M@(B / unit) and a lower one A > least off g !M@(A / unit - 1), and with more masks and A = least, B < most gives most g B e. Else a word X (model/spec/var/fJ/NAME, or path/n) from A / step to B / step, and same g e step X.
6. free: a public s within the word's range (an amplitude's entries from 2^31 on) gives the lever. theta is first replaced by its turns, an amplitude a by 2^31 a (64 equal multiples of 2^31 count as that integer), and a gate_scale s by 96 / s - 1. An array wants its shape; the inner mask follows from kv_heads, the outer from groups, and groups of neurons lie in the fewest parts (66, 72, .., 96 groups are refused beside require lines). Pins on wide_group and wide_expert have off g !MASK@0 ahead, and are refused, as all public numbers of experts and router, where top_k may be 0. bias_block = n gives off g !mask/d0@n and off g !model/wide/last@n. With F = 11,456,042,155, mask = causal gives (past 1,024 rows) same g far@(rows - 1) 0, and a window from a to b same g far@(a - 1) 0 (if a is over the frame's least) and same g far@b F.
7. stack: v * [layer] from A to B gives off g !live(A - 1) if A > 1, off enter(g, live B), and each place i < B under enter(g, live i). A list of n has A = B = n, and its places stand under g. by_layer is read at the place.
8. Constructors of one name and lists of one length, part by part.

The whole goes by the frame's families, under mask/start/FAMILY/family. One without a family of the text is off. Family J of the text has the path model/spec/fJ, and several of one scheme are picked by words model/spec/cK/pJ. So a public value binds just in its family, at live layers and in the chosen alternative. A spec is refused, with the field's name, if a family or any single alternative fails. The listed classes give only upper bounds, and no word. tests/narrow/cases.py has the cases on which Python and Lean (kld walk, which compiles them; klv narrow only reads them back from a line-up) must print the same lines.

*In the program* (functions/menu/narrowed.py). Levers under model/ and start/ follow the model's own facts, a layer's levers that layer's, and then come the other lines and the require lines (semantics/class.md). Equalities on words are identities, and those on weights rules. A line but word and one falls away if its gate has the switch of a kind that isn't laid (section 4). No batch program changes. klv's line-up has the lines, which Lean compiles again from the text.

*Members.* The provider's words follow by walking the lines with its masks, switches and numbers, along the first alternatives that hold. held.py then tests all constraints on words and weights, but leaves files over 2 GiB to the proof, and prints the reason ahead of any commitment. member.py writes a filled member's text with all its numbers. Python refuses a spec if it finds no member whose sizes the frame serves (least.py; the search is bounded, takes minutes on wide specs, by count up to hours, and can miss), or if that member's words can't keep the ranges with matrices of zeros (sample.py). Unless all lines are upper bounds on sizes, all kinds are laid and there are two layers or more, the batch's copy of the layout ends in a line with these words, from which Lean's check of hiding starts; the commitment doesn't name it. The samples of a class's audit have all kinds in all layers and needn't be members: the audit tests that each identity of the spec has its challenge, and on members also that it holds.

*Limits.* Lines only narrow, so the frame's argument for soundness serves all specs that compile (argued; an unlisted frame is a further program). A public number that was fitted to a model names that model, and narrows its private neighbours through the ranges. A number is public or private at each place; one private number for several places is offered at homes alone. No line says that private numbers are near a standard curve, rotation or epsilon, or that lines carry no bias: to fix a curve, write its numbers. The embedding has lines for unused tokens too, among them the start token's, and these are weights. A class with a public HeadNorm whose factor passes 2^16 has no sample that Lean is known to take. Proofs with pins have run on CPU toys, and for two specs on eight cards, on drawn weights (TAKEN.md, section 1). That a key's programs have the spec's constraints rests on Lean's check (section 3; listed files: readable/).

## 3 What Lean checks
klv keep reads the key's file spec and the files that it names, derives its own list of rules, holds the schedules to it, and tests the heads of the commit texts and the layout's room for members. With a random oracle the planner isn't trusted for soundness of kept keys; with BLAKE2b it is trusted to write no schedules that compute the hash (LIMITS.md, "The argument"). No theorem says that its output passes. lean/CARDS.md has the statements, lean-spec/CLAIMS.md and guide/what-is-proved.md say how far they are claimed, and lean/RUNS.md which keys have passed. Clients' listed files pass no keep (readable/README.md). keep, klv seal and klq (or klr) together give the indexer's check; index runs klq only with --hiding. Shapes are shown alike only for a list (index --crowd), which a site doesn't publish. Nothing bounds the distance to a function on real numbers.

## 4 Frames and shapes
functions/menu/host.py makes the frame from the model's block alone.
- **From the text:** the families, Λ places for layers, each with the kinds of blocks that some family offers there (and identity at place 0 and from the least depth on), the most top_k, the step of experts' hidden in super, vocab, and by context the form: one length of 1,024; 1,024, 4,096 and 8,192 rows (the last one shut); or chunks of 8,192.
- **Budgets** are pages by stage, rows of tiles by tree, and words. With require lines they are these numbers, rounded up, and a key takes the line that serves its length (TAKEN.md). Without, each place counts with its largest form, and the audit's samples fit too. No class is cut: a spec that is too large is refused with the size, and fp lower writes require lines.
- **Fixed:** formats (classes/formats.json), the rooms of all axes, among them the stream's 8,192 channels, and the pages for spans.
- A spec is refused if no member is found whose sizes the frame serves (section 2).
- **Tried,** up to [V](../HISTORY.md): Lean kept about a dozen unlisted frames of up to four layers and 32K, most by close builds of its programs and without index records. TAKEN.md, section 1, has those that ran on cards.

In bf16 the shape has the bounds as sizes (statement/floats.py), and a menu of the text's pairs of pos and temperature (statement/FIXES.md). Lean has kept only some sizes (functions/exact/FUNCTION.md, Limits). Public architectures in bf16 ran on GPUs with made-up weights alone, all but one under test keys (TAKEN.md, section 1); in a variant Lean's programs kept three layers of Maverick once, without proofs ([history](../HISTORY.md#planning-keys-and-other-steps)). The bars on scores were read on listed specs alone (ENDS.md, section 3).
