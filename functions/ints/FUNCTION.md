# Llama 4 in integers

F is fixed by committed weights and public *settings* (scales, shifts and curves). model.py computes it, rules.py proves it, and convert.py makes weights and settings from the released model. In fastest the settings are the numbers of the spec and its files (statement/fitted.py). spec/LIMITS.md says what has run. All reads below are of builds of other formats (HISTORY.md), whose function up to 8K this tree is built to keep. In format IV scores were equal for fastest on 863 lines in whole places (623 at 1K, 152 at 2K, 64 at 4K, 24 at 8K), and for hidden on 2,352 lines of Maverick and Nemotron (1,112 in each class at 1K, 96 at 4K, 32 at 8K), and in V on 584 and 2,270. Below, x >> k is floor(x / 2^k), and round(x, k) is (x + 2^(k-1)) >> k.

Nearly every table holds the binary digits of one exact number, and a rounding reads the upper ones.

## Four devices
**Clamp.** clamp(y) fits y into b bits by holding y >> (b - k) to 0 .. 2^k - 1 and keeping the bits below. What it takes off is laid as a signed *excess*. Two entry rules allow a negative excess only under k zeros and a positive one only under k ones, so every integer has one setting.

**Features.** The input n of a matrix is given to it as bytes f, each a fixed affine form of n's bits (settings.py). A line of weights is any bytes w, and the *sum* is f.w. The settings choose among four codes:

| code | inputs | bytes | used by | input's rms | the weights act like integers of rms |
|-|-|-|-|-|-|
| TWO | one of 10 bits | 2 | q, k, v and the head; gate and up of layers 0 to 43 | 91; 108 | 105 |
| THREE | two of 9 bits, half a row apart | 3 | gate and up of layers 44 to 47 | 59 | 60 |
| FINE | one of 11 bits | 2 | recipe "twelve": gate and up | 216 | 115 |
| FINEST | one of 11 bits | 3 | recipe "twelve": q, k and v | 190 | 300 |

The features lie close to a line or a plane, where the weights' bytes reach a much finer grid than single bytes do, while the product stays one byte product.

**Curve.** An integer is laid as low + 2^b (above + over - below - under). The flags above and below exclude each other, and over and under are 0 without their flag. Each further plane is a *gate*: the upper bit of a form on earlier planes that stays in 0..3, by the entry rule "form - 2 gate is a bit". So every integer has one setting, and the curve's value is a public affine form of it. exp and the sigmoid are curves.

**Cells.** exp may instead be laid in cells (cells.py), with about half the planes beside the digits. A *unit* is 2^cell, about half an octave, and the window has W units. An integer from 0 on is laid as gap + 1 + 2^cell (W - top - the sum of length x code plane). Past the window the code is 0. In it, each cell has a code of its own, which clears gap's upper planes and *pins* some of the five above a unit; the others are free, so a cell is 1, 2, 4 or 8 units wide. One entry rule says all this: a sum of products of code planes with code planes and with those five, which is never negative, and is 0 just on the cells and on the code 0. The planner tries all its settings. The plane top marks the integer 0, and gap's last plane a later key. The coarse form reads the code alone, and the fine one also the upper six planes of a unit, the five, top and any gates.

**Steps.** A number is laid as a count of steps in each of a few *tiers* (the setting stages), and what is left. Unless a tier is full, the next is empty and less than one of its steps is left. A negative x has a sign and the planes of -1 - x, each turned over. So x is a form, every integer has one setting, and "plane - sign" is an odd function of x. SiLU is x / 2 plus an even function, which the product of two odd forms follows: b is its slope, and a is x less a lag. So s = a b + v, with an error of about 0.1% of a usual gate.

## The model
**Norm** of an exact row V. Let L = isqrt(|V|^2 + eps) + 1 and m = floor(target / L). Then

    code = clamp((m V >> shift) + 2^(b-1) + 4),   n = (code >> 3) - 2^(b-4),   x = 2 code - 2^b - 7.

n is the next matrices' input, and x is the same in sixteenths. b is 3 more than the code's bits. Between layers the stream is carried as x and a row word, carry = min(round(gain L, 32), 2^24 - 1). The first V is the token's embedding, and a logit is a sum on the last norm's features, rounded down to 2^-10 nats. A *fine* head has weights of two digits and reads (x + 3) >> 3 instead.

**Attention.**
1. At position 0 the sums of k and v are weights of their own, since that token is always the same.
2. q and k are round(scale x rotated sums, shift), with a scale for each pair of coordinates and a table of integer cosines and sines, which is public, or else committed. v = clamp(round(sum, shift) + 2^(b-1)) - 2^(b-1).
3. A score is q.k exactly (times boost, if that is set), and top is the largest of its row. A key's weight P is the product of two forms of the curve exp at top - score - 1: a coarse one, in eight steps and 0 above the window, and a fine one within a step.
4. o = round(m x (sum of P v), shift), where m is the integer nearest to scale / (sum of P), with a scale for each head.
5. V1 = carry x + weight (o Wo). Its norm feeds the neurons.

**Router.** The expert is the first with the largest x Wr, and share is the curve sigmoid there. Its input is round(share x, 4 + the share's bits).

**Neurons** come in groups of 128, sorted by size. A group has a gate scale and its own forms a, b and v, for all experts alike. With s their value at (gate scale x gate sum) and u the up sum, h = round(s u, shift). The layer ends in the norm of V2 = keep V1 + the sum over its halves of weight (h Wd), in which the last group counts *loud* times.

## The default recipe, "ten"
Wd has 10 bits, Wo 10 (9 in the last four layers), the router 15 and the embedding 23. The embedding needs so many for a chat's header marker, a tiny line to which every token attends. No weight is fitted on text: their rounding uses moments from random token numbers (measure.py). The recipe, with SiLU's tiers, was chosen on chats written by Claude, but its boundary at layer 20 on other test rows (spec/LIMITS.md, "The functions").

**Up to 8,192 positions.** "ten" is served with the step *longer* of cells.py, which changes settings and no weight. o's scale and shift have three more bits, so m is as fine on 8,192 keys as it would else be on 1,024, and o keeps its planes on every text. k is scaled by 29/32 and exp is laid in the cells of wider.json, so a unit is 0.55 octaves and the window ends at 17.7 in place of 16. Angles, bounds and the row words' widths are made for 8,192 positions at all lengths (the planner's *turns*), so keys for shorter texts prove the same function under the same commitment. The cells have two more planes, and k's remainder five.

The *gap* is the 99.5th percentile of the largest difference between F's next-token probabilities and float32's. No read made proofs. The step was picked among 21 variants on seen texts of 8,192 tokens: joined, unrelated chats that an AI wrote, which had served for tuning and seldom need far keys, manuals, licences and code. There its gap and capped KL were 0.79 to 1.02 of vLLM's bf16, but 1.11 and 1.14 from 1K to 2K on 18 texts, where such ratios scatter by 0.15 ([history](../../HISTORY.md#planning-keys-and-other-steps)).

It was then read once, with bars set ahead, on texts that were hidden from those who picked it, but had served other tests. Its gap was no coarser than vLLM's bf16 (one start, with a float32 head) in any band, but its median 4 to 18% coarser, so it is about level.

| positions | texts | gap | vLLM's bf16 | ratio, and its upper end | ratio of the capped KL |
|-|-|-|-|-|-|
| to 1K, replies | 1,584 | 0.105 | 0.112 | 0.94, 0.97 | 0.95 |
| 1K to 2K | 249 | 0.110 | 0.121 | 0.91, 0.98 | 0.84 |
| 2K to 4K | 69 | 0.096 | 0.109 | 0.88, 0.96 | 0.84 |
| 4K to 8K | 69 | 0.095 | 0.103 | 0.92, 0.98 | 0.89 |

- Past 1K the table counts prompts too. Replies alone had 0.94 and 0.92 on 106 texts, and 0.95 and 0.97 (up to 1.06) from 4K on. Their uncapped KL was 1.04 (0.86 to 1.26). On 43 other texts the mean gap was 0.97 to 1.00 of vLLM's, and 1.06 up to 1K.
- Up to 1K it had 0.974 (up to 1.013) and 0.978 of the settings without this step. The 48 Python tasks carry that gain, with 0.049 against vLLM's 0.048, which may be the luck of one opening. One set of maths had 1.21 and 1.32 of vLLM's. None of 60 odd texts passed the line with expert choices forced, and one did without, as under those settings.
- m was never 0, carry never met its cap, and o kept its planes, on 355 long, 1,584 short and 96 odd texts. Other ranges weren't counted.
- The texts are mostly English, with 12 others at 8K, and 45 are windows of code (spec/LIMITS.md, "The functions"). The read ran the prover's calls, without the safeguard's question. In proved batches of all four lengths, in whole and in shared slots, these calls had the proofs' first choices, on replies of about 100 tokens.

**The weights that run/convert.py lists** were read once on those 1,584 texts, with bars set ahead, against other files with the same settings, which can't be made again.
- "ten" rounds Wd plainly. Without *longer* it was no coarser than those files (within 10% on 576 further texts, reused too) and level with vLLM's bf16, but had 0.116 on the Python tasks, over twice emulated bf16's 0.052. Its cells cost 11 to 28% in mean error on odd texts.
- "twelve" steers the rounding of Wd by gradients, in a fixed order. Its gap was 0.090, within 10% of those files (0.995, and 1.014 of the KL, up to 1.050) and 20% under vLLM's bf16. It was picked on this read as the second of two. Two of the odd texts passed the line, as with those files, and none under emulated bf16. In another read its cells cost up to 7% in mean error on fresh texts.
- Only machines with H100s and AMD CPUs have made the files whole. slopes.json keeps the rounding tables from following the CPU, and last_bits.json the last bits of some settings from following the GPU's libraries.

## Past a chunk
"ten" is also served with the step *joined*, a rule for longer requests that changes nothing under position 8,191. functions/planes/WHOLE.md has the programs and limits.

A *chunk* is 8,192 positions, and is cut into *segments* of "keys" positions. The settings add chunk, warmth and, for each layer that sees several segments, join = {live, finer, keys, weights}. Without keys a segment is a chunk, and without weights these are 2^live, 2^(live - 1) and so on to 1.

- A rotary layer sees its own chunk, and counts positions from the chunk's start. Only the request's first token has k and v of its own.
- A *global* layer sees all earlier keys, and scales late queries: q = round(scale x warmth[(position + 1) div chunk] x sums, shift + 11), where warmth[0] = 2^11, and steps where Llama 4 does. Programs for requests on one card lack this factor, and shut the first chunk's last row (spec/ENDS.md, section 6).
- Let top be a query's largest score, and a *step* two units of the curve, 2^(cell + 1). The rows of the request's first chunk take all their keys as one segment. For each segment that a query sees, e is the whole number that puts the segment's best key more than 0 and at most one step under r = top - e steps, or 0 if that key is within a step of top. The segment's keys have F's weights P under r, and the segment has the weight G = weights[e], or 0 past the list. weights[0] is 2^live.
- total and mix are the sums of G P and of G P v. With c = 2^finer on rows that see one segment and 1 on the others, m is the integer nearest to scale 2^(live + finer) / (c total), and o = round(c m mix, shift + live + finer).

On a row that sees one segment e = 0, so G and c cancel.

## The recipe "twelve"
It has the finer codes, a fine head, and the same widths in all layers, as a bounded shape needs.

## Other shapes
Both recipes take any model of the type llama4_text with heads of 128, one chosen expert, plain RoPE, and neither biases nor norms on q and k (shapes.py). None of the rules below acts on Maverick, and they were tried on made-up weights alone (tests/ints_convert.py).
- Boundaries between layers lie at the same share of the depth. In "ten" the bounds on sums follow the width.
- pad.py pads sizes to their steps. A class fixes the norms' lengths, so "twelve" pads a narrower model to the widest of 5,120, 4,096, 2,560, 2,048 and 1,024 channels that the class allows. Under 4,096 the norms often clamp: logits were off by 5% at 2,048 channels, 20% at 1,024 and 40 to 60% at 512.
- Epsilons, o's scales and the stream's unit have floors, which follow from the format's limits and from the longest row on random tokens. A floor that adds over 1% to the median row's square is refused. An octave loses bits where q or a score could leave its own.
- Past a chunk F is the model only if layers with RoPE see chunks of 8,192, and late queries are scaled as above or, in a class, not at all. "ten" also wants heads that pad to 8, 16 or 32 key heads of up to 6 queries. Other models get a context of at most 8,192, or 8,191 if they scale late queries.

## The recipe "bytes"
No spec can name it. Its routed experts take one byte a weight, so that all fit on the cards. It differs from "ten" in three ways:
- FINE takes the place of TWO, and each half of the neurons has its own bound "sum".
- The routed half is *narrow*: gate, up and down are plain bytes. Its input is n = round(share x, the share's bits + the code's bits - 9), of about 13 bits, and a sum is n.w, in four digits.
- v is *finer*: its weights have 11 bits, and its sum is x.w >> 8.

## Settings for fewer planes
Each is off unless it is named. cells.py sets unsigned. The others make a recipe "lean", with FINE in place of TWO and widths picked on text, which has no converter here.
- *A long line.* v also reads the five planes under the cut, and the slopes of negative gates may be one more. Gates have their own bound, and only loud groups have a scale.
- *extra* is the number of the code's bits under n, in place of 3, and *carry* is that word's number of bits.
- *unsigned:* an excess has the sign of the code's top bit, and is laid less 1 where that is 0. One entry rule allows it only if the clamp's bits all equal that bit.
- o has *bits*, as a two's complement. With *down*, its m is floor(scale / sum P).
- *column* bounds the length of each column of Wo and Wd, so that an update is at most the total size of its inputs times that.
- *spread* bounds the entries off the diagonal of the Gram matrix of a group's gate lines, and of its up lines. That bounds the total of a group's |h| by about five neurons' and not 128 (Steps.together).

The last two shorten the norms' remainders. The commit program proves them, and columns that break them can be halved (shorten_columns).

## Tests with bars set ahead
The [history](../../HISTORY.md#planning-keys-and-other-steps) has the reads of other files, settings and recipes. About 100 tries lie behind "ten". The 1,584 texts had served for a dozen other models, and a related model's totals were known. A variant's read on 300 unseen chats ended "open". "bytes" was 5% coarser than "ten", with 2.4 times its gap on the Python tasks, and "lean" missed its bar. A small change of F moves the gap by about 3%, since most large gaps come from a flipped expert. On tuning and made-up texts about 1 opening in 12 slips in its first tokens (bf16: 1 in 10), and how often that lasts is unknown. On tuning chats the clamp on the inner norm acted on 15% of tokens in some layer, and that on the stream on 0.08%.

## F is total
F is defined on the weights' range (spec/semantics/int_transformer.md). To bring other numbers into it, one halves each line of q, k, v, gate, up and the head, toward zero, until it is shorter than a public cap (Code.shorten; plain_cap for lines that read no features). One then halves each head of q and k, a key head with its first sums, until the eigenvalues of its scaled Gram matrix are under reach^2 less a fixed margin (Code.shorten_heads). The commitment holds the lines so shortened, and the commit program (ranges.py) proves their bits and lengths. At public sizes it also holds lines near linear maps (statement/FIXES.md, section 5), for which nothing is halved, so weights over these bars have no commit proof. The theorems in Lean start from these lines, and leave the halving out. A norm's output has a bounded length whatever V is, so no sum exceeds its setting "sum". The same program shows, by a Cholesky factor, that the scaled sums of a head of q or k are never longer than its setting "reach", which saves five planes of a score. rules.py derives every width from there, and refuses settings under which a value could leave its digits or m could be 0. So nothing wraps.

F departs from real arithmetic by its roundings and curves, by the clamps on a norm's output, on v and on carry, and by giving no weight to keys far below the top. The converter clips the rare weight that doesn't fit, and rounds lines over those bars again (but in "twelve").

## One outcome
| table | planes of an entry | its own rules say | stage |
|-|-|-|-|
| q; k and v | remainders; v's sum, clamped | q and k are whole; v's planes are its sum | 3 |
| scores | the curve exp | it lays top - score - 1, with a large constant in place of top for later keys; one plane of over is set for just these | 2 |
| o's remainder | remainder | with o it makes the product of step 4 | 1 |
| inner norm | m V1, clamped; share x | they are these products | 1 of the next layer |
| neurons | steps; remainder | it lays the gate; h is whole | 4 |
| stream's remainder | remainder, excess, the code's top bits again | with the code they make m V2 | 3 |

Each lays a number in its one way, or a remainder that only one small quotient completes, so all are prescribed. Hashed are the stream's code, o and the row words. The tables above pin the first two. A root or a floor is pinned by its remainder and by the room left above that, both unsigned. No score exceeds top, since a score's curve lays nothing under -1, and the flags "below" of a row add up to at least 1. The expert is a one-hot whose unsigned gap is 0 among gaps that break ties by number. Step by step, then, every tensor is F's, and by the planner's bounds no rule wraps (plan/bounds.py).

## The wide frame
The wide shape (wide.py) extends F so that transformers of many kinds differ only in committed words (spec/HIDING.md, section 5). All its layers are alike. families.py converts such a model, and widen.py pads it into a bounded shape. The shape wide-5376 has 48 layers of width 5,376, 40 heads of 128, 18,432 neurons, 256 experts of which 12 are ranked, and 262,144 tokens.

| what F gains | what it hides |
|-|-|
| The last 32 channels read as a constant. | biases and LayerNorm; a constant head or neuron gives an output its bias |
| A norm's L is at least a floor. | inputs without a norm |
| Every head has its own k and v. | which heads share them |
| A head's score is a committed mix of its own q.k and its neighbour's, less a word for the key's distance in spans and in places within them (in the listed classes held to a window: ../menu). | heads of 256; windows |
| The sums of q and k, o Wo and the dense h Wd each have a *factor*, floor(target / (isqrt(squares + eps) + 1)). The squares are committed multiples of the heads' own, or those of a second matrix's sums. Without any, the factor is a constant. | norms on q and k, and on the outputs |
| Attention's second matrix may be added to V2. | parallel blocks |
| A neuron's sums add a dense product and a routed one. Each *block* of 1,024 neurons has an address in a pool that two layers share: 1,088 blocks in wide-5376, and 320 in others-5376. | which layers route; the number and size of experts and shared neurons |
| Experts are ranked by a multiple of their sigmoid plus a bonus, then by logit. A committed table gives each block its address from these. | how many experts are chosen, and by what |
| A block's output counts a rank's *share*: a mix of its sigmoid and its exp, over a mix of such totals. | softmax or sigmoid, and over which experts; whether the input is scaled instead |

The curve of a group is any even function plus a line, which serves SiLU, GELU and squared ReLU, with or without a gate.

**One outcome.** One more table is prescribed. For each expert it lays both curves, one of them at the gap, which isn't hashed here, and the margin of its key over the last rank's. Keys differ, the ranks' one-hots add up to the margins' top bits, and each rank's margin is an unsigned step over the next, so the order is forced. Factors and shares are floors as above.

**No wrap.** Here L never exceeds the target, so m is at least 1, and the planes of m V bound V and its squares whatever the words are.

**Every text has a proof** under weights that pass the commit proof (wide.py, state_bounds). Further words bound the factors, q and k, the scores, o, the shares, the addresses and h, and words of slack tie them to the rest. V1 and V2 are bounded by the longest lines of o, down and the pool, each times the longest input and the largest factor or share. The filler (worst.py) measures these lines and each head's reach, and takes bits off the shares until V2 fits. A head whose scores could pass their bound is *held*: its q gets a norm with so large an epsilon that only long queries shrink. The filler refuses a model that still doesn't fit.

**Trained models.** The converter splits the loudest neurons over spare ones, and evens out the pairs of q and k that don't turn. The bound on V2 leaves the experts' shares, h and Wd few bits in all, so it gives them equal errors. Sample texts suggest the units and steer the weights' rounding. In others-5376 score.py read 13 models nearer to float32 than their bf16, on their own samples and with a converter that was changed twice meanwhile ([history](../../HISTORY.md#planning-keys-and-other-steps)); guide/your-model.md has the reads in a class.

## Limits
- cells.json, wider.json and curves.json come from searches that aren't here. cells.json was searched on four texts and picked on chats that an AI wrote. wider.json was fitted on the attention of two texts of 8,192 tokens in layers 0 to 31, as one of about 55 searches and fits.
- The multiplier that divides o by a row's total weight has about 20 bits less those of that total (17 without *longer*), so only 7 on a flat row of 8,192 keys, and 5 in the quietest heads. Texts of one repeated token are coarser for it.
- In wider.json a key's weight is within 2% of exp up to 6 octaves under the top, within 9% up to 12, and from 0.57 to 1.85 times it up to 17. From 17.5 octaves it falls from a half to a twelfth of exp, and from 17.7 it is 0, which on 8,192 keys can drop 4% of the top key's weight. Up to 0.13 of a made-up row moves (statement/FIXES.md, section 1).
- At public sizes the settings are the provider's, and publish fitted numbers, each head's reach among them. The planner limits each number and refuses rules that may wrap, but nothing proves that every file it takes forces one function. It calls neither plan/unique.py nor plan/forced.py; kit.py make runs both on one slot (outcomes.py), on unlisted settings that Lean hasn't kept. The formats of bounded shapes are fixed in this code.
- A request on one card has at most 8,191 positions. Under settings without *joined* no row is shut, and F has no factor on late queries.
- No key holds settings to the bars of statement/FIXES.md, section 1, and *extra*, *carry* and the settings of "bytes" and "lean" have no words in a spec. Crafted weights can build a ReLU or a step also within these bars, and loud groups of other weights than the listed ones may miss them.
- Its GPU pass takes a curve for exp that reads at most 11 bits of the window, with eight coarse steps and a fine factor under 896.
- Its first token's k and v are weights of their own, which act as a secret prefix.
- A line can carry a bias that the text doesn't name: at public sizes within the bars on linear maps, which lines without features lack, and in bounded shapes without them.
- A chat's turns share their history only within one batch and one triangle of scores, so its first turn waits for its last. Mamba's scan and the wide shape's windows follow the slot's rows, so they can't nest.
- In a bounded shape the proof is of the padded function, and some replies' scores differ: spare channels hold one unit, spare blocks round the stream again, and norms get a finer factor and a slightly larger epsilon.
- The wide shapes still hint at Maverick: 48 layers and 40 heads are its own, and the pool is 6% over its experts. They have no room for sinks, caps on scores, gates on attention, xIELU, or Mamba beside gated neurons.
- Norms on the outputs of attention and the neurons (Gemma 3, OLMo 2 and 3, EXAONE 4) don't fit under the wide shape's bounds, so 50 of a list of 70 shapes fit by sizes. What the filler does, and prints, changes the model; in Phi-2's last three layers attention's output is off by 2 to 8%. families.py can misread a model without noticing, and only score.py shows either.
- Whether a model fits a bounded shape also depends on its values: the bounds on its scores, logits and router. The 13 models were picked among those that fit by sizes, four fitted only after changes to the converter, and all were scored, not proved. Llama 3, Gemma and Cohere's families were tried with made-up weights alone.
