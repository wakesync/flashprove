# Curves and angles

A spec names its numbers, and the function is that of these numbers (spec/semantics/). Section 1 tells how near a converter's numbers are to the usual curves; no spec, key or theorem rests on it. Sections 2 to 5 have constraints of commit programs. Theorems are claimed as far as lean/CLAIMS.md and readable/README.md say.

**What has run.** Toys have run the fix strict (tests/strict.py). Costs were counted on close states (GLOSSARY.md). The listed keys' commit proofs have their constraints, which at full size have met single proofs alone, in format IV (hidden-bf16's on a later build). lean/RUNS.md says which keys klv, klq and klr have passed, and which have no proofs.

## 1 The converter's report
python3 -m statement.curves SETTINGS reads the integer function's settings, in integers alone, and prints which of these bars they miss. Those of fastest keep all. A nat is some whole number n of the argument's units, at least 64, and t is the argument over n.

- **exp.** A key's weight over the top's is within e^-t / 16 + 2^-12 of e^-t at every gap. If ten bits serve over 1,024 positions, it is also within e^-t / 3 + 2^-16, and each scale of o is at least 18 top weights for each position, so that a row's multiplier is at least 16.
- **exp, with joined segments** (functions/ints/FUNCTION.md, "Past a chunk"). A segment has S keys: for rows of the first chunk the chunk, and for later rows an equal part of one, whose size is block. It is read from a point e steps under the row's top, where a step is two units of the curve, and counts G(e). G(0) is at least 2^22, q = G(1) / G(0) lies from 1/4 to 3/4, and G(e) is within G(0) q^e / 256 + 1/2 of G(0) q^e, also where the list ends and G is 0. The curve is in cells and keeps the bar of exp. At n = a step / ln(1 / q) it keeps it with 2^-11 in place of 2^-12, is at most twice e^-t, at least half of it down to 2^-15, and then at least 0 and e^-t - 65 / 2^22. So a key's weight over the top's is within e^-t / 15 + q^e / 2000 + 1 / G(0) of e^-t. Under exp, the keys that count 0 have at most S x 65 / 2^22 / q of the other keys' weight (a quarter at S = 8,192 and q = 1/2, twice that at q = 1/4; as served 27% in the first chunk and 7% past it), plus 1 / G(0) of the top's for each key of the row. Faint keys that weigh too little aren't summed. The bars for over 1,024 positions hold too, if a chunk is that long. Searches moved up to 0.16 of a row's attention within them in the first chunk, and past it 0.19 at S = 2,048 (as served 0.13 and 0.10), or 0.21 to 0.32 at 8,192, which isn't offered (finds, not bounds).
- **Late queries** are no bar, but the meaning of their words: warmth[k] is the integer nearest to 2^11 (1 + ln(1 + k) / 10), and the table of angles has the integers nearest to amplitude x cos and sin, with an amplitude of at least 512 (turns.py; klv tests both, over a chunk). With joined segments k is (the query's position + 1) div chunk (offset 1), as in Llama 4. In bf16 the commit proof fixes these numbers to 16 bits (functions/far/FUNCTION.md).
- **Sigmoid.** The share over 2^bits is within 1/128 of it at every integer.
- **SiLU.** A group's error is s over (n x its last slope), less SiLU(t). The reach is at least 3.5 nats, and over all of it the error is within 1/8, and within (|t| + 2^14 units of the gate's sum) / 8. Let E and O be the means of its even and odd parts, with stairs evened out, at 16 points from 0.5 to 1.5 (E1, O1) and from 2.5 to 3.5 (E2, O2). E are within 1/40, O within 1/64, and 2 E1 - E2 + O2 / 2 within 1/36.
- **SiLU, by pieces.** In a cell s is a line with stairs of one *grain*. With step for the first step, 4 grains <= step <= each cell's width, 4,096 grains <= the reach, and 2 step <= n. In the argument's units, at size x, the error is within x / 16 + step / 32 + a grain (3/64 for 1/16 at the tested points). In each cell that starts within the reach, on both sides, the slope over the last one is within 1/16 + step / 2n of SiLU's at that start, and the jump from the line before is at most half a grain + an eighth of that cell's width (at 0, between the sides, half a grain). For the first bar convert.py cuts ten's curve 2 bits under its first step. All 6,144 groups of the listed file pass.
- **One epsilon.** With e the start's eps, e x (gain x target)^2 / 4^(31 + shift) is due in the first inner norm, that x keep^2 in the outer one, and so on, carried exactly. Each eps is within 1/64 of its due. Each norm has 64^2 eps <= target^2, a usual entry from 1/16 to 1/4 of its code's end, and no key extra. The start's and the outer norms have gain >= 512, gain x isqrt(eps) >= 2^32, gain x target >= 2^61 (a multiplier of 32 at the cap on carry), and no key carry. keep is at least 1. Maverick's file is within 0.07%. The stream's unit is free, so this fixes no value of a real epsilon. The stream is carried only to roundings (off by up to a third a layer on rows under the root of eps, where crafted weights can hold it and lose updates) and under its cap, which only Saturation tells, if it is revealed.

SiLU's last sum hardly moves with either unit, and tells a whole GELU apart, which is only 0.025 from a scaled SiLU, but has 0.034 or more there. Maverick's groups have errors up to 0.10, and 0.023 in that sum.

The unit is the provider's, so a curve within its bars (exp and sigmoid too) tells little where weights hold arguments small. A ReLU misses SiLU's bars, at 0 or elsewhere, but a GELU isn't told apart on small sums. Pieces still meet at an angle: slopes may differ by 1/8 + step / n (as served 0.04, at most 0.13, and 0.3 to 0.5 at 0 in three loud groups). Crafted weights can hold sums at such a corner or at a stair, cancel the straight part with a second neuron and multiply what is left, and so build a ReLU or a step. exp also admits 2^-12 of the top at any gap, so faint keys may hold, or lose, a fifth of a row of 1,024. Under the second bar, keys that exp gives nothing hold at most a ninth of a row of 8,192, and those without weight would have a sixth. With one top and the other keys at one or two gaps, the served curve of ten bits (functions/ints/FUNCTION.md, Limits) moves up to 0.04, 0.07, 0.10 and 0.13 of a row of 1K, 2K, 4K and 8K against softmax, without a flag (half the sum of the shares' differences, counted on made-up rows). At 8K the bars admit 0.16, and the served row's total lies from 0.80 to 1.18 of exp's.

## 2 The setting fixes
It adds constraints to the commit program of a model in bf16, and changes no batch, word or file. statement/floats.py reads it from the text. A secret choice is a one-hot of advice, which the prover finds by comparisons (limbs). The listed keys have rotary [{base: 500000}] and all of strict, and those without chunked masks also query_factor [{slope: 0.1, step: 8192, offset: 1}].

| key | from the text | what is shown |
|-|-|-|
| rotary: a list of {base, scaling} | RoPE, by first use; perhaps none | each layer's tables equal a row of the menu below |
| plain: false | no pos = none without temperature | the menu lacks that row |
| query_factor: a list of {slope, step, offset} | log_position | the menu has these rows |
| pins | public values | section 3 |
| strict: some of groups, routers, width, in this order | kv_map = grouped; no normalize = unit; dim = width | section 4 |

**The numbers** (turns.py). R(x) is the number nearest to x among the multiples of 2^-52 with at most 16 significant bits. The planner computes x to 140 bits, and refuses one that isn't such a number and lies within 2^-100 of a tie. With the frequencies f_i and c of spec/semantics/bf16.md, the *menu* has at position n:

| row | k's (cos, sin) | q's (cos, sin) |
|-|-|-|
| turning | R(cos n f_i), R(sin n f_i) | R(c cos n f_i), R(c sin n f_i) |
| plain | 1, 0 | R(c), 0 |
| late | 1, 0 | R(c (1 + slope ln(1 + (n + offset) div step))), 0 |

The order is the first entry of rotary, plain, late, then the other entry; without pins the planner leaves out a row equal to an earlier one, where Lean's walk leaves out only equal words, so keep refuses such a key. The planner refuses two rows that agree at the last position, a late factor that the rounding loses, and a number of size 4 or more (2 for far's q).

**The constraints.** Pieces of turn_k and turn_q are bf16 numbers in [-4, 4] (far's q: [-2, 2]) and multiples of 2^-52, read in that unit. The axis menuR has the R rows and spare ones up to a multiple of 8. For each layer:
1. *hot* is advice of bits on menuR, 1 where both tables agree with the row at the last position.
2. The sum of live[j] hot[j] is 1, where live is 1 on the R rows.
3. For k and then q, on (span, pos, c1, c2, pair, trig): the total of the word's two pieces = the sum over tables T of (the sum of uses_T[j] hot[j]) T + cos[trig] (the sum of still[j] hot[j]). A *table* T is a public array, one for each distinct turning table of that side, shared by all layers, and uses_T marks its rows. cos = (1, 0). still is public and 0 on turning and spare rows; it lies on menuR alone if no row of that side depends on n, and else on (menuR, span, pos).

A menu of one turning row has no hot, and the third reads total = T. All sizes are under 2^60, so the constraints hold in the integers, and k and q have the same row. Batches read only the total. klv computes the numbers from its line-up, where "turns N" and N numbers, 23 a row, follow "bound", if it stands, and the function's words: kind (0 plain or late, 1 none, 3 llama3), base, 128, 128 (all 0 under kind 0, as are slope, step and offset but in a late row), four decimals (llama3: factor, low, high; else 0), original_context, 0, 128, the decimal 1, late (0 or 1), slope, step, offset. A decimal (base and slope too) is two numbers, its digits without trailing zeros behind the point, and their places. So the commit key's last digest names the rows and their order.

In far the layers that see their chunk, idle ones too, take the one turning row, with n counted from the chunk's start, so it is public which layers turn.

The words tell of the tables, not of how positions act: weights whose main parts cancel can read the tables' rounding errors, which in bf16 are public.

**Cost** (counted). In exact the tables about double the commit program's circuit, from 3.7 to 7.1 M gates (with strict 7.7 M in far, on a close state), by verifier/'s compiler; far's had 11.7 M by Lean's, from its schedule. Its proof grows by 1 KB, and its text, which clients don't fetch, by 51 MB. Batches pay nothing. The tables' own cost under Lean's compiler is unmeasured.

## 3 The fix pins
A member is read from an opening at the frame's sizes, but for d_model, heads, kv_heads, top_k, used_tokens and each layer's kinds and row (spec/semantics/bf16.md). Where the text admits less of these than the frame, or writes eps, one constraint says so. They come behind those of section 4, in this order, without further words or advice. A layer's *place* is what the longest stack offers there. Kinds that it lacks aren't laid (spec/MIXED.md, section 1), and need no pin.

| pin | from the text | constraint |
|-|-|-|
| width A | d_model, or its least value if over 1 | live[A - 1] = 1 |
| epsilon E | eps | the first norm's epsilon is E |
| used n | used_tokens | just the tokens from n on are unused |
| groups | the K for which every Attention admits kv_heads = K and heads = K (H div K) | the sum of hot over these K is 1 |
| dense d | 0 for MoE alone; 1 for normalize = unit, with or without MLP. A place with MLP alone has no experts, but beside Mamba2 or latent experts the pin 1 | the word dense is d |
| rows | the place's rows of the menu | the sum of the layer's hot over these is 1 |
| picks low, high | the place's top_k | live[low - 1] = 1 if low > 1, live[high] = 0 if high is under the room |

Behind strict's words the line-up has "pins N" and N numbers: A, E, n, the number of groups and their list, then for each layer dense, rows as a mask of bits, low and high. 0 is no pin, but 2 for dense. Behind it stand "alone" (hidden of each MLP alone), "sees" (far's causal layers), "warm" (their slope) and "kinds", each with its count, if not empty. A text without pins, as all listed ones, has no such word. Layers past a member's depth have zero weights and keep their pins. Zeros can mute a layer, a head or channels of any member.

Refused by name: a stack with a layer that the place lacks; a choice that ties a layer's two blocks; blocks of one kind with other largest sizes; a variable that d_model, heads or kv_heads shares with another field (these two may share one); grouped kv_heads that differ by layer, or a K whose heads aren't admitted; kv_map or private tables in some blocks alone; MLP | MoE without unit in a text that names it; pins without any of strict; top_k as a variable or choice; Mamba2 or latent experts without all of strict and rotary. tests/pins_read.py has the cases. Pins have run on toys and CPUs alone.

## 4 The fix strict
It holds a bounded shape in bf16 to the usual words. The constraints (functions/exact/once.py) come behind those on the menu, in the order below, with advice of bits. klv's line-up has "strict G R W", each 0 or 1. H, S and D are the shape's heads, key heads and width. A product of a bit and a matrix is 0 in the field, where the matrix counts 2^-133; all others are under 2^80.
- **routers.** In each layer with experts, the word dense x router = 0. So all logits of a dense layer are 0, and its first expert is the second half of its neurons, with share 1.
- **groups.** The axis group has S rows, rounded up to a multiple of 8, and row k - 1 stands for k key heads. Public are live[k], which is 1 for k <= min(H, S), and reads[k, i, s], which is 1 if s = i mod k and i < k (H div k). hot is bits on group, once for all layers, and the sum of live x hot is 1. due is the sum over group of live x hot x reads. Each layer has bits heard on (head, key head), with heard (1 - sources) = 0, (1 - a head's sum of heard) x o = 0 and heard (1 - due) = 0. Under far's commit key heard is its word, which has the first two. So for one secret K head i reads key head i mod K, or has zero columns in o.
- **width.** live is bits on D. The sum of (2 j + 1) live[j] is the square of n, the sum of live. The first norm's width is 2^64 n, and all other norms have its width and epsilon. (1 - live) x o, down and routed_down = 0, layer by layer, and (1 - live) x embedding = 0. So live marks the first n channels, the stream is 0 behind them, and all norms divide by n. In functions/hybrid scan_out, latent_out and shared_down follow routed_down, and the norm inside Mamba2 has the public width of a group and an epsilon of its own.

The converters of Llama, Mistral, Phi-3, Nemotron and Llama 4 are built to keep these. Left free are a share near 1 by loud routers, uneven groups by muted heads, a larger divisor by zero channels, muted layers, what no pin holds, and what section 2 leaves on positions. The commit proof grows by 0.08 MB and about 2 s, at the same memory (counted).

## 5 nonlinearity_bound = standard
A feature is a multiple of its input plus a *stray* along the code's vectors across (functions/ints/settings.py), so a line that reads strays can carry a bias. With range_check = keygen the model's commit program bounds this for each line that reads features: q, k, v, gate, up (routed ones too) and the head (functions/ints/ranges.py). For each form a below, with n = width / the code's inputs, the sum of (64 a . the line's bytes)^2 over the n blocks is at most 64^2 n x bar. These constraints stand behind that on the line's cap, ahead of spread.

| code | a | bar (the head: four times) |
|-|-|-|
| TWO, FINE | across | 121 |
| THREE | across | 225 |
| FINEST | across[0]; across[1] - 5 across[0] | 12; 20 |

A stray is at most 1.23 (TWO; Lean proves 1.25, so 70,400 below) or 1.69 (THREE) times across, so a sum is linear in its input but for that x n x the root of the bar. The bars count in units of sums, and what follows is of the listed file; under much smaller bounds they bind nothing. On inputs whose low bits are spread evenly (strays with a mean of 0.094, up to 0.19 near 0) a bias is at most 5,340 of a bound of 5,150,000, where the cap alone admits 36,000 to 43,000, and 3,600 under THREE. That is a nat on the loudest gate and 1.3 nats on a logit. On any input strays add at most 70,000 (65,000 under THREE), and 17 nats on a logit. Lines that read the input itself (router, finer v, fine head; it is odd, so 1 on a dead channel), o and down have no bar, and a level channel of the stream acts as a bias, as over the reals.

The listed files have at most 90 (TWO), 179 (THREE) and 324 (head). convert.py rounds lines over a bar again, at up to 3% of their size in error, and tells if any stay over. These get no commit proof, and other converters' files may miss the bars too. The commit proof grows by 12 KB and its circuit by a fifth (counted).
