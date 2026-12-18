# Nemotron Super in integers

Each block of Nemotron 3 Super is Mamba-2, attention, or experts, and adds to the stream. Matrix products are exact. format.h has all widths, and format.py the curves and the weights' format. Under keys for more than 8,192 tokens the walk and the scan are finer at all positions, with widths in gadgets.cuh and steps.cuh, and attention is joined by segments ([the class far](../menu/FUNCTION.md#the-class-far)). rules.py and the blocks' files are the exact definition: every step there both states its rule and says how its table is filled. It is served as a family of ../menu, whose page says what has run, and on which builds scores were read.

A *text* is one request. Where texts share slots (spec/ENDS.md, section 5), each gets what it would get alone. Three rules read the public layout: the convolution takes nothing from before a text's first token, the walk starts afresh there, and another text's keys count as later ones.

## Weights
A *line* makes one output. Lines are scaled to a fixed length, and the factor goes into the next matrix or into a committed word. Gains of norms are folded in, and so is a fixed rotation of the stream, which spreads its large entries. The converter reads no text. The commit proof shows each line's length and each word's size, and the bounds follow from these for all inputs.

A **cut** brings a row V to a fixed rms:

    S = [V / 2^drop],   d = the least integer with grain d^2 > the mean of S^2 + epsilon,   x = [S floor(2^top / d) / 2^shift].

The stream is carried as such an x, held to 14 bits, and its step d. So x is also the output of the next block's norm. Large matrices read the stream's *features*, bytes that are forms of an entry's highest bits, and their lines are *coded*, with one byte for each feature.

## Features
The stream's highest 12 bits make three features (gadgets.Code), and a coded line's sum has a noise of 3 millionths.

## The stream
A block's sums have a unit of their own. They are keep x d x + the update, where keep and the norm's epsilon are committed words, and only the shared expert's lines have scales. So a remainder needn't span the 12 octaves by which the stream grows: it has 37 planes after a wide Mamba block, 35 after experts and 29 after the others. The step is capped at 2^19, about 128 times a usual one. The box holds two bits, and its excess has the sign of the top one. format.py checks that the factor of a cut is never 0. As keep is whole, a unit is no coarser than the step before it, which is 2^-29 at the start. The converter takes coarser units where a block's last lines wouldn't fit, and refuses a coarser first one if epsilon matters there.

## Mamba
A block is *narrow* if the next experts are of kind E, and else *wide*. Numbers in brackets are a narrow block's.

[a] is the nearest integer, and logarithms count octaves in units of 2^-22.

x, B and C are silu of the convolution of exact sums, and s is silu of z's sum; silu is straight in pieces. x counts 2^-14, and B, C and s 2^-13. silu's lever is coarser, and the bits under it join u / 2. It is clamped at about 72 (40 for x, 135 for s). A row of B or C is multiplied by the largest of 15, 13, 11 or 9 over a power of two (16 or more) that brings its length under 2,040 (B) or 8,160 (C), and rounded. e_B and e_C are the octaves that this takes off.

**The walk** cuts each text into buckets, and holds the weights of a bucket's tokens as integers in that bucket's own scale. A jump begins a new bucket. l is the logarithm of the step. From depth = -8 and total = 0, for each token and head:

    depth -= 2^(l + rate)
    a      = 44 + l + e_B - depth,   level = depth + e_C - 22
    jump   = the least number with a - 8 jump < 18 and level + 8 jump >= floor, but at least 0, and at least 1 if total >= 12 x 2^17
    depth += 8 jump, and a and level follow
    total  = 2^a + (total / 256 if jump > 0, else total)

near is the step of the total's whole part, and far that of total / 256. The gain G is 2^(12 + level); a level past 30 is read between 29 and 30. A head's floor is committed. Then

    Y_i = the sum over j <= i of (near_j in i's bucket, far_j in the one before, else 0) (C_i . B_j) x_j.

The first tokens of a token's two buckets are laid as one-hots, which makes Y an ordinary sum of products.

The walk's state is hashed, and has one value by induction over the tokens, which tests/forced.py takes on trust. The ranges of a and the level bar a smaller jump. A jump passes what the total forces only if a >= 10 or level < floor + 8 after it, which bars a larger one. A state also says which jump comes next, and files its numbers under that case. At a request's last row that case is free, but only the numbers' sums over the cases are read there.

**The gate.** The gain comes last, with the norm, so that an entry's remainders needn't span its range.

    k = floor(2^41 skip / G),   y = [(Y + k x) / 2^30],   g = y s
    r = the least integer with (64 r)^2 > the head's sum of g^2,   length = [G r / 2^35]
    d = the least integer with d^2 > the group's sum of length^2 + epsilon
    m = floor(G floor(2^63 / d) / 2^45),   o = [m g / 2^37]
    (m = floor(G floor(181 x 2^55 / d) / 2^47) + 1,   o = [m g / 2^42], in two digits, as are the lines that read it)

k is laid in 45 planes. The commit proof shows that it fits at each head's floor. d stays under 2^63, so the quotient is never 0. m is about 2^59 times the head's share of the group's length, over the length of its g, which is under 2^58. So at extreme inputs a wide block's m can be 0 for all heads of a group.

| prescribed table | planes | its own rules fix | reads, besides weights and hashed tables |
|-|-|-|-|
| lengths | 172 a head | r | gate |
| gate | 124 (120) | z's sum; three remainders | all below |
| x; B and C | 60 (57); 98 | the convolution; one remainder, or two | |
| multipliers | 95 a head | one product | |
| step, weight and gain words, marks | at most 256 a head | their arguments; k | |

## Attention
The converter rotates each head, which changes no score and no output. q, k and v are rounded sums, held to 11, 12 and 14 bits, and a score is q . k exactly. A query's *top* is its largest score on earlier keys and its own. A key's weight P goes by its gap under the top, in 15 steps of 2^17: a number for the step times a byte for the place within it. It is 0 below these and for later keys. Then o = [floor(2^41 / the sum of P) x the sum of P v / 2^41]. A top is held by no gap being negative and at least one being 0.

## Experts
An expert's score is the sigmoid of its sum, straight in 73 pieces. Chosen are those with the largest score + bonus, the first on ties: their margins over a hashed edge have the top bit set, and one-hots add up to these bits. Each has a share by its score over the chosen scores' total. A neuron is max(a, 0)^2, taken on the tangent at the nearest of 256 points, and each routed neuron has a secret *grade* that multiplies its down column.

The latent lines read the stream itself. The latent row has 11 bits, which make two features (kind E) or three (F). Down lines have ten bits, and no routed neuron is held.

A routed neuron lays its sum's low 12 bits and the size n of the rest c, in 20 planes. p = (n + c) / 2 and n - p are virtual, and the rule is p (n - p) = 0. In a field this makes p = n or p = 0, so the sum is low + 2^12 n or low - 2^12 n. A number has one such spelling (plan/unique.py), the sum is too small to wrap (plan/bounds.py), and p is max(c, 0). The rule is batched in at the point of the neurons' product, in whose rounds it rides. The prover keeps the signs in a list that isn't committed.

## Where it is coarse
Numbers in brackets are those of a finer integer function of the same model, the *reference*, which isn't in this tree and is no independent baseline.
- The kinds by block and silu's pieces are public, and were picked on this model, on chats written by Claude, by searches that aren't here. The blocks' units follow the stream's sizes on six texts, and for other models on random tokens. Other shapes were tried only on made-up weights (tests/hybrid_shapes.py). 17 constants of format.h may have been picked on a larger model of the family (THIRD_PARTY.md).
- It has clamps that no safeguard reports: silu, a token's decay, the step's logarithm, the latent step, the stream at 5.7 times its rms, the latent row at 4.9, q, k, v and the shared neurons. limits.py counts how often each is met. In a variant a held decay acted on all of 27 honest texts.
- A key has no weight from 17.4 octaves under the top (22), and a token in the scan from 16 octaves under a fresh bucket's first (17). At a head's floor, that limit is set by its skip.
- Several parts are coarser: B's length is 2,040 (8,184), the scan's weights have 18 bits (27), neurons have 256 tangents (512 or 1,024), exp is off by 0.55% (rms), and the head and most lines are coded. Only the measured total can be compared.
- The GPU prover needs more than the format, as the converter gives it: grades of 0 to 16, and shared_down up to 1,919 in size. The commit proof and the theorems take others too, which setup refuses for cards.

## Accuracy
score.py ran the GPU prover's own calls on model-written texts. A token's gap is the largest difference from float32's probabilities. A variant with wider cuts, curves and ends was about level with the reference on 192 seen texts, after a first try at 1.019 ([history](../../HISTORY.md#planning-keys-and-other-steps)). On 96 seen texts of the set (69,516 tokens; second try, after about 35 emulated variants on six others) this function has 0.996 (0.984 to 1.009), 1.002 (0.950 to 1.084) and 0.950 (0.882 to 1.017) times the variant's mean gap, 99.5th percentile and KL. It met no further limit; x reached 51 of 71. The settings were picked on 96 other texts of the set.

In one read with bars set ahead, partly on reused texts, its 99.5th percentile was level with the variant's (0.058) and its mean gap 3 to 4% higher (1 to 6), which missed the bar for "no coarser". It lay 10% under vLLM's bf16.

The stream's box held 93 entries, and the latent row's 5,773. No other limit of limits.py was met. Past their limits the stream, q, k, v and the routed total keep their low bits, so they are held only within a factor of two.

## Limits
- Those of the last two sections.
- The error of its scan grows with length (guide/performance.md).
- That the order of a token's picks changes nothing is argued by hand.
