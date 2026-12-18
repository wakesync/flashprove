# bfloat16 with exact sums

One program serves every finite bf16 checkpoint that fits its public bounds (a bounded shape), its menu of turns and its rules on norms and heads (section 1), and every text, as far as the GPU prover's memory and time go (Limits). No setting is fitted to weights, but the bounds lie a little over Maverick's, and the listed keys take only its RoPE and heads, most also its order of layers (below); other models need unlisted keys. Other bounds and public architectures get a shape and commitment of their own (statement/floats.py; spec/COMPILER.md, section 4), tried on made-up weights alone; check refuses those that spec/TAKEN.md doesn't offer. rules.py states the function, model.py computes it, and spec/PROTOCOL.md, section 8 is the protocol behind its rules. spec/LIMITS.md says what has run. Accuracy and the use of heaps were read, and memory counted, on builds of other formats (HISTORY.md), whose logits this tree is built to keep. In format IV scores were equal on 297 lines under paired keys in whole places (201 at 1K, 48 at 2K, 32 at 4K, 16 at 8K), and in V on 176.

## 1 The function
All sums and products are exact. RN is the nearest bf16 number, with subnormals. Ties go toward +infinity, where a GPU's go to even. Past the largest number it stays there, and no proof reports that.

| step | |
|-|-|
| norm | n = x r gain, not rounded. r is 1 / sqrt(mean x^2 + epsilon), rounded down to 14 bits. |
| q, k | RN(the turn of W n). Cosines and sines have 16 bits. Those of q hold the scale. |
| v | RN(W n) |
| softmax | P = exp2(q.k / 8 - reference), within 0.00375 of its size. It is 0 from 144 octaves under the reference, which is less than 8 above the top score. |
| o | RN(factor x the sum of P v). The factor is 1 / (the sum of P), rounded down to 25 bits or more. |
| middle | RN(x + W o) |
| router | The first largest logit t wins. Its input is n RN(sigmoid(RN(t))). |
| h | RN(s(gate sum) x up sum). s errs from SiLU by less than rounding the gate, SiLU and the up sum may. It is 0 under -99 - 1/256, and at most 2^132. Gates under 2^-136 in size round toward 0. |
| x | RN(middle + the shared and the routed W h) |
| head | A logit is its sum, rounded up to 2^-10 nats. The safeguard's levels are exact. |

A GPU rounds more often: the norm, q and k before the turn, both sums of a neuron, and each update before it is added. Every step here lies within the worst case of the roundings that it replaces. The two curves aren't correctly rounded, though, and the ratio of a weight to the top key's can be off by 0.00742, where one rounding gives 0.0039. At a gate that is already a bf16 number, s is off by up to 0.0095 between -8 and 8, and 0.085 in the tail. At any sum these are 0.0134 and 0.091. These bounds are proved in Lean, but the comparison with a GPU's worst case is only computed. Neither curve is monotone. So G = 0 means this function's reply, which needn't be a GPU's.

The weights' format is wider than a checkpoint. The turns are committed words for each layer and position. Under the listed keys the commit proof holds them equal to a row of a public menu (base 500,000; statement/FIXES.md, section 2), though crafted weights can still add a window or a bias by position; without that fix they are free in [-7, 7]. Under these keys it also shows one epsilon and one whole width for all norms, even groups of heads and no router in dense layers, which weights can still bend (the fix strict, section 4 there). Without strict a width needn't be whole, and a head may read any key head. Converters lay heads in strict's order, idle ones on an idle key head if there is one, and so write q's and o's matrices anew (5 GB).

**One commitment with long requests.** Under examples/bf16.model (paired keys; the record's key "long") the commit key and commit program are those of functions/far (its FUNCTION.md). Scale and, with one entry of rotary, turns are then public numbers, the commitment names Llama 4's order of layers and base, and row 8,191 is shut (spec/ENDS.md, section 6). No keeps its number. Nothing relates the two functions' replies, and crafted weights can act as two models. Nothing ties the other listed keys' commitment to this.

## 2 A rounding without its sum
A sum S has up to 1,262 bits, and is never laid. An entry's planes name a cell, the end of it that is nearest to S, a power of two B and an integer D (gadgets.py). Put

    phi = (S - boundary) B - D.

An honest phi lies in [0, 1). The one rule on S is that for each block of 4,096 entries, the sum of phi (1 - phi) equals a hashed number that isn't negative. Then no |phi - 1/2| passes 32. D keeps 32 away from 0, on the cell's side, and 512 / B is at most half the cell. So **S lies in the named cell.** For a sum on its boundary, D is 0 and B so large that no other multiple of the grid passes.

That fixes the value, which is all that other rules read. It doesn't fix the planes, as a prescribed table needs. Its reference is the one setting with phi in [0, 1) and D in [-512, 512). Only the queried copies show these two, the first by a second entry whose sum is phi.

## 3 Tables and stages
A layer has one stage. Counted from the stage after its pass:

| stage | prescribed | hashed | weights that close |
|-|-|-|-|
| 0 | scores, neurons | the router's gaps | |
| 1 | q, k and v, middle | the words of queries, route and second norm | the neurons' |
| 2 | | o, the layer's input x, the first norm's words | the others |

The rules of o and of the new x are batched in at stage 0. Blocks' numbers and second entries are hashed and close where their rules are batched in. Factors and references are long hashed numbers with rules of degree two (CALLS.md).

## Limits
- curves.json comes from a search that isn't here, on the curves alone and no model.
- Since it rounds otherwise than a GPU (section 1), a crafted file can be one model here and another in ordinary bf16, by a near tie in the router, a cancellation or a normed channel under 2^-133 (toys agreed on 5 to 8 of 72 tokens). A real server's replies seldom get G = 0; those of writer/ do.
- Its shape holds Llama-like models with heads of up to 128 and one routed expert a token, without biases or norms on q and k, which leaves out Llama 4 Scout. No trained model but Maverick has been proved in it.
- Its accuracy was read once at each length, on reused, mostly English texts (guide/performance.md). No kind of text up to 1K was worse than under vLLM. Past 1K, with bars set ahead and over vLLM's bf16, its gap and capped KL to float32 were 0.92 (up to 0.99) and 0.86 to 2K, 0.94 and 0.87 to 4K, and 0.91 and 0.85 to 8K, with prompts; on replies alone 0.94 and 0.87. On 43 other texts the gap was 0.91 from 1K to 4K, 0.92 (up to 1.05) to 8K, and 1.04 (up to 1.16) under 1K. By count, none of 355 long and 32 odd texts would fill a card's heap in whole slots: the fullest took 297 and 648 MB of about 1,200. The read ran the prover's calls without proofs; in batches of format I, at all four lengths, these had the proofs' first choices, on replies of 40 tokens. 45 of its texts are windows of code (spec/LIMITS.md, "The functions").
- Its weights serve 8,192 positions, of which the safeguard's question leaves 8,169 ids. run/ books one less, and paired keys take no more. A card takes 13 slots of 1,024 positions, 6 of 2,048 (shared, 5 of 2,304), 2 of 4,096 or 1 of 8,192. That one fills it, so a classifier, which takes two slots, ends at 4K: some buffers wait on the host (--rest, which run/long/fit.py finds), and a model with experts in every layer may not fit. Odd texts of that length can fill half the card's heap, or go on to the host's ([history](../../HISTORY.md#planning-keys-and-other-steps)).
- With one request a card, a delay, the slow route or a batch that is held back tells of one among 8 requests, and of one request to whoever sent the other 7, or if it is proved alone (examples/bf16-single.par, whose keys aren't listed).
- Every input has a witness, but not always the memory or the time (spec/LIMITS.md, "Machines"). A logit with bits under 2^-82, over 2^12 in size, or in a tile with over 24 far smaller or larger inputs, takes 16 to 112 bytes of heap, and up to as much again for its margin. A file that makes all logits such, as one very small gain in the last norm does, needs a --host-heap of 26 to 370 GB a card with Maverick's vocabulary (counted). A host of 2 TB has room for about 130. The head takes up to 7,168 rows at once, or one slot. A smaller at_once needs less in proportion, down to one slot, so weights of that kind have no proof in long slots.
- Its time also follows the weights' ranges, how far values spread and how many sums are long. A 0 gets the dense work of a usual value, and so never the extra that about 1 term in 70 takes. Too many long sums spill to the host, with a delay of seconds that shows. Past 8 GB a card, or if a card that spills falls far behind, the server starts again with 64. By count, these hold any values only at one slot of 1,024 positions a card, so a larger batch of wild values can still fail, and is then held back. Past 1,024 positions this route has proved only a few batches at 8K, in another format (run/ROOMS.md). If all scores of a layer were long, they would take 4.5 to 22 GB a card at 1K, 8 to 41 at 2K, 11 to 54 at 4K and 22 to 108 at 8K (counted).
- Its copies take heap too, at the queried places. So whether a batch that nearly fills a heap is kept depends on both challenges and secrets, and the column queries of its proof are skewed away from long sums. The bound on hiding doesn't count this, and is for batches that fit under all queries. In other formats no batch of Maverick at 1K used a thousandth of the first 8 GB, and none of a few longer ones any.
- Its folds of weights and activations (spec/MACHINE.md, section 14) take a 0 as a usual number, but skip the limbs that only unusual numbers fill, so those cost more.
- With --padding skip, absent bf16 experts take no memory. So a batch too large for the whole shape's weights shows that the model has fewer experts.
- Its first table and copy keep over 700 GB of trees.
- Lean's programs are built to take the shapes of spec/TAKEN.md, and have kept only some. A key is shown sound once they have kept it, with a random oracle; the listed files pass no keep, and rest on readable/ (guide/what-is-proved.md). Lean's cosets are this code's only at 2^32 points each.
- Drawn primes and the advice's tests are proved rules of Lean's checker; no theorem states the advice alone. The primes make hiding statistical, within 2^-187 by the audit's count (in format I), at all four lengths; Lean's prover instead may drop a first attempt, with chance at most 2^-180. A round takes up to 23 bits of work, and a commit proof's 24.
- Of exact rules, only the planner and not the audit checks their lengths, the widths of root B's ranges and that a closing identity can't wrap. Only honest proofs test the factors eps pi.
- The audit finds the advice's tests and the order of their challenges; only honest proofs show that a masked operand's term reaches the right entries, and that S sums nothing secret.
