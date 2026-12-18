# One shape in bf16 for several kinds of blocks

functions/hybrid is a bounded shape (HIDING.md, section 5) whose layers hold some of four kinds: attention and Mamba-2 as *mixers*, gated neurons (dense, or one expert a token) and squared ones (several experts) as *halves*. Its FUNCTION.md says what is computed, CALLS.md names the words, and functions/exact has all that isn't named here. PROTOCOL.md holds as it stands but for section 2 below, which changes steps of the stage; Lean defines bits, vacancies and idle entries (KL/MixTenants), and takes houses by keep's general rules (listed files pass no keep: here and below readable/ stands for it). guide/what-is-proved.md says what is proved, and guide/weight-hiding.md, run/README.md and run/ROOMS.md what has run; blind tests from 1K to 8K (earlier keys; under these, at 8K, a small one didn't tell them apart) didn't tell the two models apart, and two leans by model, at 4K and 8K, didn't repeat on 720 fresh batches a model, nor did a scorer's at 8K (AUC 0.55, there 0.51), which a close variant showed once (0.57, then 0.51 by the same providers); a small lean the other way (pooled with hidden's), one batch of 2,880 past a bar of the earlier tests (equal by PRF key), a bit that read low at 8K (p = 0.014 over five sets, one-sided, after the look; mostly from one) and a forerunner's failed bar are unexplained.

## 1 The shape
It is one function, with one batch program, circuit, late circuit and index for each key, and no words of a class, pages or tiles. With n and n' the two normed inputs of a layer,

    middle = RN(x + W_o o(n) + W_m g(n)),    x' = RN(middle + gated(n') + squared(n')).

Layer i has the terms, tables, weights and words of just the kinds that the text offers there, at the shape's sizes; without a half x' is middle, and there is no n'. These *kinds* are public. The listed text offers all four throughout, and else the line-up ends in "kinds N" and a sum for each layer (Mamba 1, attention 2, gated 4, squared 8). A model leaves 0 in the weights of a kind that it doesn't take, and past its own sizes. Such a kind adds exactly 0, and RN keeps a bf16 number, so a block without a partner costs no rounding.

**A model's numbers** (widths, epsilons, turns, key heads, scales, counts of picks, rates) are small tensors among the weights. Constraints read them as secret factors, and no line of the verifier does, modulo p or q'. So S, late challenges, advice, column queries and the weights of carried claims are the same functions of the proof for all files, in proofs that pass the check ahead of release (HIDING.md, section 4).

**Idle heads.** A head has a bit a. Its constraints are those of functions/exact with a in four constants: masked = 1 - a (1 - later), the reference is 8 (word - a 2^260), the count of highest keys is a + others, and both constraints on the factor end in a x one. For a = 1 nothing changes. For a = 0 all keys are masked, so every P is 0 and o is 0, whatever the hashed words are. A score's setting is still fixed by its sum and its mask, which read only weights and earlier tables. Words 0 keep all constraints.

## 2 Tenants
A layer has two bits s among the weights, for its mixer and its half. A bit counts only where the layer has both kinds of its pair. Elsewhere nothing reads it and tables are as any, and a shape without such a layer has no bits. Kinds take *sides*: a table of side 0 (attention, gated) has s_T = s, and one of side 1 has s_T = 1 - s. Only q, kv, scores and o, Mamba's z, x, B and C and g, both neurons of gated and both of squared take a side. Such a table has a public *idle entry* c_T, its strict setting for the sum 0 (a score's is masked), the same in all places, slots and lanes, and 0 in unused rows.

**Houses.** Among the tables of one bit and sort (prescribed, coded, hashed) that close in one stage, those that save most by it are *tenants* of a *house* X; the others stay tables like any. X has shape (P, A, 1), the rows of the widest tenant, and no entry constraints. On each side the tenants' chunks take the pages 0, 1, ... in turn, and a tenant's places are the first of a page's. The numbers of places, **A**, Y', H, samples, the chain, u and the column queries know only X. A tenant is the virtual table

    T = s_T X|T + (1 - s_T) c_T.

From its root A on, all its own and entry constraints, late claims and fingerprints speak of that, whatever s is. X's reference is that of the tenants with s_T = 1, and 0 in all other places and rows.
- The copy C of X is hashed, folds to u in all rows as any copy, and is the house of its tenants' copies. Its runs hold m pages, where m divides every tenant's chunks, and groups don't pass a tenant's end. So C|T has those of X's queried places that are T's: the first of each page's and query's.
- A coded tenant (o, g) keeps words of its own, which fix its reference, and the fingerprint holds T and its copy to them.
- Second entries of copies share a hashed house. Its reference is its words, and it has a fingerprint and a copy as any hashed table.

**Step 5.** X and each T have a G, with "T = diag(G)", and z has the tenants' row values as further claims on X's pages, weighted 0 outside a tenant. With n_T entries in a row of T and |c_T| ones in a place's lane, batch in under a fresh challenge that trace G_X = the sum of trace G_T - (1 - s_T) n_T |c_T|. In a hashed house G_T has all of X's rows, and those past T's own are constrained to 0 as unused. X is bits, and tenants of one side don't overlap, so X is then 0 outside those with s_T = 1.

**Step 6.** A tenant's f is s_T f_X + (1 - s_T) lambda c_T, and s_T^2 = s_T. The second part leaves ahead of "lanes", as terms (1 - s_T) y. The first ends in weights s_T w on u and on its squares. Both are masked operands, and leave terms s_T y at the point that opens u. Each y is made of challenges and constants, and is linear in the advice. One sum-check of the y times the s_T, both masked, follows that opening, ahead of the one on the advice's deferred weights. The terms on s of all stages add up to one claim on the bits' limbs, whose oracle closes behind the last house.

**Sound,** for any bits s, which precede all challenges. If s_T = 0, T is c_T, which no message changes. It must meet T's own constraints, so it is loose and has the reference's outputs (SECURITY.md, 4.5), or as a coded table spells its words. If s_T = 1 and the decoded X exists, T is its part, and steps 2 to 5 test it as any table. If u differs from the reference's fold at a queried place, so does C from the reference: in a tenant with s_T = 1, whose copy then breaks a constraint, or elsewhere, against the trace of G_C. Late closings lean on T's being bits, which follows from X's and s. So a yes speaks of the function of section 1, and needs of section 5 the first five rows (bits, the form of live, one scale and one lift, ranges); the last two make the weights a member of the text. The errors are those of one more short sum-check and a few batchings a stage.

**Hiding.** s occurs only in masked operands and committed words, so HIDING.md, section 4 needs no further row. The terms on **A** have public weights, and the audit refuses a bare sum-check that reads s or a line that depends on it.

**The audit.** A yes tests one value of s. So plan/audit follows each term to its bit and side, counts pages, places and idle entries, computes on random numbers that a tenant's terms for both values have the same claims, finds the bits' set in the commit program, and a vacancy for each bit and side. Only while it plans does it find all those of section 5, by the planner's own list, and show that these leave each idle entry a witness; Lean's keep asks for all. How a tenant's row values lie on its pages, and where an opening places the limbs of bits and vacant tensors, only a yes with the other value shows, or Lean's keep, so keys that Lean hasn't kept rest on less. Sixteen of the 96 bits are 1 in both known members. It passes a tenant's chain of powers that is short or has other coins, doesn't hold that chain's weight to the pages and rows of a prescribed house, doesn't compare a tenant's draws with its house's, and misses a further sum onto the point at which the bits' terms end; by our reading Lean's keep covers the first two, and we haven't traced the others. It refuses some sound plans (coded tenants with unlike A, an idle entry of zeros), none known of this function.

## 3 Several experts a token
All constraints here are exact. N is the pool, K the room for picks, and live a word of each layer, 1 <= k <= K ones and then zeros.

**Cells.** An entry is as in functions/exact. *Square* has seven keys, the boundary 2^-20 edge E2 and the value 2^-42 size^2 F2, all four being forms. With high = 8 (u + 1), an inner cell needs k1 >= u, and at k1 = u also key + k2 >= 8, which one plane tells. Its outer cells are all under 0 and all from 2^15. *Sigmoid* has a one-hot of 200 keys, the boundary line 2^-13 and the value E1 E2 size rate. *Either* has two outer cells that meet at 0, and its outputs are below and zero. tests/hybrid_entries.py lists all settings: cells tile the line, no entry constraint is negative, loose settings agree on outputs, and one is strict.

**Picks.** Scores and ranks are hashed entries on seats 0, 1, ..., with rank = score + bonus - edge on the first N, and score - 1 < 0 on the others, whose logit is 0. [b] is the sum of b_i 2^i. With one-hots h_j on N seats, c_j the seat of h_j, and words that aren't negative:
1. c_0 = rise_0, c_j = c_(j-1) + live_j + rise_j, and c_j = (N - 1) (1 - live_j) + seat_j. So live picks rise strictly, and the others are N - 1.
2. last has one bit set, lower + spare + 1 = last, and [zero] = lower + last (1 + 2 higher). So last is a seat on the edge, and lower has those before it.
3. The sum over j of [h_j] - 2^(N-1) (1 - live_j) is [1 - below - zero] + lower + last. Both sides are sums of distinct powers of two, so the k live picks are the keys over the edge and those on it up to last.

That set is a beginning of the order by falling key and rising seat, of length k. So picks, edge and all words have one value, and exist as k <= K <= N.

**Shares.** score_j is the sum of h_j x score, total is the sum of live_j score_j plus 2^-66, and factor x total + under = 1 with under < total, on their grids. The entry share_j has the sum scale_j x factor x score_j, and a word equals its value.

**A departure.** Trained models have decayed neurons, whose terms lie up to 170 octaves under a sum. So the sums that are squared have a floor (steps of 2^-20 under 2^-13) and a clamp (2^15), which a GPU's bf16 lacks. Latent and shared sums read committed gains of their own, any bf16 numbers, and scale and lift take the powers back. The function is defined, and has a witness, for all such words. That they place a model's sums between floor and clamp is the converter's formula, and isn't proved.

**Order.** All of these, latent and y are hashed under the root A of the layer's stage, where their constraints are batched in. Neurons are prescribed. A picked neuron's sum reads h, latent and weights, and a shared one's middle, the norm's factor and weights, all of which close later. Only y and x read their values. Tops follow from the shape's sizes alone (experts_format.py), so every finite file and text has a witness.

## 4 State space
Entries are those of functions/exact, with one new cell. Words are hashed planes for each token and head. One-hots and cases are entry constraints; *exact* constraints are marked, and the others hold over p, where plan/bounds.py shows that none wraps.

**Cut.** t = 12102203 x 2^-23 (W n + bias). A piece (31 states), a power w = 2^e (13) and r under 2^22 name the cell from L = (base + r 2^-22) w to L + 2^-22 w. 25 pieces have a fixed e and tile [-40, 16); four with e >= 2 tile [16, 2^15); the first and last have r = 0 and reach 2^273 further. Two hashed sign entries hold t - start and end - t (exact), and no end's entry has the flag zero (exact; a sum of bits). Cells tile all t, so piece, e and r are fixed.

**Curves.** Each step of Horner's rule is one constraint, field = q x (top bits of r) + the piece's constant, and the next q is the field's top. A field is as wide as intervals give. So l, then each mantissa, is fixed and exists. l + rate = octave - below + above, piece, r (exact), where below and above are 0 but in the outer states: one spelling. So for l + depth, which lies in [-40, 23).

**Walk,** by induction along a text. depth + 8 jump = depth before + decay, or 24 at a first token, with depth under 8 by its planes and jump <= 4. With J the jump's one-hot, S_k = J_0 + ... + J_k, i the position in the slot and mark_k = 32 high + low from two one-hots, put a_k = i S_k - mark_k. Constraints: the laid p_k is a_k of the token before (0 at a first token), and a_k = the sum over j <= k of J_j (p_(k-j) + 1). The three k share a constraint as digits too far apart to carry. So E_k = i - a_k is the first token at most k jumps back, never in another text, and mark_k is E_k if S_k = 1, else 0 with E_k = i. Then window(i, j) = [j = i] + the sum of d_k (S_k [j < i] - [j < mark_k]), with d = (1 - 2^-8, 2^-8 - 2^-16, 2^-16), is 2^(-8 k) on E_k <= j < E_(k-1), and 0 for j > i.

**Whole.** A row's sums are s 2^(133 - f), f a hashed one-hot. A cell is h = floor(2 x sum) in [-2^15, 2^15), the value (h + 1) div 2, and *highest* says that h's top two bits differ. The count of highest + [f = 0] = 1 + others (exact). h at f - 1 fits just if h at f isn't highest, so f is the least that fits; at a smaller f an entry has no loose setting. f <= 252 serves |s| <= 2^132.

**g** is a store whose keys begin at 26, which takes the small cells. So it is a bf16 number and a multiple of 2^-29.

**Ranges.** y is a multiple of 2^-474, and under 2^430 since u window 2^e is under 2^15. Section 5 has the words' ranges.

**Late order.** Brackets move, nothing else (scan_folds.py). The claim on y folds channels: u x C's unit x sums (last sum-check on entries), states x C (inner), keys x x x B and the skip (rows), 2^e x reach and the units x B, C (values), high x low (powers). No sum-check is added. The prover gets the sums by dividing by u, under 2^20, so it may fail at a composite q' (under 2^-193); summing them instead never does. A convolution's sums give way at once: inner runs over tap and input, rows over W x taps. Over p a stage gains one sum-check.

**Idle.** Zero weights and rate = 128 give jump 3, depth 0, marks 0 and ages 0 at every token.

## 5 The commit proof
It has all of functions/exact's, with the fixes (statement/FIXES.md, sections 2 to 4), and these, each in all layers that have its tensors. G is the number of channels in a group of Mamba's.

| word | constraint | serves |
|-|-|-|
| s, a | bits | sections 1, 2 |
| live | bits; the sum of (2 j + 1) live_j is the square of their sum; live_0 = 1, and none from K on; where a layer's top_k runs from a to b, live_(a-1) = 1 if a > 1, and live_b = 0 if b < K | top_k |
| scale, lift | multiples of 2^-64 in [0, 2^56); scale = live x scale_0, lift = lift_0 | one gain a layer |
| rate | four pieces and their sum, multiples of 2^-20 in [-128, 128] | ranges |
| the group norm's width and epsilon | as any norm's, up to G; epsilon >= 2^-20 width; the width is G (the planner asks it under strict, which Lean demands of this shape) | ranges; public heads and groups |
| W_m, and squared's two maps into the stream | 0 past the width, as o and down | d_model |
| *vacancies,* where the bit counts: q, k, v, a; Mamba's maps to z, x, B and C, and the convolution's biases; gates and ups; both ups of squared | (1 - s_T) x the limbs = 0, under fresh challenges on tensors, cards, rows, columns and limbs, by one masked sum-check for each oracle | one mixer and one half a layer; a witness for every text |

Under a vacancy o, g or h is 0, so the kind adds nothing, whatever its other weights are. Left free, beside what FIXES.md lists: the kind, k within the text's top_k, scale and lift of each layer, the group norm's epsilon (it isn't the other norms'), the two further gains, bonus, skip, and muted heads, groups and experts.

## 6 The prover
Nothing here is meant to change a byte of a proof, which is argued and tested on toys, not proved. A slip in a table or weight spoils the proof, which the check ahead of release withholds. One in a mask wouldn't, so the audit takes "tenant" only on lines that touch no secret stream and end in what a stage tests. It doesn't see the private lists, which name the function's buffers alone. The GPU prover refuses a hollow buffer that a secret stream reaches.
- A line of the prover's, or a table in sums or lanes, may have "tenant": NAME, and is left out if the config's private list "vacant" has that name. Such a table's "pitch" replaces its A rounded up to blocks; the audit holds it to its house's, and the provers don't test it. "houses" in sums serves the audit.
- Under zero weights each large table and code of a kind has one entry throughout, for all texts. With --padding skip the GPU prover works one place of each row (MACHINE.md, "alike"), or of an item, if the entry counts a row's "items" and they take several places. Entries of that list with "hollow", their committed bits, weights without a live line and the private list "hollow" ({buffers, period}) take addresses but little memory (prover/hollow.cpp). Late sums on such tables go factor by factor. Under all options it leaves out vacant lines and idle heads, whose q it takes to be 0, and doesn't hold memory equal among models.

## 7 What shows
Each layer's kinds, their bounds and widths, Mamba's sizes, the most layers, the menu of turns, and HIDING.md, section 7. The bounds are close: with this tree's converters and at these sizes Maverick and Nemotron 3 Super are the known members with experts, and the second alone has Mamba. Small dense models with an unscaled base of 500,000 fit too, untried. Time, memory and the rate of batches that spill or are held back follow the member under all options. In Mamba rows with widely spread values take a slower route over the same keys, so time follows the texts too. So all providers take the slots and pace of the slowest.
