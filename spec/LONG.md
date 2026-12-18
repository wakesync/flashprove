# Long requests

A long request lies alone in a slot of a fixed number of positions, which token 0 pads. A program has slots of one *length* and a verifier key for it, its length key (room in code). Fillers take empty slots. The ends are those of ENDS.md, so yes, score and bits have the form of short requests'. LIMITS.md says what differs: the bars were set on short texts.

Past 8K tokens a request's bit planes for every score outgrow a card. There are two ways out.
- Ten-bit integers keep the ordinary protocol, and pay for every score, in more stages. Of this page they need only sections 11 and 12.
- So does the class far up to 128K, with a chunk of 8,192 tokens in each slot of its layers (functions/menu/FUNCTION.md).
- bf16 uses the chain of sections 1 to 9.

| numbers | lengths | attention | ends |
|-|-|-|-|
| ten bits | 16K, 32K, 64K, 128K and 256K tokens | by planes, functions/planes/WHOLE.md | section 11 |
| a class | 16K, 32K, 64K and 128K | by planes, functions/menu/FUNCTION.md | section 11 |
| bf16 | 16K, 32K, 64K and 128K | by the chain, functions/far/FUNCTION.md | section 10 |

- **Any length.** A request fits if prompt, reply and the safeguard's question fit the slot. A row reads only earlier rows, so within a line of this table its logits don't depend on the key's length, the slot or the padding. The lines are different functions, under different commitments. That of bf16 also serves the paired short keys, which prove another variant of the same model text. No key has a least length.
- **Longer texts** get no score. batches.py lets them meet the safeguard in pieces (ENDS.md, section 8), and run/ refuses them. Of the keys of a set only the longest cuts a text, though another set on the same commitments may hold it whole.
- **What shows.** All clients see length key and slots. So they know that no request is longer than the key's length, and that each was booked (run/ROOMS.md) for more than the next smaller one. The files show no finer length (time does, run/ROOMS.md), and clients can't tell a filler from a request, but by its number where batches.py deals, or by asking for all places (LIMITS.md). In ten bits the architecture shows: its sizes, which layers see all earlier keys, and all settings. In the class its bounds show, with chunks, segments, eight groups in Mamba, and pages for one such layer in four; it is built to hide which. In bf16 the bounded shape shows, which of its layers see all earlier keys, the base of the others' turns, and which of two programs ran.
- **A client's work** grows with the key's length (80 bytes and a few products a position) and, for a sampled reply, with its length: 12,628 hashes a token on Maverick, 16,384 in bf16.

The rest of this page has chain and ends. The *chain* proves attention's sums and commits nothing for a pair of query and key. It works in a further field, G = GF(2^127), with a running claim of its own. G's secrets are pairs of words under binary roots (PROTOCOL.md, section 5). "Late" means modulo a drawn prime q (section 8 there).

G's non-zero elements form a group of prime order l = 2^127 - 1. No hardness is used. CREDITS.md names the works behind chain, folded code and switch.

## 1 The machine (exact)
This section extends MACHINE.md.

**The field.**
- A buffer of kind **g127** has n elements of G = GF(2)[T] / (T^127 + T^63 + 1). An element is 16 bytes, little-endian, with the coefficient of T^i in bit i. Bit 127 is 0 (verifier/ refuses others, klv and proved/ drop it). An integer in the program lies in 0 .. 2^127 - 1 and names the element with its bits; the verifier takes that range on trust.
- Sixteen bytes are *read in G* by clearing their bit 127. A string's *challenge in G* is the first of these that is neither 0 nor 1: its bytes 0..15, its bytes 16..31, both read in G, and T.
- const, zero, sum, copy, eq, spread, coins, random, sumcheck and (for tests) send and check run over G if they have g127 buffers in place of all their field and int buffers. Such a line isn't late. For coins, entry i is the challenge in G of string i. For random, entry i is bytes 16 i..16 i + 15 of the secret stream's blocks 0, 1, ..., read in G. A sumcheck has challenges in G and 16 bytes an element, and the planner gives it masks (the audit and verifier/ refuse a bare one), and no fill, steep, slopes or last.
- **power** {dims, out: view, base: view, in: view}: out and base are g127, and in is field or int. Every entry that out names becomes the product of base^in over the indices that name it. A field element counts as the integer below p, an int isn't negative, and 0^0 = 1. If out is shared, no view depends on the card.
- **tobits** may read a g127 buffer, and the verifier can run it, on both kinds.
- **recast** {out: spot (planes), in: spot (g127 or field), n} (prover): the 16 n bytes as they lie. So an element is four rows of a place.
- **exponents** {out: spot (shared field), n, first}: with t = 1 + (string i mod (2^127 - 2)), out[2 i] = t mod 2^64 and out[2 i + 1] = t div 2^64, for i < n.
- A work has up to 28 bits.
- In a verifier program (MACHINE.md, section 17) these lines are clear, and G's sum-checks stay whole: their messages aren't inputs, but every verifier message counts. Their public operands may be closed forms, or {"has": [0, 1, 2], "each": true, "made": [factors]} in a summand of three dims. Its entry is the product of the factors' entries: a g127 view, which may have a list, or {base, in} for base^in as in power.

**Nets.**
- **order** {out: shared list of n, first}: number i is u64 i mod 4 of string i div 4, and out[i] counts the j with (number j, j) < (number i, i).
- **trees** {in: spot, size, pages, wires: spot (list), lines, width, rows, out: [spots]} (prover, each card for itself), in and out g127. Level 0 has r_0 = rows rows, and r_(l+1) is r_l / 2, plus 1 if that is odd and over 1, down to 1; rows is even or 1. Entry i < width of row j of page s lies at out[l] + (s r_l + j) width + i. In level 0 it is, for j < lines, in[s size + w] with w = wires[j width + i], or 1 if w >= size; its other rows stay as they are. In level l + 1 it is the product of rows 2 j and 2 j + 1 of level l, or 1 if 2 j >= r_l. With "top": true, out has one spot, which gets the last level, and level 0's other rows are 1.
- **copy** may go from a list to an int (prover).

**Folded codes.** A *folded message* has the keys {tail: spot (planes), in: spot (g127), count}, both "each"; the verifier reads only count. Its polynomial over K is f = sum c_i X^i. Card k's tail is 384 / cards words of 64 bits (two entries of planes, low first). The first 352 / cards give c_i from i = 352 k / cards on, and the others from i = 352 + 32 k / cards on. c_0 to c_351 are the encoding randomness, and c_352 to c_383 the pad, which belongs to the message (ePrint 2026/391, sections 9.1 and 9.2). For j < count and h < 2, c_(384 + 2 (k count + j) + h) is word h of card k's in[j].
- **foldcommit** {tree, n, a folded message}, n a power of two from 256 to 2^29. Leaf a < n is the first 32 bytes of BLAKE2b-512 of the 128 bytes f(x^j (beta_31 + point a)), j = 0..15, with no tag, salt or number; x^j is the u64 2^j, and nodes are as in any tree. Write the root, flush, and chain("root", root). A verifier message without work; z_i is its binary challenge i, i < 7. Send the answers: for each z_i the sum of c_j z_i^j over j >= 352. tree keeps the root, z and the answers.
- **foldopen** {trees: [{tree, a folded message}], n, t, cell, first} reads t strings. pos[q], q < t, is drawn from them as in bitopen, with cell a power of two from 1. For each tree in order, write its t leaves, by q, and then siblings as open does, from the list pos. The transcript takes none of these bytes, and the verifier checks the roots. A tree's *points* are v_(16 q + j) = x^j (beta_31 + point pos[q]) and v_(16 t + i) = its z_i. Each tree keeps its points and their *values*: f(v_p) for p < 16 t, and else the answers.
- **foldweigh** {trees: [opened trees of one foldopen], first, phi: spot (ext)}, after a later work. It reads 16 t + 7 + (the number of trees) strings. eta_p is the binary challenge of string p, for p < 16 t + 7, and alpha that of string 16 t + 7 + the tree's number in the list. Each tree keeps the weights alpha eta_p. phi[0] gains the sum over trees and p of alpha eta_p x the value of v_p.

**Binary roots.** A piece may be a buffer of g127, as it lies. *Pair* (i, s) of a run of columns is its words 64 i + 2 s and the next, lo and hi, for s < 32.
- *Switched weights* on count columns are in G: {count, left: spot (32), right: spot (len), len, pages: spot (count / len)}, where pair (i, s) weighs left[s] right[i mod len] pages[i div len]; or {count, dense: spot (32 count)}, where it weighs dense[32 i + s]. Without len and pages, right has count entries. The spots are g127 and may depend on the card.
- **gather** {out: shared spot of 127 ext (the planner's M and eta have one more entry, M's 0), terms: [{in: "each" buffer (planes or g127), from, switched weights, sums}]} (prover). A term's columns are those of in from column "from" on. out[n] = the sum over terms, cards and pairs whose weight has bit n of lo + y hi. sums, beside left and right only, is an "each" buffer of 128 x 128 planes: its u64 number 64 n + r is the XOR of the words 64 i + r over the i whose right x pages has bit n.
- **bitfold** takes the term {at, switched weights, eta: shared spot of 127 ext, sums}, on the columns from "at" on. With psi(w) the sum of eta[n] over the bits n of w, lo gains psi(the pair's weight), and hi gains y times that. sums is gather's, and only the prover reads it.
- It also takes the term {at, count, from, folds: [at most 32 opened trees]}. On card k, for i < count, s < the list's length and h < 2, word 64 (at + i) + 2 s + h gains the sum over tree s's points of weight x v_p^(from + 2 (k count + i) + h). If from < 352, only the points with p < 16 t count. The planner gives such a list three pieces and terms, from 0, 352 and 384.
- With nested roots (MACHINE.md, section 11) a piece of g127 counts as four planes an element. Both kinds of terms then have at, shape and R (and words and bits) as a term on a table with one cut, where S = J2 R / 2 is a multiple of 64, and start. They stand in **bitweigh** too, without sums. Their words weigh as above, with the piece's column start + i in place of column at + i. Column c is slice c mod (S / 64) of the long place c div (S / 64).

**Memory and hints.** None changes a result.
- The built-in calls "park" (args {key}, bufs {in}) and "unpark" (args {key}, bufs {out}) copy a buffer's bytes to the host and back, each card its own. A key is a string, and the host keeps its bytes until their last unpark. "await" ends an unpark, as it does a fetch. The arg "rows" may say into how many rows the buffer is cut where the private config names its padding. A park ends before the next line, unless the next line to write its buffer is an await.
- A buffer may have "units": [size, key]. It is then runs of size entries (an int: in every digit), and the config's private "live": {key: [numbers]} promises that the runs not listed are 0 (int) or 1 (g127) on all cards. With [size, key, first], run i has the number first + i, and with [size, key, first, n, stride] the number first + (i div n) stride + i mod n. A prover need hold only the listed runs. Of states, the others are never read.
- power may have "logs": spot (field). Its entries 2 e and 2 e + 1 are t mod 2^64 and t div 2^64, where entry e of base's buffer is T^t.

## 2 What a function gives and gets
A *unit* is a layer with a head, and belongs to one card. A *band* is g rows (positions) of a unit, numbered m < g. A *cell* is a band with one key, and a *pair* is a cell with an m. A unit's cells lie in *tiles*, each a band with a block of keys, by a public list. A *page* is a run of tiles with n *places*, and a *lot* a range of pages of all units. Tiles that don't exist, and those that held words switch off, have no pairs.

A pair has *pushes* i = 0, 1, .... *Held* tables fix for each pair and push an integer *label* x_i, and a public *class* c_i < C_i. They are hashed, or prescribed by ordinary constraints that read only held tables of their layer and no challenge; then the reference counts, and that the table is good is a bounding constraint. Each push j > 0 *serves* an earlier one, with a public phi_j on all integers that is >= 0 on j's table, and x_i = d_i less the phi_j(x_j) of the pushes that serve i. Class c of push i has the *table* 0 .. X_(i,c) - 1. Unless a *bounding* constraint fails, all x_i + lift_i lie in 1 .. D_i, as do those of the tables; the function's page derives this range from the widths and constraints of its tables. A pair's *weight* is hi[x div w] lo[x mod w] for x = x_0 < J w and class 0, with public dyadic hi and integers 0 <= lo < 2^12; else it is 0.

Exact constraints may read *implicit* sums over a row's pairs, of weight x (a held tensor of the key, or 1). The function proves terms modulo p on

    e[h, cell] = sum over pairs and pushes of  t[m, i, h] (d_i + lift_i) + t'[m, i, h] c_i,     h < 2, public t, t' < 2^64.

Unless a bounding constraint fails, |e| < 2^105, and honest e aren't negative. It gets that every label lies in its table. Bounding constraints are batched in only in step 8; functions/far/FUNCTION.md has them in sections 4 and 5.

**Carrying.** In a layer's stage, late sum-checks bring all terms on its implicit sums to one point: a[unit, band] a'[m] (c_0 total + sum c_d mix_d). Read these three as integers. F[m] is the sum without a', and V the sum of a'[m] F[m]. V is carried (PROTOCOL.md, section 8) as two numbers, lo + 2^512 hi. The prover keeps F. All that fixes these sums must be hashed before that stage draws its prime. That may be a table from which the function computes a key or value whose own table is hashed or closes later. The sums then mean those over the function's own keys and values, and the later table's constraints tie it to them.

## 3 G's running claim
Batching and sum-checks are PROTOCOL.md's. Masks are pairs of the *pool*, a random piece of a binary root that is hashed before G's first message. All other terms end on pairs too, and are deferred to the switch.

**Switch.** Take the terms sum w_i sum_b c_b (bit b of pair i), b < 128, with one c. c_b = T^b (0 for b = 127) reads a pair as an element. For n < 127, M_n is the sum in E of the pairs lo + y hi whose w_i has bit n. Spell the M_n in a sheet, like binary masks. The terms become sum T^n c_b (bit b of M_n). After that sheet's answers and a work, the eta_n are binary challenges, and the binary claim gains sum eta_n M_n + sum psi(w_i) (lo + y hi).

**End.** All terms of G now lie on spelled bits. For j < 128 (the last number is 0), the same sheet holds the 32 digits of the number of set bits whose weight has bit j. At the binary end it is batched in that all these are bits, that the digits spell those numbers, and that the lowest are the bits of G's phi.

## 4 Nets
One draw serves all pages.
1. *Lines* (a setting, off by default; else a place is a line). Work 28. Place n lies on the edge numbered by its rank among 23^4 numbers. Edge (a, b, c, d) mod 23 lies on line (b, c, d), slot a, and on line 23^3 + (a, c + a b, d + a c), slot b.
2. Work. Take a prime q' and put line i in row i div (q' - 1). For each of T *trials* draw a shift mod q' a row: the line falls in *bucket* (i mod (q' - 1) + shift) mod q'. For each trial there are I *items*, each with a random bit a bucket. (T, I, q') is (10, 16, 1289), in a program that runs rarely (10, 16, 2053), and with lines (16, 8, 251).

sig[item, place] adds the item's bits at the place's lines.

**Lemma.** Fix numbers on a page, in Z_p or Z_l, not all 0. All line sums vanish only if no line has just one of the s places that aren't 0. The graph of lines and edges has girth 8, so s >= 8. For s = 8 the places must fill one of its 7,483,228,181 cycles of length 8, with x and -x in turn, which has chance under 2^-101.7, and all larger s were bounded by counts under 2^-113. So we charge 2^-101.4; these counts are computed, not proved. Without lines there is no such error. Otherwise all T I sums under sig do with (1 / q' + 2^-I)^T, which is under 2^-103.0, 2^-109.5 and 2^-111.7. For a row that isn't 0, filled up to q' entries, has q' different shifts, of which at most one cancels the other rows; and a bucket sum that isn't 0 spoils each item with chance a half.

The **power constraint** for values W, bases y_k and a hashed table S[page, k, item] of numbers of B bits says, for each page (here that of one unit) and item,

    product of W^sig  x  product over k and b < B of (1 + (y_k^(-2^b) + 1) x bit b of S[k])  =  1.

A value W = 0 makes the left side 0 for each item whose sig isn't 0 at its place. So the constraint fails unless all of them vanish there, which the lemma bounds, for the numbers that are 1 at this place and 0 elsewhere. An entry of S is a pair, and its bits from B on weigh 0 in both fields. The constraint is two or three trees: over a line's slots, a bucket's lines, and an item's buckets and bits. One sum-check a level, with pages bound last, leaves terms (on page) x (on place) W, and terms on S's bits.

## 5 The run
1. **Prime.** A stage of riders draws q, and all V return. One late sum-check over m, on the F, leaves all terms the same a[m]. Cut a[m] hi[j] mod q into *limbs* k < 3 of 42 bits. u[k, cell] is the integer sum over its pairs of limb k x lo (at 64K and 128K the prover's room for it is 0.25% short of its bound, which the challenges reach with chance about 2^-690 a batch by a heuristic, 2^-50 an entry by a short argument; the total program then serves). The terms now read a[unit, band] W[key] sum_k 2^(42 k) u[k], with W = c_0 + sum c_d v_d. With a second curve on further pieces, whose sum has a weight c_1 in place of W, each curve first has its own limbs and u. Step 2's first sum-check takes c_1, which is public, as a masked operand like W, and the term on it is a constant. So it leaves them one point and plain challenges s_1, s_2. From there on the limbs are those of a[m] (s_1 hi_1[j] + s_2 hi_2[j]), and one u serves both.
2. **Sums.** A late sum-check over (unit, key) parts W from u. The claims on W go to a table of the integers sum c_d v_d, which was hashed after its layer's stage and constrained against v in the next (or they are carried to a held v). One over (unit, tile) leaves (on k and page) x (on place) u. This ends in the late closing like a claim on integer weights, spelled in bytes. U is the fold of u over cards, units, k and pages, modulo p; it goes under root C, and the term moves to it. Draw a net. Hash S = sum sig u (B = 96) and the pool under a root of their own. Batch in, under challenges on items, that sum sig U is the same fold of S.
3. **Starts.** Only now, after a work, draw bases y_k = T^t by exponents, in a verifier message of their own. step_m0 is the product of y_k^(limb k x lo) for a pair's class and label. A cell's *start* is the product of its pairs' step_m0, or 0 if any label of any push is off its table; honestly it is the product of y_k^u[k]. By lot, batch in the power constraint for starts and S. It leaves sum beta x start, and a *state* is beta x start.
4. **Round (m, i).** h[c, x] is the sum of the states of all cells whose pair m has class c and label x at push i. foldcommit it. Work. Draw t, and t' if the push has several classes, by exponents, with z = T^t and z' = T^t'. Multiply each of these states by factor[c, x] = z^(x + lift) z'^c / step[c, x], where for i > 0 1 / step[x] = z^phi(x), with the z of the push that i serves in this row. The claim gains h (1 + factor), the change in the sum of all states.
5. Hash all h with their encoding randomness and pads again, under one binary root. Work 28; foldopen; work; foldweigh. A linear sum-check over (m, c, x) for each push brings the terms to switched weights.
6. **Ends.** Every state is now beta Y, with Y = T^(e[0] + 2^64 e[1]). Hash Y, and move the term to it. Draw a net. Hash S' = sum sig e (B = 120). Batch in modulo p, under challenges on card, unit, h, page and item, that it is; the term on e is the function's. By lot, batch in the power constraint for Y, S' and the bases T and T^(2^64).
7. One sum-check over places gives all terms on Y the same weights there, and one over (k, b) gives those on S and S' one c. Two switches follow: for the pool, h and Y, and for S and S'.
8. S and S' close in the next stage, and the held tables from there on, some layers a stage, with e's terms, the carried claims and the bounding constraints.

**With a circuit** (setting thin, which all programs of a key have). The whole run lies before the delegation point. The verifier program runs all lines over G (section 1), exponents, draw, foldcommit, foldopen, foldweigh, the limbs and a function's marked folds of long constants. With a second curve these are the limbs from s_1 and s_2 on, which it reads by lateturns, with four more "rounds". The circuit is fed t's halves, the nets' weights on places, the marked folds, and the End's weights on spelled bits and its term on G's phi. Four things change. Each card commits two numbers of its own for V, and one challenge takes all back. In step 2 a sum-check over (unit, band) goes ahead of one over the tiles. The weights on cells are advice, so U's term rides the next reduce, and that page is deferred until S is batched in; it is hashed after the rounds, which is sound since a residue has one value. Late claims on held tables have a second page a stage, which lies under the next held root or a root of its own. It is tested after the first, and one check of two entries ends both tests. A late circuit's outputs a, a' and c are deferred to the run's prime as the integers of their own. Two stages without tables go ahead of the run, so that the last pages close.

## 6 Why it is sound
The state lists the bounding constraints apart until step 8. Suppose that they hold. One of the running claims stays false. A false V makes the late one false, and its closing makes the first one false, with a term on u. If U is false, then by the lemma either its constraint is false or S is. With a false S the power constraint is false, since the bases come after S. With a label off its table a start is 0, and that constraint is false by section 4; that place was fixed before the net.

Before a round, let a cell's true state be beta times the z^(x + lift) z'^c of earlier rounds (less what later steps take back), times its steps from this round on. Let A[c, x] add these up by class and label, in the table or outside, without this round's step. Let B = A + h / step, with h = 0 outside. The round changes the claim's error by the sum of B (step + z^(x + lift) z'^c). If B = 0 the error stays. Otherwise it becomes a polynomial in z and z' that isn't constant and was fixed before them, and vanishes with chance at most (D + C) / l. h means the message, pad and words, of the members of its tree's list that fit the answers (two with different messages both do with chance (k / 2^127)^7, for k coefficients). Step 5 holds the second root to it: its polynomial is a member by the positions, and fits the answers by the outside points. At most 2^268 polynomials agree with a tree on the share of leaves that plan/chain/__init__.py's leaf_bits gives (Guruswami and Rudra 2008, section 4, with five shifts and 12 windows a leaf). This needs x to generate K's non-zero elements, and all points of all leaves to differ. Both were computed: x^((2^64 - 1) / r) isn't 1 for the seven primes r, and for d = 1..15 the linear system x^d (beta_31 + v) = beta_31 + v', with v and v' in the span of beta_0 .. beta_28, has no solution.

If the hashed Y is true, the error stays. Otherwise it is 0 somewhere, or its logarithms differ from e by numbers that were fixed before the net. Then S' is false or the power constraint is. Sums of e under sig stay under 2^125 in size, so the constraint on S' holds over the integers. A false M makes the binary claim false, but for 1 / 2^127; true ones keep G's, and its End is a constraint modulo p that can't wrap.

## 7 Zero knowledge
The verifier sees further roots and openings under encoding randomness, and masked sum-checks. A folded tree's answers are 14 words, uniform by its pad alone: that is X^352 times any polynomial of degree under 32, and each z has degree 2 over K (equal or conjugate points repeat a value). Its 16 t opened words, and 8 more in any other leaf, are uniform by its encoding randomness alone, since 16 (t + 2) <= 352. The table of HIDING.md, section 4, divides by no integer and so holds in G. No total, fold, state or M is sent. Dead pages differ only in the prover's time.

## 8 Errors
plan/chain/audit.py counts them for each program, beside those of PROTOCOL.md, section 15, such as a stage's samples and folds. kit.py adds up a key's two programs and their indexes. The table was counted in format I (HISTORY.md), the row on positions in II.

| challenge | each, before work | work |
|-|-|-|
| round (m, i) | (D + C) / l | so that all rounds stay under 2^-123.5 (2^-122 at 64K and 128K, 2^-125 in the total program) |
| foldopen | 2^-104 (total: 2^-108) | 28 |
| a net's shifts and items | 2^-103.0 (total: 2^-109.5) | 25 |
| with lines: its order; shifts and items | 2^-101.4; 2^-111.7 | 28; 20 |
| sum-check round or batching in G | 2^-125 | 13 (total: 18) |
| a folded tree's 7 points | 2^536 (k / 2^127)^7, at most 2^-220 | none |
| bases; foldweigh; a switch | 1 / (l - 1); 2^-126; 2^-127 | 13 (total: 18) for the bases |
| row weights, the worst verifier message | 2^-110.2 in first programs | 20, and more for many roots |
| the index's positions; the safeguards' | 2^-106; three bits less, in first programs | 24, as other positions |
| a round of bitfold | 2^-113.6 or so for each root | so that it stays under 2^-132 |

## 9 Sizes
These are of the first programs of functions/far, on 8 cards, with four cosets of the weights. The total programs have g = 256. A batch has 131,072 tokens. All but the gates was counted in format I (HISTORY.md).

| tokens a request | 16K | 32K | 64K | 128K |
|-|-|-|-|-|
| g | 256 | 256 | 512 | 512 |
| pages of a unit, near and far | 9, 8 | 9, 24 | 5, 28 | 5, 60 |
| lots of a run | 4 | 5 | 5 | 9 |

In [V](../HISTORY.md) their circuits had 24 to 25 million gates by klt, and those of the total programs 26 to 27 million gates.

## 10 Requests that take several slots
All requests of the batch take the same number of slots, their *parts*. A public list of the program says which part of which request each slot of each card holds. A row's position counts from its request's first part, so its noise, its next token and the question go on from one part to the next. For a safeguard, back() reaches into the part before, and totals are over all parts.

The head takes a *piece* of rows from every card in each turn, so a request meets several turns, each with challenges of its own.
1. The batch has a mask for each piece, and one more for each slot. A request's committed mask is the total of its own. All are committed before the first turn's challenges, in sheets that stay open until the last is used.
2. The score words (those of bf16: ENDS.md, section 4) lack pad and spare. These are a table on all rows, hashed with the last turn's, and all score words stay open until then.
3. After each turn's root come the challenges of ENDS.md, section 4, but for those of G and K, and one more for each card. For each card the prover sends its piece's mask plus that challenge times the combination of the rows.
4. After the last turn's root also come the challenges of G and K. For each slot the prover sends its mask plus their combination of its sums of near + pad and of far + spare.

A client's value is the total of all that was sent for its pieces and slots. Fix a score. The masks and the client's side were fixed before all these challenges, and the prover's side of a turn before that turn's. The last turn whose sides differ adds a polynomial in its own challenges that isn't constant, so a turn (the last one too, by G and K) errs with 42 x 9/p for each request, for which the audit counts 42 x 12/p, and 42 x 2/p more for G and K. The value of the bits is sent for each slot under a mask of its own, with the bits in a request's first part and else 0, and added up alike.

**input** (exact; ENDS.md, section 2) has first = the request's number, count = 1 and no spans. w is a list of m spots of shared field buffers, each as long as a single w, where m divides rows. A judged row t takes spot number t div (rows / m) for its fifth number.

## 11 Requests spread over the cards
A long request may be *spread*: request i fills slot i of all cards, and card c holds its positions from c x rows to (c + 1) x rows - 1. The batch's count is then the number of slots, and input's rows are those of all cards. The instructions stay, and there is no layout. functions/planes/ends.py has these ends. In the class far only the ends are spread, and a public map of spans leads to the layers' slots (functions/menu/long_ends.py).

A row's token, next token, noise, question and patterns go by its position in the request. A turn of the head takes whole slots, so all rows of a request meet the same challenges. The weights on the rows have a factor for the card and for each axis of a card's positions. functions/planes has five such axes, so a client's error is 42 x 12/p. The audit counts that, and refuses a higher degree. For a safeguard, back() at a card's first rows reads the last rows of the card before, a request starts only on card 0, and totals are over all cards.

The prover sends a value for each card and slot, under a mask of its own: the card's share of the client's value. A client's value and its committed mask are the totals over the cards, so it learns nothing of the shares but their total. The value of the bits is sent alike, with k times the bits on card 0 and else 0.

**Safeguards.** All of ENDS.md, sections 6 and 10, holds.
- A window, and the prompt of a classifier or a judge, may reach over several cards. Past 32 rows back() goes by whole spans: a public table gives the weight of row j of the span d earlier for row i of this one. A window of w rows adds about rows x w / 512 numbers to the program.
- A classifier needs an even number of slots. Keys past 8K take neither classifier nor judge.
- Numbers have 80 bits, so a count can name any row. Up to 2^20 rows a safeguard's comparison has at most 103 bits in integers (83 + log2 rows; in bf16 102 + log2 rows), and more, at most 124, if windows, comparisons or bias are set; the planner shows that no constraint wraps.

## 12 Additions to the other pages
Short requests use none of these.

**MACHINE.md.**
- **coinbits** into a list gives its entries the strings' bits. The verifier wants that list shared.
- A verifier program of the chain may have the lines spread, unpack and unroll.
- **draw** {out: shared list of m entries, n, first}: with lo_i = floor(i n / m), out[i] = lo_i + string i mod (lo_(i+1) - lo_i).
- **sums**: "lean": true only asks the prover to hold one dealing's first sums at a time.
- **latetape**: other lines may read its outs, and all entries of the first must be 0.

**The prover's own lines.** The GPU prover runs the file PROGRAM.own in place of the program, if there is one and its "plan" is the program's digest (ENDS.md); if the program has a "plan" of its own, that stays, and config's "of" has the digest as its "plan". It writes the same proof. Only the prover's lines differ, which are planned for the cards' memory (plan/long/own.py). kit.py makes no verifier key unless each such file agrees with its program and passes the audit.
- **commit** with "away": true lets the tree wait for its opening in the host's memory.

**SECURITY.md.** The chain has its own errors (section 8).
