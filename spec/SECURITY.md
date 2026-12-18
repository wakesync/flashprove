# Why it is sound, and why it hides

This is an argument on paper. Sections 1 to 5 read a program as an interactive oracle proof: what a root commits is an oracle, an opening queries it, the request commitments are an oracle of which a client reads its own symbol, and a check without texts its part of those that it is handed, and the challenges are random. Section 6 compiles it. q = p - 2, Q = 2^127 and Q' = 2^125 count the challenges over p, over E and modulo a late prime. Steps are those of PROTOCOL.md, and LONG.md has the chain's argument. Letters are local to a section; e is a stage's number of errors only in 4.4 and the table's rows on tables.

## 1 The relation
A batch proves the relation of PROTOCOL.md, section 2, for each request that its holder checks; elsewhere the prover picks score and bits. The commit proof shows the first table's format. It and each link also fix a copy's outside points and answers, which fit no other w (PROTOCOL.md, section 13). The safeguard commitment has a format too: its words keep their sets. That format and function are the spec's members and eval isn't argued here; it rests on klv's keep with the spec (listed files: on readable/ and emit). An index's value holds the listed matrices, or public patterns' steps, and the circuit's file (4.8), which an honest indexer, apart from the provider, has compiled.

**Values.** An oracle's *list* holds the code words that agree with it on a share alpha of the columns, a little over sqrt(rate). Its *value* is the member that fits the answers at the outside points. With pads (binary roots and indexes have none) it is that member's message, pad and entries; members that differ only in the other coefficients count as one (2026/391, Lemma 9.1), and no term of a function reads these or the pad. A nonzero message has a nonzero sample of degree under the row's length, so the counts below stand; one fold also needs the rest (4.1), and opens no stack. If a member fits, the oracle is *good*; otherwise its value is 0. Empty rows, which no opening folds, are only further bytes of a leaf. The extractor outputs the values of the weights' oracles. Values fix every table's reference (PROTOCOL.md, section 2), and a table is *good* if its reference meets its own constraints and entry constraints.

**A function owes:**
- *One setting.* A place of a prescribed table has at most one, whatever field values its constraints read. It is enough if this holds for weights of the format. No entry constraint is negative, and its sum over a table or a copy is under p. The engine tests the sum. plan/unique.py tests the rest, where it is called (LIMITS.md).
- *Forcing.* If w has the format, all tables are good and all constraints hold, then a row's logits are F_w of the tokens up to that row (but for a shut row, which enters nothing that a client accepts: ENDS.md, section 6). For this plan/bounds.py shows that the constraints hold in the integers, but for exact ones and a few that are marked as needed mod p alone. It bounds a whole tensor by the widest range that tests it or a copy.
- *Totality.* For every such w and all valid requests that fit their places, with the question, there are such tables.

**A program owes** the orders of PROTOCOL.md, sections 3, 7 and 11. plan/audit/ tests them, but for what LIMITS.md lists.

## 2 The state
A transcript has a list of open *claims* about its values, and its state is 1 if all are true. A batch assumes both commitments' formats, their copies' ties and the index's value, and a commit proof its own index's value. Each of these is the first claim of another proof or of the indexer's checks, and the errors add up. Under them a batch's first claims are the running claim 0 = 0, that the stacks' oracles are good, and that tables still to be committed can make all constraints hold, the client's among them for some score. By forcing and totality, that is the relation. Scores and bits aren't fixed before their challenges, so these are bad if the values at any number fit a score, or bits, that the tables don't give.

- A prover's message adds claims, or replaces some by others that together imply them. So it never turns 0 into 1. A new oracle adds that it is good, but for request commitments and a tie's copy, which aren't opened so. A hashed table also lists every constraint and table that it completes, and the sheet of signs that these square to 1 (4.7).
- A challenge replaces claims as in section 3. It is *bad* if it turns 0 into 1, or if it is a pair of outside points at which two members of a list agree. Sections 4.1, 4.2 and 4.4 add further kinds, which don't depend on the state either.
- At the end no claim is left but the verifier's own checks.

So if the verifier accepts and no challenge was bad, every claim that was ever listed is true.

The state has all three running claims. An exact constraint speaks of integers: a decoded matrix's entry that isn't a bit counts as 0, and so does a word outside its range. The binary claim reads a word of an F_i as the parity of the integer nearest to 0. Other claims say that there is no such entry or word.

## 3 The table of reductions
Each row replaces a claim of the row before it. A prover's message has no error. A list at a share alpha has at most L = (alpha - rate) / (alpha^2 - rate) members (Johnson). B bounds the points of a line without mutual correlated agreement: 1025^5 n / rate^1.5 over the prime's square (FlashProve 0.16.0's protocol description, Lemma 5.13; the audit counts two folds by it), and (2 ceil(1 / 2 s) + 1)^3 n / (3 (rate - 1 / n)) at the share (1 + s) sqrt(rate), s at most 1/6, in any field (Dao, Kominers and Thaler, ePrint 2026/2056, Theorem 5.12). T, theta, tau, e and eps of openings are in 4.1.

| claim | step | it becomes | error |
|-|-|-|-|
| **a constraint** | challenges | part of the running claim | degree / q |
| **the running claim** | mu; eps (not if bare) | the same with the mask's sum | 1 / q |
| | each round | the same with one more variable bound | D / q, and 1 / q for each factor that carries an older term (one, or three with the running folds); up to 25 / q for a high-degree round (MACHINE.md, section 6) |
| | values, masked unless bare; eta | the running claim on the operands at r | 1 / q |
| **an oracle is good,** and the running claim holds on its value | the outside points | | 4.1 |
| | a later sheet | it is good; the sheet holds its rows under b, and before one fold their rest; the running claim holds on these | |
| | one row weight | a folded row agrees with the folded oracle on a share a_1, and fits the folds of the answers, the rest and the values under b | (T + theta + 1) / q + n / q^2 |
| | or two | the same for two rows, at the list's own share alpha | (rows x B + L) / q^2 |
| | a still later sheet | its folded rows do; the fit is a constraint | |
| | t positions | a constraint: they agree there | a_1^t or alpha^t |
| **a stack's oracle is good,** and the running claim holds with w F b | a sheet; row weights m | F + m W is the fold of the values; the running claim holds with w m (W b - v) | (rows x B + L) / q^2 + 1 / q |
| **the last rows are good,** and <W, M> = phi | the totals; e', e''; v', v''; positions; weights | checks | (J (B + L) + 1) / q^2 for J <= 3 oracles, with the largest B + L; alpha^t; 1 / q |
| **a client's values** are its tables' | challenges; the masked value | a constraint, and the client's check | 42 scores x 8 / q a client (more than 8 with more challenges: ENDS.md, section 2); 2^(bits) / q a number |
| **binary roots are good,** and the binary claim holds on their values | the outside points | | L^2 eps + 2^-136 |
| | mu; eps | the same with the mask's sum | 1 / Q |
| | a round of three variables | each folded oracle's list, at a_3 and then a_6, has a member that fits the folded answers, and the sum holds on these | (6 + the sum over roots and three lines of tau + L + 1) / Q, in the first also 2^-e a root |
| | a later root | its folded rows are those members | |
| | positions; eta | they give the folds of columns and answers; the binary claim | a_6^t; 1 / Q |
| **the binary claim,** on one folded row | mu; rounds | the same at one point | 1 / Q; 6 / Q each |
| | T and D digits of each sum, with every sum under 2^D < p; challenges | the F_i are bits; parts of the running claim | 132 / q |
| **bits equal these words** (a decoded matrix, or the last copy) | b1, b2, c1, c2, d | they are bits, and both give one sum in E | 5 x 2^-128 |
| | N, pi, h | they are bits; N is their sum mod p; R = pi + 2 h, pi is bits, h is in range; pi is the words' sum in E | |
| | the point; the binary challenge | they are bits; constraints for N and R; pi is bits; h is in range; a part of the binary claim | 390 / q + 1 / Q |
| **a tensor is whole** | 0/1 challenges | Z is within the words' range | 2^-120.6 for planes, 2^-121.9 for others |
| | the words; the ring's x | a constraint: the words are Z; they are within their range | 864 / q for x |
| | their bits, in a later sheet | constraints: the bits are bits and spell the words | |
| **tables are good,** and the running claim holds on their references | root A | a decoded matrix exists; it is 0 at numbers without a place; it is whole; it meets the own constraints and equals hashed words; its sums of x^2 - x and of the entry constraints are 0 (so it is bits, which the fingerprint's rows use); the running claim holds on it | |
| | c, c' and the samples' points | the four corners' syndromes have a decoded matrix, which is 0 at numbers without a place, and the running claim holds on it | (1 + 2^-115) / (p - e) + 2^-186 (4.4) |
| | the samples | also: they are true of it | |
| | each round of step 6, behind its slopes | the folded syndromes have a decoded matrix, of which the folded samples are true, which is 0 at numbers without a place, and the running claim holds on it | (e + 1 + degree) / q |
| | root E | constraints: u has the folded syndromes and samples, and is 0 at numbers without a place; u is within e places of the reference's fold; the running claim holds on u | |
| | column queries | u is the reference's fold at the queried places | (1 - 1/g)^(j (e + 1)) |
| | the copies | claims on the next stage's decoded matrix: it folds to u there and meets the source's constraints, or equals a hashed source's words | |
| **tables that share places** (MIXED.md) | a challenge for the traces; rounds on the terms y s | constraints on the house; a claim on the bits | as batching; as rounds |
| **exact constraints** | the prime | the same modulo q' | (L div 125) / P + 2^-193 |
| | late challenges; sum-checks | the late running claim, on claims | degree / Q' |
| | root B | each V is its sum, an exact constraint; the words are in range; the identity holds modulo p | |
| | X, then a challenge | part of the running claim | 81 / q |
| **advice holds the true numbers** | late challenges | the table's sum under them is the true numbers' modulo q'; both forms agree | (the challenges' count, at most 48) / Q' |
| | S, which the verifier tests | S is the table's sum in the integers | |
| | Y; challenges | constraints: S(Y) is that sum, and both forms agree | 28 / q |
| **the signs square to 1** | challenges, behind all stages | part of the running claim | 11 / q on eight cards |
| **the running claim,** on V and P alone | the wires W | they are good; constraints: W solves the index's circuit at x, and V's last words are the running folds' values; the running claim holds with wires for its numbers | |
| **entries lie in their sets** | counts; two points a set | constraints: the counts' digits are bits, and both products agree | (d / q)^2 < 2^-136 (in Lean once a card) |
| **a class's words are the committed ones** | their hash, or the wires W; challenges | a constraint on the oracle "words" | as batching |
| **words keep their limits,** masks are runs of ones, labels are one-hots | challenges | constraints, and sets for the limbs | as batching |
| **labels are one to one** on live chunks and tiles | a point; a challenge | a constraint: both sums of eq agree there | (the label's bits + 2) / q |
| **claims on tensors in tiles** | the rounds over columns, tensors' places and rows' places | claims on rows, with weights from the labels | as rounds |
| **a copy has the first table's rows** | its pads; two points; answers | a constraint: the answers are right; no other message of the copy's list fits them | L (L + 1) / 2 x (row length / q)^2 |
| **public patterns have their steps** | challenges | a constraint: the first table's rows are the index's | as batching |
| **an index's value is the true rows** (checked by the indexer) | the record's sample | the answers are the true rows' | under 2^-168, within the audit's term for outside points |
| **each listed matrix has its distances** | the hash | | up to about 2^-129 each, two a line, under 2^-125 for the list; outside the bound on a round |

Several oracles may draw their positions at once. The state then turns to 1 only if each false claim among theirs passes, so the error is the largest alpha^t and not their sum.

## 4 Lemmas
Our own, and not published lemmas as stated, are Lemma 4 and the form of the rest (4.1; CREDITS.md has its source), the bounds on binary roots and whole numbers (4.2, 4.3), the steps so named in 4.4, and the arguments of 4.5 to 4.8 and MATRIX.md, part II.

### 4.1 Openings
The tools are ePrint 2026/3053 (Theorem 3.1, Lemma 3.3: outside points and a small loss of agreement) and the sharper count of 2026/2930 (Theorem 3.4). plan/onefold.py has the numbers.

C is a Reed-Solomon code of length n and dimension k, or an interleaving of one. rate = k / n < a^2, and a < b < 1 are shares of the columns. L(b) and B(b) are section 3's L and second B at the share b. phi_z gives a row's values at m independent outside points, so a nonzero row has phi_z = 0 with chance eps <= (k / challenges)^m, (2 k / q)^m for points 3 x^2, or (2 k / 2^128)^m for a first table's, which are strings of 128 bits mod p.

For words u0, u1, call (x, c) a *pretender* if the code word c agrees with u0 + x u1 on a share b, and no (c0, c1) with c0 + x c1 = c agrees with (u0, u1) on a common share a.

1. **A line of code words holds at most T = (1 - a) / (b - a) pretenders.** Let (c0, c1) agree with (u0, u1) on a share a' < a. Each other column agrees for at most one x, and a pretender needs a share b - a' of them. So there are at most (1 - a') / (b - a') <= T.
2. **Triples.** There are at most P = B(b) L(b) pretenders, since x is one of the points that B(b) bounds. Let X count the ordered triples of them with distinct x that aren't on a line, and whose defect (x3 - x1)(c2 - c1) - (x2 - x1)(c3 - c1) has phi_z = 0. The mean of X over z, which is independent of u0 and u1, is at most P^3 eps. For any answers (y0, y1), let A be the x with a pretender that has phi_z(c) = y0 + x y1. Then g(|A|) <= X, for g(s) = s (s - 1) (s - T) above T and 0 below: two points of A fix a line, and all but T of A are off it.
3. **Challenges of the same verifier message cost nothing.** Let u0, u1 depend on the oracle and on challenges rho that are drawn with x. For tau > T, call z bad if the mean of X over rho exceeds g(tau): chance P^3 eps / g(tau). Otherwise the mean of |A| is at most tau, since g is convex and rises. So x is in A with chance tau / challenges.
4. **Each earlier one costs e bits.** Let lines j = 1..N follow one another, line j in verifier message u_j = 0, 1, ..., with shares a_0 < ... < a_N. Let Psi be the mean, over the challenges still to come, of the sum of X_j 2^(e u_j) / g_j(tau_j). It depends on oracle, z and challenges alone, and is a martingale. z is bad if Psi > 1, and a verifier message if it raises Psi by more than 2^e (chance 2^-e). Then before verifier message u, each of its lines has a mean X_j of at most g_j(tau_j).

**One row weight over p** is 2026/3053, Lemma 3.7 (by its Lemmas 3.3 and 3.6), with one batch of samples, univariate points and (1 - delta) n = ceil(a_0 n) - 1. A root's list and value are taken at a share a_0, and its positions test a_1. But for chance T / q + n / q^2 + Z over lambda, a code word that agrees with the fold on a_1 and fits the folded answers is the fold of a member that fits the answers. Rows and z fix that paper's Z. Lists over p and p^2 have at most L(a_0) members (Johnson), so the mean of Z^3 over z is under (3 L(a_0))^3 eps. The further 1 / q in the table is for false values under b, and the outside points err with (3 L q / theta)^3 eps. We take theta = T / 4, a_0 an eighth of the way from sqrt(rate) to a_1, and in Lemmas 2 to 4 tau = 1.25 T + 2. No theorem on correlated agreement is used here; Lean's proof uses the second B, and counts (rows x B + L) / q^2 + 2^-160 in place of n / q^2. Divide lambda by its first entry; challenges avoid 0 and 1, which costs a factor 1 / (1 - 2 rows / p).

**The rest** is fixed before the row weights, and the lemma holds for all answers, so for answers plus rest. A word that passes is the fold of the one member with these whole values. If that member's own answers aren't the sent ones, the fold fits but for the 1 / q that values under b have. Otherwise it has the value's message. So the points must tell both whole rows and messages apart, and the audit adds 2 (L x row length / q)^2.

**Two row weights** are one over the prime's square (points and positions: as in 2026/391, Lemmas 9.1 and 9.11). By mutual correlated agreement, either the positions meet a disagreement, or the folded rows are those of one member of the list. The outside points say which (or which message), with error at most 2 (L x row length / q)^2 for the interleaved code, and the values under b were fixed before the row weights. The last oracles take e', e'' as row weights.

**A running fold** rests on mutual correlated agreement alone. If F passes, then by it, once for each m, every W agrees with a member of its list wherever their fold agrees with F. These members agree on one set, so together they are one of at most L members of the stacked rows' list, and the outside points say which. So F is true, and a false v leaves the running claim false but for 1 / q over m, since w m (W b - v) is one linear form, and unless w is 0, which is the further 1 / q of the rounds that leave it. The tie's use of the first row weights is batched so too. A short row of weights may hold anything past its end. Tensors are padded to whole places, and padding and what lies past the end meet the weight 0.

**Bad whatever the state:** z with Z > theta / q or Psi > 1, a verifier message that raises Psi by 2^e, and one after which a member of the folded list fits the folded answers and rest without being the fold of a member with the value's message.

### 4.2 Binary roots
The rate is C x len / n. A root's value is taken at a_0, and its positions test a_6. Six lines of matrices (1 - r) u0 + r u1, in verifier messages 0, 0, 0, 1, 1, 1 (B holds for any number of rows: an x without agreement rules out a proper subspace of row combinations, so one combination would keep B + 1 such points). A verifier message errs with (6 + the sum over its lines and roots of tau + L(a_(j-1)) + 1) / 2^127, the first also with 2^-e for each root. The points add L(a_0)^2 eps, and every other binary challenge 2^-127. Conjugate points repeat a value too.

The chain's matrices share a verifier message with b1, b2, c1, c2 and d, on strings of their own, and the errors add. It is bad, whatever the state, if it gives a decoded matrix that isn't whole sums in range; so "it is bits" may be read off the claims on Z and G. That the F_i's words are bits is a claim of its own. The message N, pi, h is sound since the true R_j lie in [0, 2^w): b1, b2, c1, c2 and d have at most 128 ones each. So R = pi + 2 h mod p holds in the integers, and pi is the parity. No claim rests on another stage's.

A round is also bad if a member that didn't fit the answers fits their fold; its error covers that. If the F_i are bits, the true T's coefficients add up to under 2^D / g, with g the growth of a reduction (MACHINE.md, section 11), so its parities are true ones. The positions lie in t different cells. If cell i agrees on a share a_i, they all agree with chance e_t(a) / C(cells, t), which by Maclaurin's inequality is at most the t-th power of the mean share.

### 4.3 Whole numbers
|x| is the size of the integer nearest to 0 that is x mod p, and MACHINE.md, section 12, has the matrices.

**The chain.** If some |x| >= 8 R, Z is in range with chance at most (2^-8 + 2^-10 + 2 x 2^-12)^16 < 2^-120.6. Fix that index. Call k_t live if its sum over the index has size at least 2^(3-t) R or, for t = 4, is out of range. Given a live k_(t-1), each k_t has a bit of its own on it, and one of the bit's values makes k_t live. In windows, take the k by falling k xor j: no earlier one reads that bit. So any n sums of a level all die with chance at most 2^-n.

**The ring.** If Z is in range with chance over 2^-121.9, every |y| < 4 R. Fix an index and all other challenges, and let e be the share of passing triples. By convexity some b1 and b1' both pass on a share e1 >= e (e - 2^-128) of the pairs (b2, b3), and then some b2 and b2' on a share e1 (e1 - 2^-248) > 2^-488 of the b3. The signed sum of these eight Z is (b1 - b1')(b2 - b2')(b3 - b3') y, whose lowest coefficient is y or -y. It holds for each further Z with a range of its own; the audit and Lean add this error once for each range, Lean also that at x.

### 4.4 Stages and samples
After root A, a whole matrix that differs from bits in at most e places and has sum(x^2 - x) = 0 is bits, if that sum stays under p, which the audit tests (as in ePrint 2022/284, Lemma 5.2); it then keeps each entry constraint, and by *one setting* it is the reference. Where the next decoded matrix, which is bits, meets a source's constraints at a copied place, it is likewise the source's reference there. Step 5's batching and sum-check keep the claim that a decoded matrix exists and the running claim holds on it.

Step 6 follows the proof of ePrint 2026/2930, Theorem 3.4, for a linear code at list size 1 (cf. 2026/3053, Lemma 3.3). *Cited* are its Lemmas 3.7 to 3.9: a line of code words explains few challenges, three decodings off a line leave a nonzero *defect*, and samples that fit all three vanish on it. *Our own* are three steps: samples that read held syndromes and not rows, one set of points for all folds, carried by slopes, and the lemma on two folds. So the proof is written out. At these distances the Johnson radius exceeds half the distance of **A**' by at most three columns, so lists gain nothing. Let **A** carry its signs, which square to 1 (4.7 says why this may be assumed, also where points are called bad), and let two sides be one word under the stacked matrix. k <= 8 is the number of rounds of "lanes", n = k + 2 and M = n + 4. For a row weight l, sample j is T_j(l, rho_j), where T_j(l, x) is the sum over o of z_j[o] (l H)[o, x], multilinear in x.

Words are 0 at numbers without a place, and shortening keeps both distances.

**Why 3e.** The theorem takes all linear codes, and wants samples that seldom vanish on a nonzero code word (a zero evader, its Definition 2.2). Ours read a word D only through D **A**''. So they are 0 on every D with D **A**' = 0 and D **A**'' = 0, whatever the points, and there are such words. But the proof tries samples on defects alone. A defect combines three matrices, each within e places of the reference, so it has at most 3e places. A distance over 3e for **A** puts no such word among the blind ones, and nothing else uses it. Samples of the rows themselves are a zero evader as stated and need no **A**'', but weigh all of a stage's bits by field elements, which was slower (HISTORY.md).

**Two folds.** Let X have no decoded matrix. Then c X and c' X have one together with chance at most 1 / (p - e). For a set J of at most e places, the l whose fold is explained by changes inside J are a proper subspace W_J. A near l has one least J(l), since 2e is under the distance. If c and c' lie in one W_J, then for all but e values of t the change for c + t c' covers that for c', so c' lies in W_J(c + t c'). But c + t c' and c' are independent and uniform, so this has chance at most 1 / p for each t. (That challenges avoid 0 and 1 adds a factor under 1 + 2^-115.)

**A round.** Level i has the first i of the n variables bound, and a place's symbol is its values on the others. Its claim: a decoded matrix exists, the samples are true of it, and the running claim holds on it. For a challenge t of round i, let Z(t) be level i's decoded matrix, if there is one. For three such challenges the defect is D = (t_3 - t_1)(Z(t_2) - Z(t_1)) - (t_2 - t_1)(Z(t_3) - Z(t_1)). References, Y' and offsets are affine in t, so D **A**' = 0 and D has at most 3e places. If D isn't 0, then D **A**'' isn't, and sample j of D is a nonzero polynomial in the challenges of z_j and rho_j of degree g at most k + 17. D depends only on the corners, the earlier challenges and the t. Call the points *bad*, whatever the state, if all M samples vanish on some such D. This has chance under p^(n+2) (g / q)^M < 2^-186. (At level 1 a sample is two values; take the one on D's nonzero half.) Otherwise:
- Level i - 1 has no decoded matrix. The values sent are affine in t, so all samples vanish on each D of challenges that make the claim true. These D are 0, and the Z(t) lie on a line Z_0 + t Z_1 with the syndromes Y'. It differs from the reference's line in f > e places, each of which agrees at one t at most, and each t needs f - e of them. So there are at most f / (f - e) <= e + 1 such challenges (or two).
- It has one. Its fold is then level i's. A false sample stays false but at one t, since the claimed and the true line differ at rho_j,a (or at a corner), and a false running claim but at as many as its degree.

**Column queries.** Each offset meets each place of its group with chance at least 1 / g, and offsets are independent. That **A** lacks a distance counts twice for every line of the list, with no work ahead (MATRIX.md).

### 4.5 Exact constraints
Claims that an entry is a bit or a word in range stay out of the claim over p until the last closing that leans on them is over: a false term there could be offset by a later table that isn't its reference. For a table these are the claims on Z and on G, and its nearness to the reference; the fingerprint's polynomials may be drawn sooner. By Chebyshev's bounds P > 2^117.8 primes can be drawn.

A late challenge, and a late challenge less 1, lie in [1, 2^125 + 1], under q'. So for a prime q' (the fallback is one) they aren't 0 modulo q'. Nor is eps pi, by which late sum-checks scale all other terms. A composite q' is bad at the prime already.

A false constraint has an entry n / 2^e with 0 < |n| < 2^L, fixed before q'. The planner bounds L for any bits in the tables, and Lean for any field elements, read nearest 0, so its L is larger. The 2^-193 is for the fallback (under 2^-360) and for a composite q': at most half of all bases pass for one. The planner also bounds the identity's coefficients, from the sizes of the digits, of the limbs and of the words' ranges.

A prescribed table's own constraints may be looser than its copy's. For the entries of functions/exact, with a given sum, a setting of one entry's planes is:
- *loose* if it meets its site's entry constraints, a score's constraint for its mask, and |phi - 1/2| <= 32, which its block's constraint implies. All loose settings have the same *outputs*: value, highest and masked.
- *strict* if also phi is in [0, 1) and D in [-512, 512), as a copy shows. At most one is.

The reference is defined site by site, since a sum reads the outputs of earlier sites, in its own place too. An entry's is its strict setting, or else its first loose one (as for a sum just past its range), or else 0. So a copy that meets its constraints equals the reference, and a decoded matrix that meets the table's own has the reference's outputs, though perhaps other planes. Both hold once the other tables that the sums read have their references' outputs, which goes by induction. Such a table is good if every entry has a loose setting. A block's constraint is never claimed of its reference, and forcing doesn't assume it: the block's number is hashed under the table's root A, and the constraint speaks of the decoded matrix.

Until its root A, the state may therefore speak of such a table only through its outputs. A late claim ends plane by plane, since its a is spelled on rows, and so reaches only a table that is hashed or in its stage; in the second case it speaks of the decoded matrix. The planner asserts this, that no ordinary term reads such a table ahead of its stage, and that other constraints read only its outputs.

### 4.6 Advice
A residue x lies in the table as c = x + o and in a second form (MACHINE.md, section 14). Up to the next root A the terms speak of the true numbers, so a closing is as above. That root holds the table and adds the claim that each c is x + o. From there on the terms speak of the table's forms, which under this claim are the true digits, and the test and its batching replace the claim. This needs two orders: after root B only the claim over p reads a spelled array, and the table's stage begins after that batching and the sum-check on the deferred weights. The second form takes just the values 0 to q' - 1, and both are under 2^126, so their constraint says that c - o is a residue. If some c - o differs from x modulo q', so do the two sums that the verifier compares, but for the challenges' count over Q'. Then S is false; the table has at most 2^48 entries, so its true coefficients are under 2^121 and it is false modulo p, and at Y but for 28 / p.

### 4.7 Deferred terms, the index and the circuit
A masked public operand is a virtual tensor like any other. A bare sum-check is the plain one, which takes other open terms along as a masked one does.

The planes give **A** by the index's sums, where the partners of entries past the ends are 0. plan/audit/ wants an index program with the description, rows, layout and code of the batch's or commit proof's index, and lets this stack alone lack randomness and salts. That a batch's sums read them as MATRIX.md's **A** is left to klv's keep (listed files: readable/) or an honest proof's yes (LIMITS.md).

The signs are their sheet's value, which is fixed before all challenges of stages. Any signs keep both distances, so a prover gains nothing by picking them for a batch. All stages lean on the claim that they square to 1. So it stays out of the running claim until the terms on all u are reduced: a sign of 0 would free places, on which u could offset the false term. Until then a false claim keeps the state at 0, so 4.4 may assume it. The audit tests both orders.

P and V have linear terms alone, and P's row values have met their row weights before the delegation point. W's root adds the claim that its value solves the index's circuit at x. The indexer has compiled it, so the wires are the verifier's own numbers.

### 4.8 Commit proofs and indexes
If an entry isn't in its set, or a count is false, the two products differ as polynomials in the points, of degree under d = 2^w x the number of values in all sets, for counts of w bits. A program must keep d under 2^60. Different limbs give different linear factors under their challenges. In a tie, the copy's list and the tied rows were fixed before the points.

A twin's two tests say that the committed rows are the folds of both values, each with its own pad. If their entries differ in a common row, the folds of their difference meet the error of the further row, which is older than their weights, with chance 1 / q^2 (Lean uses the first fold alone, at 1 / q a message). Each first table has its own commit proof and twin against the same rows of the root, whose errors add (guide/what-is-proved.md, "Bits"). Each stack counts its shown points over all sites.

An index's root fixes its list and its description the true rows (under listed keys it is a label with 32 free bytes, which only our lists fix), and the sample follows both. So if the answers are the true rows', another member fits them with a first table's chance (section 6). Digest and sample precede all challenges. The audit wants the challenges on public patterns' steps to tell all entries apart and to reach both stacks.

## 5 The simulator
It gets the challenges, the layout, the requests, numbers, scores and bits of the clients that collude, the bits of all numbers that are handed out without texts, empty ones too, a judge model's pairs, the batch's key and, in long bf16, which program ran (a bit on weights and texts). Lean's also reads the prover's plans and the budget, and in some forms tables, queries or the safeguard. It makes every message of a masked sum-check, masked value or sample, answer, queried value and client's value uniform, and v', v'' too. Then it solves for three things: each colluding client's masks and those of numbers handed out, the values of g' as those of v' - e' M, and <W, g'> as <W, v'> - e' phi, with g'' alike. The advice's S, bare sum-checks, and the index's columns and siblings it computes from index, transcript and positions.

This is exactly the honest distribution. Each item of the first kind is its own fresh randomness, under a map that is onto, plus a function of other things: a sum-check has its masks (the map is triangular), a row its encoding randomness and pad, a client its mask, and v' has g'. No term reads a mask, and its sheet doesn't begin to close, before the mask is used; the other words of its sheet read none of that sheet's masks, so it may hide their folds; late masks serve the stage whose root A holds them; and after the delegation point masks come from sheets committed after it. So these can be ordered without a cycle. The items of the second kind follow from the checks, which an honest prover passes. In a commitment a row's encoding randomness must cover all positions ever opened, under all keys, and its pad all outside points. A point that was shown before repeats its values.

- *Binary roots.* A closing's 53 elements, and the last sum-check's messages, are a triangular map of its masks. A row's randomness, without a pad, spans all polynomials of degree under cards x `tails`. Each z has degree 2 over GF(2^64), so a row's answers and t values are t + 2 x points independent uniform words (equal or conjugate points repeat a value), and every other column still holds a uniform word in each row. N, pi, h, T and the folded rows are only committed.
- *Openings.* A row of a proof's own oracle has t + 2 random coefficients and a pad of m. Answers at up to as many points as the pad is long are the pad under a Vandermonde map, plus a function of the entries in its image, and opened columns are uniform by the other coefficients. Rests are only committed. In a commitment the count of points (16) and the pad's width rest on the prover and plan/audit/, not on Lean.
- *Bare sum-checks.* Other open terms reach only the coefficient of X, which isn't sent, so each message follows from operands and challenges. plan/audit/ tests that the operands are public. It takes the signs that the prover puts on its weights as cancelling those in its matrices. If they don't, the proof passes only within the errors of these rounds and later ones, so a prover that checks it withholds it.
- *Samples.* Each value and each slope has a mask of its own, from an earlier sheet. H isn't committed.
- *Signs.* Their sheet is as any other, and they are a masked operand.
- *Bits.* A client's opening is of its own number. Masks and salts are a number's own, so no other bits show (guide/weight-hiding.md says how far that is claimed).
- *Exact constraints.* Only the sum-checks send anything new; V, k and the carries are only committed. An honest proof passes for any q' that can be drawn, prime or not (the GPU prover's if it has no small factor): a division is exact, and k, the carries and each V come from the prover's own sums and keep their ranges. Hiding is statistical. A mask, 352 bits modulo q' < 2^126, is within 2^-226 of uniform, and q' is composite with chance under 2^-193 a stage, whatever the secrets; otherwise no challenge is 0, which is what masking needs. The audit adds these up and refuses 2^-180.
- *The circuit.* x is public, and W lies under encoding randomness. An index's row values and fold lie in sheets, like those of other stacks.

## 6 The compiled system
MACHINE.md, sections 1 and 5, is the transformation of Ben-Sasson, Chiesa and Spooner. A cheater with N hash queries then succeeds, on a program fixed ahead (under a label only a list fixes verifier/'s file: LIMITS.md; the listed commit programs and circuits were written after the published commitments' points were known), with chance about N x (the worst round's error) + (all rounds' errors) + a small multiple of N^2 / 2^256. In detail:

- Work of w bits comes before a challenge, so a query yields a challenge with chance 2^-w, and the round's error falls by as much. Opened columns aren't absorbed, since the root fixes them.
- The first table's outside points come from its root and key description alone, and a copy's from its tie. All programs read all rows of a first table, and of a copy, in one code and at one share, so all proofs see one value. Two members of a first table's list agree at its points with chance under 2^-168. The points of a table record, a tie or an index are uniform, and lie in a domain with chance under 2^-91. That is harmless: soundness counts only roots of a nonzero polynomial, an answer reads pad and entries while a column also reads the other coefficients, and the index is public.
- The challenges of one verifier message take different bits, but a stack's oracles share their positions, and a twin's stacks their row weights.
- The verifier program (PROGRAM.thin, which verifier/ runs) has the program's schedule, checks and final checks. plan/audit/ compares the first two, and plan/blind.py what they compute; both look for slips, not a maker's tricks. The program also refuses late messages that aren't residues, and checks the late circuits' outputs modulo q'. Random bytes never meet that refusal.
- A batch's own leaves have no salt. A row's randomness has two elements to spare (a binary one's four words) and the outside points miss the domain (over p if it has at most 2^31 points, which holds on up to 8 cards, and which audit and Lean test), so an unopened column holds a uniform element in each row. Every column ends in three of these, from empty rows if need be. All other leaves, but for the public indexes', and the request commitments have salts. Each number has four salts of its own: for commitment, reply, name and bits.
- Masks, encoding randomness, salts and filler are hashed from secret PRF keys of 256 bits. plan/audit/ checks that no two of them share an entry of a stream, and that no line changes one (up to the commitment, seal or message that takes it; behind a root it tests only that calls and masked messages don't read a sheet's masks; setups and folded trees' tails in part). It finds slips, not a hostile author. That the PRF keys are fresh, one for each first table, copy and root, is up to the prover. The signs have a stream of their own, and aren't fresh. Neither soundness nor the simulator depends on which, but time does (LIMITS.md).

The compiled simulator picks the challenges first and programs the hash to give them. A commit proof may take challenges before its first new root, as the safeguards' does with a public expression. No message is sent by then, so the simulator hashes these challenges as the prover does, like a first table's sample. It fails only if the verifier has asked for a programmed point or an unopened leaf, each of which has at least 256 bits that it doesn't know, so the distance grows by a small multiple of N x (roots and leaves) / 2^256.
