# The parity-check matrix

**matrix** {out, fixed: the side (0 or 1), slots: S, dealings: [{k, block: c}, three of them], range: A, width: W}, with 5 <= k <= 11 (at most 10 in dealing 0), S <= 2^26 a multiple of every 2^k, c a multiple of 4, 2 <= A <= 256 and W <= 31. It reads no challenges. Bold **A** is the matrix (K in code lines), plain A this range. Stages use **A** with secret signs on its places, which each batch commits (PROTOCOL.md, section 10). **A** has S places; those past a stage's tables hold 0 bits.

Each *dealing* gives its own syndromes, and Y is those of dealings 0, 1, 2 in turn, m in all. A dealing has F = (k + 1) S / 2^k first sums, B = ceil(F / c) blocks (an even number, which the index needs) and 16 B syndromes.

## Dealing j
Each of eight tries gives its dealings, in turn, the next 8 S + 40 B c bytes of the strings below as their *stream*. word(i) is u64 number i of it. To *sort* indices by keys is to list them by ascending key, and equal keys by ascending index.

**Cubes.** Place x < S has the key word(x), and its *flip* is that key's lowest bit. Dealing 0 puts place x in slot x. Dealings 1 and 2 sort the places by their keys, and slot y gets the y-th of the list. Slot y is in *cube* y div 2^k, at *address* y mod 2^k.

**First sums.** A cube has k + 1 *halves*. Half q < k holds the addresses with bit q set, and half k those with bit 0 clear. For a row of bits, one a place,

    Z[cube (k + 1) + q] = (sum over the places of half q of (bit xor flip)) - 2^(k-2),

and Z[f] = 0 for F <= f < B c.

**Mix.** Sort the f < B c by the keys word(S + f), and let f_i be the i-th. For l < 16 let u(i, l) be the u16 at byte 8 (S + B c) + 2 (16 i + l) of the stream, and a(i, l) = (u(i, l) mod A) - (A div 2). The dealing's syndromes are

    Y[16 b + l] = 2^(W-1) + sum over the i with i div c = b of a(i, l) Z[f_i].

This is affine in the bits, Y = bits **A** + d, which defines **A** and d. Y *fits* if 0 <= Y < 2^W.

## The transpose
In each dealing, with its part of zeta, put t[f_i] = sum over l of a(i, l) zeta[16 (i div c) + l]. Then

    (K zeta)[x] = sum over the dealings of (1 - 2 flip) x (the sum of t over the halves that hold x),
    <d, zeta>   = 2^(W-1) (sum of zeta) + sum over the dealings and f of t[f] x (Z[f] of the zero row).

## Tries
A try *passes* unless four places x < S share their cube in all three dealings, which has chance under 2^-27 at the listed sizes. Both sides take the first try that passes, and the last one untested.

## Strings
A pair's string i is H(name | u64 i; 11), where the name is S, A and each dealing's k and c, as eight u32. Side 1 begins after side 0's eight tries. Nothing else is free: S, A, k and c are a line of plan/fixed.txt, W keeps the rule below, and each of a line's two distances fails with chance at most 2^-130 (klv lists names, v and two errors of its own a line, up to 1.012 x 2^-129, and takes any distance that is certified at these). This list is closed. It stands for the indexer's randomness, and a party other than the prover must make it honestly, since whoever edits it can try further names. We made it. Whoever derives keys may pick from it after seeing all its matrices, so the chances of all lines add up, once, and no work lowers them.

## Sides
A stage with two sides (PROTOCOL.md, section 7) stacks two matrices with the same fields, each tried by itself. A line with two sides speaks of such a pair. It serves one side too, whose words are words of the pair.

## Held syndromes
With "hashed": v in sums, **A**' (PROTOCOL.md, section 7) gives the syndromes 16 b + l with l < v, and **A**'' the others. **A**' is a matrix of the same law with v syndromes a block, so part II bounds it with h_v for h_16. A line of plan/fixed.txt ends in v, 9 to 11. It states the distance 3e + 1, for all syndromes, and has 2e + 1 for the hashed ones. SECURITY.md, 4.4, says why.

## Sizes
plan/matrices.py picks the fields and the group size of the column queries from plan/fixed.txt, for whose distances part II bounds the chance of a miss. The setting densest can make that group smaller. The file has the lines of the published programs and a few more, out of plan/ladder.txt, which only helps to size the stages. A toy for 1,000 places is {slots: 1024, dealings: [{k: 6, block: 56}, {k: 5, block: 96}, {k: 5, block: 48}], range: 16, width: 14}, with one side and v = 11.

## Width
2^(W-1) > sides x c (A div 2) 2^(k-2) + 2 for each dealing. A first sum is at most 2^(k-2) in size, so every syndrome fits, whatever the bits.

# Part II: the distance

**Claim.** For each line of plan/fixed.txt, a matrix drawn as above has a *word* (z not 0 with z **A** = 0 mod p) lighter than the listed distance 3e + 1 with chance at most 2^-130. The same holds for **A**' at 2e + 1.

plan/distance.py evaluates the bound below in floating point. Lean proves a variant with looser constants, from certificates, at up to 1.012 x 2^-129 a distance. CREDITS.md names its sources. Of p it uses only p > 2^16.

The field is too large to count words, so we count supports. Fix one of s places. A vector on it is *full* if it has no zero entry. For a space V of such vectors and x >= 1, the *potential* Phi_x(V) is x^(dim V) if V holds a full vector, and 0 otherwise. Equations are imposed one at a time, and each multiplies the mean potential by a known factor.

Treat sorts and flips as uniform; with 64-bit keys no event's chance grows by more than 1.002. Since all supports are summed, dealing 0 counts as a uniform dealing too.

## 1 Random equations
Let V hold a full vector and have dimension r on n coordinates, and take a form with independent coefficients there.
- If no coefficient takes a value with chance over q, the form vanishes on V with chance at most q^r (after Odlyzko).
- If they are uniform bits, or uniform signs, the chance is also at most L(n') = C(n', n' div 2) / 2^n' for any n' <= min(n, 64) (Littlewood and Offord, Erdos; for residues, Griggs).
- If they share a law, it is also at most rho_n, the chance that two sums of min(n, 256) div 2 of them are equal (by the inequality of means on their Fourier transforms).

## 2 The mix
A first sum is *live* if it isn't 0 on the word. Fix the set Z of live ones, and let V_Z be the space where all others vanish. In this section a full vector must also be non-zero on Z.

In a block with n live first sums, let r be the dimension of the space's image. A syndrome vanishes on the space with some chance a <= min(q^r, rho_n), and otherwise lowers both dimensions. So 16 of them multiply the potential by at most b(n) = max over r of h_16(r), where h_i(0) = 0, h_0 = 1 elsewhere, and

    h_(i+1)(r) = max over a of  a h_i(r) + (1 - a) h_i(r - 1) / x.

With Q = sum over n >= 1 of C(c, n) b(n) xi^n, a dealing with n >= 1 live first sums gives, on average over its sort and for any xi > 0, a factor of at most

    mix(n) = ((1 + Q)^B - 1) / (xi^n C(B c, n)),

and mix(0) = 1. The bound at n serves for larger n too, since b falls. A surviving word leaves a potential of at least x. So its chance is at most Phi_x(V_Z) / x times the three mix(n_j).

## 3 One cube
Only sets Z of which no member vanishes on all of V_Z can occur. To bound those with at most n members in a dealing, weigh each by eta^(|Z| - n), eta <= 1. Going through the forms in turn, the sum over Z of eta^|Z| F(V_Z) is, for any F >= 0, at most the sum over *all* sets I of imposed forms of

    eta^(forms outside I) (1 - eta)^(|I| - dimensions lost) F(V where I vanishes).

Let a cube hold n places of the support, with independent addresses and flips; outcomes with equal addresses may be left out. Let r(V) be V's dimension on these places, x' >= x, and F(V) = Phi_x(V) (x' / x)^r(V). If later forms leave at most F(V) f(r), with f(0) = 0, one more imposed form before them leaves at most F(V) times

    max over a of  a (1 - eta) f(r) + (1 - a - u) f(r - 1) / x',     a <= min(2^-r, L(n)).

For a half, call this D f: it is empty with chance 2^-n <= a, and with chance u = n 2^-n it holds one place and kills every full vector. For a form of uniform signs call it T f: u = 0, and a = 0 if r = n. Halves 0 and k together span their sum and their difference, which are two independent forms of signs. So the cube leaves at most F(V) G(r), where, from f = 1,

    G = sum over i < k of  C(k - 1, i) eta^(k-1-i) (eta^2 + 2 eta D + T T) D^i f.

For n <= 4 the term with all halves imposed is known better. Up to three distinct addresses are independent, so it is 0. Four carry a full vector only if they form a parallelogram, which has chance at most 3 (3/8)^k. That vector is one of uniform signs, which lies in V with chance at most 2^(r-4), and r - 1 dimensions are lost.

The cube's *weight* w(n) is the largest G(r) (x' / x)^r over r <= n, and w(0) = 1. (From n = 37 on, the program takes u = 0 and any a <= min(2^-r, L(37)). G then falls in r from 37 on, so w(n) <= w(37) (x' / x)^(n-37).)

## 4 Three dealings
A space's dimension is at most the sum of its dimensions on the cubes. So a dealing takes Phi_x to Phi_x' at the price of the product of its cubes' weights. Averaged over the dealing of s places into M cubes, that is at most

    [y^s] P(y)^M / C(S, s),     P(y) = sum over n <= 2^k of w(n) (2^k y)^n / n!.

Take the dealings in any order, with 1 <= x_0 <= x_1 <= x_2 after each. The first starts from Phi_1 = 1 on the whole space, where r = n in every cube. The mix comes last, at x_2. A word of weight s whose dealing j has n_j to n'_j live first sums thus has chance at most

    1 / (x_2 C(S, s)^2)  x  product over j of  mix_j(n_j) eta_j^(-n'_j) [y^s] P_j(y)^(M_j).

The program cuts each n_j into runs, picks order, x, eta and xi from grids, and adds all cases up. But for small s it bounds the coefficient by P(y)^M / y^s. The logarithm is then convex in s, so the ends of a range of weights bound all of it. Some cases are left out. A word with no live first sum has at least four places in each cube that it meets, so below weight 8 its try doesn't pass. If only two dealings have none, it lies in one cube of each, so the third's P ends at n = 3. Each further try is reached with chance under 2^-27, which adds a factor of 1 + 2^-26, and 2^-189 for the untested one.

## 5 Two sides
With two matrices stacked, a word has s places on one side and u <= s on the other, and either side may be the lighter. Each side has its own cubes, so a dealing gives [y^s] P^M [y^u] P^M, and the divisor is (C(S, s) C(S, u))^2. The program covers the pairs (s, u) by boxes, and checks their corners.

A block now mixes c first sums of each side. Lay the two sides' B c inputs over one another, and let n count the inputs that are live on either side. These are a uniform set of their size, and b falls, so mix(n) still holds. If n <= n', the lighter side's live inputs fall on the other's with chance at most n' / (B c) each, and drawing them without replacement only helps (Hoeffding). So the lighter side's cubes take eta + (1 - eta) n' / (B c) in place of eta.
