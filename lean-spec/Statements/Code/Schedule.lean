-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Schedule
import KL.Bin
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ENNReal Classical
namespace Statements

/-! **Arrays.** Let $F$ be a ring. _Arrays_ over $F$ are a family $\sigma$ of functions: for each $i \in \mathbb{N}$, the array $\sigma_i$ sends a list $l = (l_1, l_2, \dots)$ of natural numbers, an _index_, to an element of $F$, its _entry_ at $l$. -/
abbrev Arrays (F : Type) : Type := ℕ → List ℕ → F

/-! **Vectors of coins.** _Vectors of coins_ over $F$ are a family $\kappa$: for each pair $k$ of natural numbers, $\kappa_k$ has an entry $\kappa_k(i) \in F$ for each $i \in \mathbb{N}$. -/
abbrev CoinTable (F : Type) : Type := ℕ × ℕ → ℕ → F

/-! **Restriction to a shape.** A _shape_ is a list $(n_1, \dots, n_k)$ of natural numbers. An index $l$ lies _within_ it if $l$ has length $k$ and $l_i \le n_i$ for all $i$. The _restriction_ of an array to a shape has the array's entries within the shape, and the entry $0$ at every other index. -/
def within {F : Type} [Zero F] (shape : List ℕ) (array : List ℕ → F)
    (l : List ℕ) : F :=
  if List.Forall₂ (· ≤ ·) l shape then array l else 0

/-! **The number of an index.** The indices within a shape $(n_1, \dots, n_k)$ are numbered from $0$ in lexicographic order. The number of $l$ is $\sum_i l_i \prod_{j > i} (n_j + 1)$. -/
def flatIndex : List ℕ → List ℕ → ℕ
  | _ :: shape, i :: l =>
      i * (shape.map (· + 1)).prod + flatIndex shape l
  | _, _ => 0

/-! **The width of an array.** An entry of array $i$ is sent in 16 bytes if $i < 2^{32}$, and in 8 bytes otherwise. -/
def entryWidth (id : ℕ) : ℕ := if id < 2 ^ 32 then 16 else 8

/-! **An array from bytes.** Bytes give an array of a shape over $\mathbb{F}$: its entries, in the order of their indices, are the residues of the numbers that successive runs of $n$ bytes spell (`number`), where $n$ is the width. -/
def entriesOf (width : ℕ) (shape : List ℕ) (bytes : Bytes) :
    List ℕ → Scalar :=
  within shape fun l =>
    (number ((bytes.drop (width * flatIndex shape l)).take width) : ℕ)

/-! **The indices within a shape.** The indices within a shape can be listed in lexicographic order. -/
def indicesWithin : List ℕ → List (List ℕ)
  | [] => [[]]
  | n :: shape => (List.range (n + 1)).flatMap fun i =>
      (indicesWithin shape).map (i :: ·)

/-! **Bytes from an array.** Conversely, the bytes of an array over $\mathbb{F}$ list its entries within a shape, each as the $n$ lowest bytes of its least non-negative representative. -/
def bytesOf (width : ℕ) (shape : List ℕ) (array : List ℕ → Scalar) :
    Bytes :=
  (indicesWithin shape).flatMap fun l =>
    littleEndian width (array l).val

/-! **The scalar of a coin.** The _scalar_ of a number $n$ is the residue of $2 + (n \bmod (q - 2))$. -/
def coinOf (n : ℕ) : Scalar := (2 + n % (modulus - 2) : ℕ)

/-! **The numbers of a toss.** A toss gives a list of strings, which are divided into consecutive runs of given lengths, numbered from $0$. The number $\xi_k(i)$ is what string $i$ of run $k$ spells (`number`), or $0$ if the run has no string $i$. -/
def numbersOf (counts : List ℕ) (strings : List Bytes) (run i : ℕ) :
    ℕ :=
  if i < counts.getD run 0 then
    number (strings.getD ((counts.take run).sum + i) [])
  else 0

/-! **The value of a factor.** Let $\sigma$ be arrays and $\kappa$ coins over a commutative ring (`Arrays`). The _value_ of a factor at an index $l$, where a missing $l_i$ counts as $0$, is as follows:

- `leaf`: for an array $i$, the entry $\sigma_i(l)$;
- `power`: for a power of an array $i$, the power $\sigma_i(l_2, l_3, \dots)^{l_1}$;
- `vec`: for coins $k$, the entry $\kappa_k(l_1)$;
- `pow`: for a power of a coin, with exponent $n$, the power $\kappa_k(0)^n$;
- `bit`: for a bit $n$ of a coin, $\kappa_k(0)$ if bit $n$ of $l_1$ is $1$, and $1 - \kappa_k(0)$ otherwise;
- `tie`: for agreement from bit $n$ on, $1$ if $\lfloor l_1 / 2^n \rfloor = \lfloor l_2 / 2^n \rfloor$, and $0$ otherwise. -/
def factorValue {F : Type} [CommRing F] (σ : Arrays F)
    (κ : CoinTable F) : KL.Head → List ℕ → F
  | .leaf id, l => σ id l
  | .power id, l => σ id l.tail ^ l.headD 0
  | .vec k, l => κ k (l.headD 0)
  | .pow k n, _ => κ k 0 ^ n
  | .bit k n, l =>
      if (l.headD 0).testBit n then κ k 0 else 1 - κ k 0
  | .tie n, l =>
      if l.headD 0 / 2 ^ n = l.getD 1 0 / 2 ^ n then 1 else 0

/-! **Sums over variables.** An _assignment_ $e$ sends each variable to a natural number. The sum of a function of assignments over a list of variables, at $e$, runs over all values of each variable in turn, and leaves the other variables at their values under $e$. -/
def sumOver {F : Type} [CommRing F] :
    List KL.Var → ((KL.Var → ℕ) → F) → (KL.Var → ℕ) → F
  | [], value, e => value e
  | v :: rest, value, e =>
      ∑ i ∈ Finset.range (v.top + 1),
        sumOver rest value (Function.update e v i)

/-! **The value of terms.** The _value_ of a list of terms (`KL.Term`) at an assignment $e$ is
$$\sum_{\text{terms}} \mathrm{coefficient} \cdot \sum_{e'} \prod_{\text{factors}} \mathrm{value}(\text{factor}, l),$$
where $e'$ runs over the assignments that come from $e$ by giving the bound variables all their values, and $l$ lists the values of the factor's affine forms at $e'$. Where no coins are given, all coins are $0$. -/
def valueOfTerms {F : Type} [CommRing F] (σ : Arrays F)
    (κ : CoinTable F) (terms : List KL.Term) (e : KL.Var → ℕ) : F :=
  (terms.map fun term =>
    (term.coef : F) * sumOver term.bound (fun e' =>
      (term.fs.map fun factor =>
        factorValue σ κ factor.1 (factor.2.map fun form =>
          form.c + (form.ms.map fun m => m.1 * e' m.2).sum)).prod)
      e).sum

/-! **Arrays defined by terms.** Let $v_1, \dots, v_k$ be variables, the _parameters_. The array that a list of terms _defines_ has as its entry at $(l_1, \dots, l_k)$, for $l_i \le \mathrm{top}(v_i)$, the terms' value at the assignment that sends $v_i$ to $l_i$ and all other variables to $0$. Every other entry is $0$. If a variable occurs twice among the parameters, its first place counts. -/
def definedArray {F : Type} [CommRing F] (σ : Arrays F)
    (κ : CoinTable F) (parameters : List KL.Var)
    (body : List KL.Term) : List ℕ → F :=
  within (parameters.map (·.top)) fun l =>
    valueOfTerms σ κ body fun v => l.getD (parameters.idxOf v) 0

/-! **Digits of numbers.** Let $\xi : \mathbb{N} \to \mathbb{N}$. Byte $i$ of $\xi$ is byte $i \bmod 32$, the lowest first, of $\xi(\lfloor i/32 \rfloor)$. Digit $i$ is byte $i$, or in the packed form a number below $64$: every 96 bytes give 128 digits, first the low six bits of each byte, and then 32 digits that each join the high two bits of three bytes, which lie 32 apart. -/
def digitAt (packed : Bool) (ξ : ℕ → ℕ) (i : ℕ) : ℕ :=
  let byte (i : ℕ) : ℕ := ξ (i / 32) / 2 ^ (8 * (i % 32)) % 256
  let o := 96 * (i / 128) + i % 128
  if packed then
    if i % 128 < 96 then byte o % 64
    else byte (o - 96) / 64 + 4 * (byte (o - 64) / 64) +
      16 * (byte (o - 32) / 64)
  else byte i

/-! **The place of a draw.** Take a draw by digits (`KL.Lot`). Row $a$ stands for a block, an inner number $j$, a draw and a group, numbered in lexicographic order. Its place is in the same block and group and has the same $j$, and is chosen in the group by one digit, whose index the row and the numbers $Q$, $q_0$ and $w$ give: the digit modulo the size of the group, after reduction modulo the size of a full group. -/
def drawPlace (d : KL.Lot) (ξ : ℕ → ℕ) (a : ℕ) : ℕ :=
  let ⟨sides, outer, inner, length, full, draws,
    perDraw, offset, perLine, packed⟩ := d
  let groups := length ⌈/⌉ full
  let group := a % groups
  let draw := a / groups % draws
  let j := a / groups / draws % inner
  let block := a / groups / draws / inner
  let side := block / outer
  let line := block % outer * inner + j
  let digit := digitAt packed ξ
    ((draw * perDraw + (offset + line * perLine + group)) *
      sides + side)
  let size := min full (length - full * group)
  (block * length + (full * group + digit % full % size)) *
    inner + j

/-! **Cells without repetition.** Let $\xi : \mathbb{N} \to \mathbb{N}$. The numbers below $n$ are cut into cells of a given size $m$. Draw $i$ picks a cell that no earlier draw has picked, and a number in it. For this, the cells are put in a list, in which draw $k$ swaps place $k$ with place $k + \lfloor (\xi(k) \bmod (n - km)) / m \rfloor$. Draw $i$ picks the cell that is in place $i$ after its swap, and in it the number with remainder $(\xi(i) \bmod (n - im)) \bmod m$ modulo $m$. -/
def cellPlace (n cell : ℕ) (ξ : ℕ → ℕ) (i : ℕ) : ℕ :=
  let rec cellList : ℕ → ℕ → ℕ
    | 0 => id
    | k + 1 =>
        cellList k ∘ Equiv.swap k (k + ξ k % (n - k * cell) / cell)
  cell * cellList (i + 1) i + ξ i % (n - i * cell) % cell

/-! **The drawn prime.** Let $\xi : \mathbb{N} \to \mathbb{N}$. The _drawn prime_ is the first of 16384 candidates that passes a test, or $2^{125} + 27$ if none does. Each candidate uses the next 209 values of $\xi$:

- the first value $n$ gives the candidate $2^{125} + 1 + 2 (n \bmod 7 \cdot 2^{121})$;
- each of the other 208 values $n$ gives a base $b = 1 + (n \bmod (m - 1))$, where $m$ is the candidate.

Write $m - 1 = 2^k d$ with $d$ odd. The candidate passes if $m \ne 2^{125} + 1$ and it passes the Miller–Rabin test at every base: $b^d \equiv 1$, or $b^{2^i d} \equiv -1$ for some $i < k$, modulo $m$. -/
def drawnPrime (ξ : ℕ → ℕ) : ℕ :=
  let candidate (i : ℕ) : ℕ :=
    2 ^ 125 + 1 + 2 * (ξ (209 * i) % (7 * 2 ^ 121))
  let passes (m b : ℕ) : Prop :=
    let k := padicValNat 2 (m - 1)
    let d := (m - 1) / 2 ^ k
    b ^ d % m = 1 ∨ ∃ i < k, b ^ (2 ^ i * d) % m = m - 1
  let first := (List.range 16384).find? fun i =>
    candidate i ≠ 2 ^ 125 + 1 ∧ ∀ j < 208,
      passes (candidate i)
        (1 + ξ (209 * i + (j + 1)) % (candidate i - 1))
  (first.map candidate).getD (2 ^ 125 + 27)

/-! **Drawn arrays.** Let $\xi : \mathbb{N} \to \mathbb{N}$. A drawn array (`KL.Made`) is an array over $\mathbb{F}$, made from the numbers $\xi(0), \xi(1), \dots$ of a run of strings (`numbersOf`). Its entry at $(a, b)$, or at $(a)$, is given below for indices within its shape, and is $0$ elsewhere.

**Numbers.** The scalar of $\xi(a)$ (`coinOf`) is written $\kappa(a)$.

- `points`: $\kappa(a)$. `far`: $\mathrm{factor} \cdot \kappa(a)^2$. `many`: the same, or $\kappa(a)$ if the factor is $0$.
- `prime`: the drawn prime (`drawnPrime`). `late`: $2 + (\xi(a) \bmod 2^{125})$.
- `ext`, `third`, `expo`: 64-bit word $b$, the lowest first, of a number. This is $\xi(a) \bmod 2^{127}$ with bit 127 set for ext, and $1 + (\xi(a) \bmod (2^{127} - 2))$ for expo. For third it is the first of $\xi(a) \bmod 2^{127}$, $\lfloor \xi(a)/2^{128} \rfloor \bmod 2^{127}$ and $2$ that exceeds $1$.

**Bits.** Bit $i$ of $\xi$ is bit $i \bmod 256$ of $\xi(\lfloor i/256 \rfloor)$.

- `bits`: the bit with the number of the index (`flatIndex`). `lanes`: bit $4096 \lfloor b/32 \rfloor + 32 a + (b \bmod 32)$.

**Choices.** The entry is $1$ if $b$ is the place that row $a$ picks, and $0$ otherwise. The place is as follows.

- `spots`: $\xi(a) \bmod n$. `bytes`: digit $a$ (`digitAt`) modulo $k$. `lot`: the place of draw $a$ (`drawPlace`).
- `groups`: $n_a + (\xi(a) \bmod (n_{a+1} - n_a))$, where $n_a = \lfloor a n / \mathrm{count} \rfloor$. `cells`: the number that draw $a$ picks (`cellPlace`).
- `wires`: $((a \bmod (k - 1)) + \xi(\lfloor a/(k-1) \rfloor)) \bmod k$.

**Matrices.** For each number, a matrix is given as a function of $\xi$ (`matricesOf`).

- `matrix`: the entry of the matrix with the listed number, if the absolute values of the entries in its column, as integers nearest to $0$, sum to at most the bound; otherwise $0$.

**Shapes.** Bits and matrices have the given shape, and lanes the shape $(127, n - 1)$. The others are as follows.

- Numbers: $(1)$ for `points` and `far`, $(\mathrm{count} - 1)$ for `many`, $(0)$ for `prime`, $(n - 1)$ for `late`, and $(n - 1, 1)$ for `ext`, `third` and `expo`.
- Choices: $(m - 1, m' - 1)$ for $m$ rows and $m'$ places. These are $\mathrm{count}$ and $n$ for `spots`, `groups` and `cells`, $n$ and $k$ for `bytes`, and $\mathrm{blocks} \cdot (k - 1)$ and $k$ for `wires`. For `lot` they are the numbers of draws and of places in its table. -/
def drawnArray (matrix : ℕ → (ℕ → ℕ) → List ℕ → Scalar)
    (ξ : ℕ → ℕ) : KL.Made → List ℕ → Scalar :=
  let array (shape : List ℕ) (entry : ℕ → ℕ → Scalar) :=
    within shape fun l => entry (l.headD 0) (l.getD 1 0)
  let word (n b : ℕ) : Scalar := (n / 2 ^ (64 * b) % 2 ^ 64 : ℕ)
  let bit (i : ℕ) : Scalar :=
    if (ξ (i / 256)).testBit (i % 256) then 1 else 0
  let picks (rows places : ℕ) (place : ℕ → ℕ) :=
    array [rows - 1, places - 1] fun a b => if b = place a then 1 else 0
  fun
  | .points => array [1] fun a _ => coinOf (ξ a)
  | .far factor => array [1] fun a _ => factor * coinOf (ξ a) ^ 2
  | .many factor count => array [count - 1] fun a _ =>
      if factor = 0 then coinOf (ξ a)
      else factor * coinOf (ξ a) ^ 2
  | .prime => array [0] fun _ _ => drawnPrime ξ
  | .late n => array [n - 1] fun a _ => (2 + ξ a % 2 ^ 125 : ℕ)
  | .ext n => array [n - 1, 1] fun a => word (ξ a % 2 ^ 127 + 2 ^ 127)
  | .third n => array [n - 1, 1] fun a => word <|
      ([ξ a % 2 ^ 127, ξ a / 2 ^ 128 % 2 ^ 127].find? (1 < ·)).getD 2
  | .expo n => array [n - 1, 1] fun a =>
      word (1 + ξ a % (2 ^ 127 - 2))
  | .bits shape => within shape fun l => bit (flatIndex shape l)
  | .lanes n => array [127, n - 1] fun a b =>
      bit (4096 * (b / 32) + 32 * a + b % 32)
  | .spots n count => picks count n fun a => ξ a % n
  | .groups n count => picks count n fun a =>
      a * n / count +
        ξ a % ((a + 1) * n / count - a * n / count)
  | .cells n count cell => picks count n (cellPlace n cell ξ)
  | .wires blocks k => picks (blocks * (k - 1)) k fun a =>
      (a % (k - 1) + ξ (a / (k - 1))) % k
  | .bytes n k packed => picks n k fun a => digitAt packed ξ a % k
  | .lot d => picks (d.S * d.J1 * d.J2 * d.j * (d.A ⌈/⌉ d.g))
      (d.S * d.J1 * d.A * d.J2) (drawPlace d ξ)
  | .matrix kind shape bound => within shape fun l =>
      if ∑ i ∈ Finset.range (shape.headD 0 + 1),
          (matrix kind ξ (i :: l.tail)).valMinAbs.natAbs ≤ bound
      then matrix kind ξ l else 0

/-! **The ring of 64-bit words.** Let $\mathbb{B} = \mathbb{F}_2[\alpha]/(\alpha^{64} + \alpha^4 + \alpha^3 + \alpha + 1)$. -/
abbrev WordField : Type :=
  AdjoinRoot (Polynomial.X ^ 64 + Polynomial.X ^ 4 + Polynomial.X ^ 3 +
    Polynomial.X + 1 : Polynomial (ZMod 2))

/-! **The element of a 64-bit word.** The element of $\mathbb{B}$ of a number $n$ is the sum of $\alpha^i$ over the $i < 64$ for which bit $i$ of $n$ is $1$. -/
def wordElement (n : ℕ) : WordField :=
  ∑ i ∈ Finset.range 64,
    if n.testBit i then AdjoinRoot.root _ ^ i else 0

/-! **The binary ring.** Let $\mathbb{E} = \mathbb{B}[\beta]/(\beta^2 + \beta + \alpha^{61})$. -/
abbrev BinaryField : Type :=
  AdjoinRoot (Polynomial.X ^ 2 + Polynomial.X +
    Polynomial.C (wordElement (2 ^ 61)) : Polynomial WordField)

/-! **The element of two 64-bit words.** The element of $\mathbb{E}$ of a number $n$ is $\lambda_0 + \beta \lambda_1$, where $\lambda_0, \lambda_1 \in \mathbb{B}$ are the elements of $n$ and of $\lfloor n / 2^{64} \rfloor$. -/
def binaryElement (n : ℕ) : BinaryField :=
  AdjoinRoot.of _ (wordElement n) +
    AdjoinRoot.root _ * AdjoinRoot.of _ (wordElement (n / 2 ^ 64))

/-! **The ring with 127 bits.** Let $\mathbb{G} = \mathbb{F}_2[\gamma]/(\gamma^{127} + \gamma^{63} + 1)$. -/
abbrev ThirdField : Type :=
  AdjoinRoot (Polynomial.X ^ 127 + Polynomial.X ^ 63 + 1 :
    Polynomial (ZMod 2))

/-! **The element of 127 bits.** The element of $\mathbb{G}$ of a number $n$ is the sum of $\gamma^i$ over the $i < 127$ for which bit $i$ of $n$ is $1$. -/
def thirdElement (n : ℕ) : ThirdField :=
  ∑ i ∈ Finset.range 127,
    if n.testBit i then AdjoinRoot.root _ ^ i else 0

/-! **The points of the binary code.** Let $\lambda_0, \dots, \lambda_{31} \in \mathbb{B}$ be the elements of the 32 numbers listed beside (`wordElement`). Point $i$ is the sum of the $\lambda_k$ for which bit $k$ of $i$ is $1$, as an element of $\mathbb{E}$. -/
def binaryPoint (i : ℕ) : BinaryField :=
  let words : List ℕ := [
    1, 1858076378458151938,
    11637837820279650196, 6753221685647269128,
    13363258058013790410, 5916261553440163678,
    233317187178767958, 13079698300183580688,
    4649888325312328428, 58779378574352764,
    12670222724308607522, 16426228290995006200,
    6493543812307835064, 690313347383353928,
    1048968237895185732, 11718668939902537562,
    16820830284098177968, 6001450622792949068,
    12480139458255792798, 5372178130052966438,
    11811188456791687696, 6893087819548098256,
    11784223750553547998, 16795880002821687768,
    17912355520934743958, 6218866736850678610,
    12480526167760891192, 6314909037432299316,
    12751101101690848154, 16952366619910512524,
    6117505913754744912, 13143866455446828242]
  ∑ k ∈ Finset.range 32,
    if i.testBit k then AdjoinRoot.of _ (wordElement (words.getD k 0))
    else 0

/-! **The novel basis.** Let $\tau(\zeta) = \zeta^2 + \zeta$ for $\zeta \in \mathbb{E}$. Function $j$ of the _novel basis_ sends $\zeta$ to the product of $\tau^k(\zeta)$, the $k$-th iterate, over the $k < 32$ for which bit $k$ of $j$ is $1$. -/
def novelBasis (j : ℕ) (ζ : BinaryField) : BinaryField :=
  ∏ k ∈ Finset.range 32,
    if j.testBit k then (fun t => t ^ 2 + t)^[k] ζ else 1

/-! **The number of two 64-bit words.** Two 64-bit words at the ends $0$ and $1$ of an index $l$ of an array over $\mathbb{F}$ give the number $n_0 \bmod 2^{64} + 2^{64} n_1$, where $n_0$ and $n_1$ are the least non-negative representatives of the entries at $(l, 0)$ and $(l, 1)$. -/
def pairAt (array : List ℕ → Scalar) (l : List ℕ) : ℕ :=
  (array (l ++ [0])).val % 2 ^ 64 + 2 ^ 64 * (array (l ++ [1])).val

/-! **Arrays read in the binary ring.** Arrays $\sigma$ over $\mathbb{F}$ give arrays over $\mathbb{E}$ (`binaryElement`), numbered so that array $8i + k$ is view $k$ of $\sigma_i$. The entry of each view at $l$ is as follows, where _integer_ means the representative nearest to $0$.

- View $0$: the integer of $\sigma_i(l)$, modulo $2$.
- View $1$: the element of $\mathbb{B}$ of the entry $\sigma_i(l)$.
- View $2$: the element of $\mathbb{E}$ of the two 64-bit words at $l$.
- View $3$: $\sum_k n_k \beta^{\lfloor k/64 \rfloor} \alpha^{k \bmod 64}$ over $k < 128$, where $n_k$ is the integer of $\sigma_i(k, l)$.
- View $4$: function $l_1$ of the novel basis (`novelBasis`) at the element of the two 64-bit words at $(l_2, l_3, \dots)$.
- Views $5$ and $6$: $\alpha$ and $\beta$.
- View $7$: function $l_1$ of the novel basis at point $l_2$. -/
def binaryView (σ : Arrays Scalar) : Arrays BinaryField :=
  fun i l =>
    let array := σ (i / 8)
    let α : BinaryField := AdjoinRoot.of _ (AdjoinRoot.root _)
    let β : BinaryField := AdjoinRoot.root _
    match i % 8 with
    | 0 => (array l).valMinAbs
    | 1 => AdjoinRoot.of _ (wordElement (array l).val)
    | 2 => binaryElement (pairAt array l)
    | 3 => ∑ k ∈ Finset.range 128,
        (array (k :: l)).valMinAbs * (β ^ (k / 64) * α ^ (k % 64))
    | 4 => novelBasis (l.headD 0) (binaryElement (pairAt array l.tail))
    | 5 => α
    | 6 => β
    | _ => novelBasis (l.headD 0) (binaryPoint (l.getD 1 0))

/-! **Arrays read in the ring with 127 bits.** In the same way, $\sigma$ gives arrays over $\mathbb{G}$ (`thirdElement`). View $0$ is the integer of $\sigma_i(l)$ modulo $2$. View $2$ is the element of $\mathbb{G}$ of the two 64-bit words at $l$. View $3$ is bit $l_1$ of the entry $\sigma_i(l_2, l_3, \dots)$. View $5$ is $\gamma$, and the other views are $0$. -/
def thirdView (σ : Arrays Scalar) : Arrays ThirdField :=
  fun i l =>
    let array := σ (i / 8)
    match i % 8 with
    | 0 => (array l).valMinAbs
    | 2 => thirdElement (pairAt array l)
    | 3 => if (array l.tail).val.testBit (l.headD 0) then 1 else 0
    | 5 => AdjoinRoot.root _
    | _ => 0

/-! **The 64-bit words of elements.** Let $\epsilon$ send natural numbers to elements of a ring. An array over the ring, for given parameters, gives an array of 64-bit words over $\mathbb{F}$. Its entry at $(l, j)$, for $j \in \{0, 1\}$, is 64-bit word $j$, the lowest first, of the least $n$ for which $\epsilon(n)$ is the entry at $l$. -/
def wordsOf {F : Type} (element : ℕ → F)
    (parameters : List KL.Var) (array : List ℕ → F) :
    List ℕ → Scalar :=
  within (parameters.map (·.top) ++ [1]) fun l =>
    (sInf {n | element n = array l.dropLast} /
      2 ^ (64 * l.getLastD 0) % 2 ^ 64 : ℕ)

/-! **Odd numbers of entries.** The _odd number_ of an element of $\mathbb{F}$ with least non-negative representative $n$ is $2 \lfloor (n \bmod 2^{126}) / 2 \rfloor + 1$. -/
def oddNumber (entry : Scalar) : ℕ :=
  2 * (entry.val % 2 ^ 126 / 2) + 1

/-! **Arrays read as integers.** Let $F$ be a commutative ring and $\eta \in F$. Arrays $\sigma$ over $\mathbb{F}$ give arrays over $F$, numbered so that array $8i + k$ is view $k$ of $\sigma_i$. The entry of each view at $l$ is as follows, where _integer_ means the representative nearest to $0$.

- View $1$: the odd number of $\sigma_i(l)$.
- View $2$: $\eta^m \sum_{j < n} 2^{64 j} n_j$, where $l = (l', n, m)$ and $n_j$ is the integer of $\sigma_i(l', j)$.
- Views $5$ and $6$: $2$ and $\eta$.
- Every other view: the integer of $\sigma_i(l)$. -/
def integerView {F : Type} [CommRing F] (σ : Arrays Scalar)
    (η : F) : Arrays F := fun i l =>
  let array := σ (i / 8)
  match i % 8 with
  | 1 => (oddNumber (array l) : F)
  | 2 =>
      let n := l.dropLast.getLastD 0
      ((∑ j ∈ Finset.range n, 2 ^ (64 * j) *
        (array (l.dropLast.dropLast ++ [j])).valMinAbs : ℤ) : F) *
        η ^ l.getLastD 0
  | 5 => 2
  | 6 => η
  | _ => ((array l).valMinAbs : F)

/-! **Arrays read as exponents.** In the same way, $\sigma$ gives arrays over $\mathbb{Z}/(2^{127} - 1)\mathbb{Z}$. View $0$ is the integer of $\sigma_i(l)$. View $1$ is $n_0 + 2^{64} n_1$ for the integers $n_0$ and $n_1$ of $\sigma_i(l, 0)$ and $\sigma_i(l, 1)$. View $3$ is the least $n$ for which $\gamma^n$ is view $2$ over $\mathbb{G}$ (`thirdView`), or $0$ if there is none. Views $5$ and $7$ are $2$ and $l_1$, and the other views are $0$. View $3$ is a discrete logarithm, which no array that the verifier computes may read (`Script.Computable`). -/
def exponentView (σ : Arrays Scalar) :
    Arrays (ZMod (2 ^ 127 - 1)) := fun i l =>
  let array := σ (i / 8)
  match i % 8 with
  | 0 => (array l).valMinAbs
  | 1 => (array (l ++ [0])).valMinAbs +
      2 ^ 64 * (array (l ++ [1])).valMinAbs
  | 3 => (sInf {n | AdjoinRoot.root _ ^ n =
      thirdElement (pairAt array l)} : ℕ)
  | 5 => 2
  | 7 => l.headD 0
  | _ => 0

/-! **Terms over a view.** Terms over a view $\tau$ of the arrays define an array as usual (`definedArray`), where coins are read off arrays too: entry $i$ of the vector of coins $(k, j)$ is $\tau_j(i)$. -/
def definedIn {F : Type} [CommRing F] (τ : Arrays F)
    (parameters : List KL.Var) (body : List KL.Term) : List ℕ → F :=
  definedArray τ (fun k i => τ k.2 [i]) parameters body

/-! **Computed arrays.** Of the kinds of arrays that arrays $\sigma$ determine (`KL.Ghost`), seven give a _computed array_ over $\mathbb{F}$, and the others give $0$. In the first five kinds, terms define an array over a view of $\sigma$. Every array is $0$ outside its shape.

- `sum` and `sumG`: the 64-bit words (`wordsOf`) of the elements of $\mathbb{E}$ or $\mathbb{G}$ that the terms define (`binaryView`).
- `exp`: the 64-bit words of $\gamma^n$, where $n$ is the exponent that the terms define (`exponentView`).
- `residue`: the least non-negative representatives of what the terms define modulo $m$, the odd number of $\sigma_i(0)$, with $\eta$ the inverse of $2$ (`integerView`).
- `digits`: the digits of $\lfloor 2^{\mathrm{shift}} \zeta \rfloor$, where the terms define the rational number $\zeta$, with $\eta = 1/2$. There are $\mathrm{count}$ digits to base $2^{\mathrm{width}}$, the lowest first. They lie between $0$ and $2^{\mathrm{width}} - 1$ or, if signed, between $-2^{\mathrm{width} - 1}$ and $2^{\mathrm{width} - 1} - 1$.
- `bits`: at $(k, l)$ with $k < 64$, bit $k$ of $\sigma_i(l)$, for $l$ within the shape.
- `inverse`: let $m$ be the odd number of $\sigma_i(0)$, and $n$ the integer of $\sigma_j$ at the empty index. The entry at the empty index is $n^{m-2} \bmod m$. If it is a test, the entry is instead $1$ if $n^{m-2} \cdot n \equiv 1$ modulo $m$, and $0$ otherwise. -/
def computedArray (σ : Arrays Scalar) : KL.Ghost → List ℕ → Scalar
  | .sum parameters body => wordsOf binaryElement parameters
      (definedIn (binaryView σ) parameters body)
  | .sumG parameters body => wordsOf thirdElement parameters
      (definedIn (thirdView σ) parameters body)
  | .exp parameters body =>
      wordsOf thirdElement parameters fun l => AdjoinRoot.root _ ^
        (definedIn (exponentView σ) parameters body l).val
  | .residue i parameters body =>
      let m := oddNumber (σ i [0])
      let half : ZMod m := (m / 2 + 1 : ℕ)
      fun l => (definedIn (integerView σ half) parameters body l).val
  | .digits parameters body shift width count signed =>
      let least : ℤ := if signed then 2 ^ (width - 1) else 0
      let base := ∑ k ∈ Finset.range count, least * 2 ^ (width * k)
      within (parameters.map (·.top) ++ [count - 1]) fun l =>
        let n := ⌊definedIn (integerView σ (2⁻¹ : ℚ)) parameters body
          l.dropLast * 2 ^ shift⌋
        ((n + base) / 2 ^ (width * l.getLastD 0) % 2 ^ width -
          least : ℤ)
  | .bits i shape => within (63 :: shape) fun l =>
      if (σ i l.tail).val.testBit (l.headD 0) then 1 else 0
  | .inverse i j test =>
      let m := oddNumber (σ i [0])
      let n : ZMod m := (σ j []).valMinAbs
      within [] fun _ =>
        if test then if n ^ (m - 2) * n = 1 then 1 else 0
        else (n ^ (m - 2)).val
  | _ => 0

/-! **Steps.** A _step_ of a schedule is of one of six kinds (`Step.next`, `Schedule.run`). -/
inductive Step
  | draw (work : ℕ) (counts : List ℕ)
      (arrays : List (ℕ × ℕ × KL.Made))
      (matrix : ℕ → (ℕ → ℕ) → List ℕ → Scalar)
  | message (id : ℕ) (shape : List ℕ)
  | oracle (id symbols entries : ℕ) (rule : LeafRule)
  | query (id name choice rowTop placeTop entryTop : ℕ)
  | define (id : ℕ) (parameters : List KL.Var) (body : List KL.Term)
  | compute (id : ℕ) (array : KL.Ghost)

/-! **Schedules.** A _schedule_ $R$ describes an interactive verifier. It consists of a list of steps and of two lists of equations. The verifier checks the first at the end (`Schedule.run`). The second is for the _readers_ of a batch, who are its clients and those who read safeguard bits (`Parameters.Reads`). An equation is given by the terms (`KL.Term`) whose value is to be $0$. -/
structure Schedule where
  steps : List Step
  (equations unveilEquations : List (List KL.Term))

/-! **The arrays and coins of a verifier.** During a schedule, the verifier holds arrays $\sigma$ and vectors of coins $\kappa$ over $\mathbb{F}$ (`Arrays`). -/
abbrev Held : Type := Arrays Scalar × CoinTable Scalar

/-! **Solved equations.** The arrays and coins _solve_ an equation if its terms have the value $0$ at every assignment $e$ with $e(v) \le \mathrm{top}(v)$ for all $v$ (`valueOfTerms`). -/
def Held.Solves (held : Held) (equation : List KL.Term) : Prop :=
  ∀ e : KL.Var → ℕ, (∀ v, e v ≤ v.top) →
    valueOfTerms held.1 held.2 equation e = 0

/-! **The places of a query.** In a query, row $a$ of the array `choice` _picks_ the first place $b \le \mathrm{placeTop}$ with a non-zero entry at $(a, b)$, or place $0$. The places of the query are those that the rows $a \le \mathrm{rowTop}$ pick, each once, in the order of the last rows that pick them. -/
def queriedPlaces (choice : List ℕ → Scalar) (rowTop placeTop : ℕ) :
    (ℕ → ℕ) × List ℕ :=
  let pick (a : ℕ) : ℕ := ((List.range (placeTop + 1)).find?
    fun b => choice [a, b] ≠ 0).getD 0
  (pick, ((List.range (rowTop + 1)).map pick).dedup)

/-! **The effect of a step.** After a step, the verifier holds the following, where $i$ counts the tosses so far and the strings are what it received in this step.

- `draw`: the strings are coins, divided into runs by the counts, which give numbers (`numbersOf`). Each array listed, with its number, a run and a kind, becomes the drawn array of that run, with the given matrices (`drawnArray`). Coin vector $\kappa_{(i, k)}$ becomes the scalars of the numbers of run $k$ (`coinOf`).
- `message`: the string gives array `id`, in the given shape (`entriesOf`).
- `oracle`: nothing changes.
- `query`: the strings are symbols of the oracle at the places of the query (`queriedPlaces`). Row $a$ of array `id` holds the entries of the symbol at the place that row $a$ picks.
- `define` and `compute`: array `id` becomes the array that the terms define (`definedArray`), or the computed array (`computedArray`). -/
def Step.next (step : Step) (toss : ℕ) (held : Held)
    (received : List Bytes) : Held :=
  let (σ, κ) := held
  match step with
  | .draw _ counts arrays matrix =>
      let ξ := numbersOf counts received
      (fun i => match arrays.lookup i with
        | some (run, kind) => drawnArray matrix (ξ run) kind
        | none => σ i,
      fun k => if k.1 = toss then fun i => coinOf (ξ k.2 i) else κ k)
  | .message id shape =>
      (Function.update σ id
        (entriesOf (entryWidth id) shape received.flatten), κ)
  | .oracle _ _ _ _ => held
  | .query id name choice rowTop placeTop entryTop =>
      let (pick, places) := queriedPlaces (σ choice) rowTop placeTop
      (Function.update σ id (within [rowTop, entryTop] fun l =>
        entriesOf (entryWidth name) [entryTop]
          (received.getD (places.idxOf (pick (l.headD 0))) [])
          l.tail), κ)
  | .define id parameters body =>
      (Function.update σ id (definedArray σ κ parameters body), κ)
  | .compute id array =>
      (Function.update σ id (computedArray σ array), κ)

/-! **The verifier of a schedule.** The _verifier of a schedule_ $R$ is the interactive verifier (`Verifier`) that takes the steps in order, from arrays $\sigma$ that are given at the start and coins that are all $0$.

- `draw`: it tosses as many coins as the counts add up to, after the given bits of work.
- `message`: it reads a prover message with the entries of array `id`.
- `oracle`: it receives an oracle under this name, in which each symbol holds the given number of entries.
- `query`: it queries the oracle at the places of the query.

At the end it accepts if all equations of the proof are solved (`Held.Solves`), with what it holds as its result, and rejects otherwise. -/
def Schedule.run (R : Schedule) :
    List Step → (toss : ℕ) → Held → Verifier Held
  | [], _, held =>
      if ∀ equation ∈ R.equations, held.Solves equation
      then .accept held else .reject
  | step :: steps, toss, held =>
      let next := step.next toss held
      match step with
      | .draw work counts .. => .toss work counts.sum fun coins =>
          R.run steps (toss + 1) (next coins)
      | .message id shape =>
          .message (entryWidth id * (shape.map (· + 1)).prod)
            fun bytes => R.run steps toss (next [bytes])
      | .oracle id symbols entries rule =>
          .oracle id ⟨symbols, entryWidth id * entries, rule⟩
            (R.run steps toss held)
      | .query _ name choice rowTop placeTop _ => .query name
          (queriedPlaces (held.1 choice) rowTop placeTop).2
          fun found => R.run steps toss (next found)
      | .define _ _ _ | .compute _ _ => R.run steps toss (next [])

end Statements
