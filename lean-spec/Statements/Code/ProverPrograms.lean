-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.Parameters
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Statements

/-! **Random tapes.** A _random tape_ $\tau$ has numbered _lines_ of numbered cells. Each cell holds an element of $\mathbb{F}$ and a natural number. -/
abbrev RandomTape : Type := (line cell : ℕ) → Scalar × ℕ

/-! **Drawing a tape.** A tape is _drawn_ with a number of lines and a number of cells in each. In these cells, the elements are uniform, the numbers are uniform below $2^{64}$, and all are independent. The other cells hold zeros. -/
def RandomTape.sample (lines cells : ℕ) :
    RandomizedAlgorithm RandomTape :=
  let base := modulus * 2 ^ 64
  .sample (base ^ (lines * cells) - 1) fun n => .done fun i j =>
    let digit := n.val / base ^ (cells * i + j) % base
    if i < lines ∧ j < cells then (digit, digit / modulus) else 0

/-! **Random arrays.** The _random array_ of a line and a shape has the line's elements as its entries, in order (`flatIndex`). -/
def RandomTape.array (τ : RandomTape) (line : ℕ) (shape : List ℕ) :
    List ℕ → Scalar :=
  within shape fun l => (τ line (flatIndex shape l)).1

/-! **Random numbers.** The _$b$-bit number_ of a line is $\sum_j 2^{64 j} n_j \bmod 2^b$, where $n_j$ is the number in cell $j$. -/
def RandomTape.number (τ : RandomTape) (line b : ℕ) : ℕ :=
  (∑ j ∈ Finset.range (b / 64 + 1), (τ line j).2 * 2 ^ (64 * j)) % 2 ^ b

/-! **Recipes.** A _recipe_ computes an array from three things: arrays that are called _tables_, a random tape, and the arrays and coins that the prover holds. -/
abbrev Recipe : Type :=
  (tables : Arrays Scalar) → RandomTape → Held → List ℕ → Scalar

/-! **Instructions of prover programs.** An _instruction_ of a prover program is of one of these four kinds. -/
inductive Instruction
  | make (id : ℕ) (recipe : Recipe)
  | draw (counts : List ℕ) (arrays : List (ℕ × ℕ × KL.Made))
      (matrix : ℕ → (ℕ → ℕ) → List ℕ → Scalar)
  | message (id : ℕ) (shape : List ℕ)
  | oracle (id entries : ℕ)

/-! **Following instructions.** Like the verifier, the prover holds numbered arrays and coins (`Held`). Given tables and a random tape (`RandomTape`), it _follows_ a list of instructions by this strategy (`Strategy`).

- `make`: array `id` becomes the array that the recipe computes.
- `draw`: it receives coins, and holds what the verifier makes of them (`Step.next`).
- `message`: it sends array `id`, in the given shape (`bytesOf`).
- `oracle`: it sends the oracle whose symbol $i$ consists of the entries at $(i, 0), (i, 1), \dots$ of array `id`.

At the end it keeps the attempt if what it holds satisfies a given condition. -/
def follow (tables : Arrays Scalar) (τ : RandomTape)
    (keeps : Held → Prop) :
    List Instruction → (toss : ℕ) → Held → Strategy
  | [], _, held => .done (keeps held)
  | instruction :: instructions, toss, (σ, κ) =>
    let rest := follow tables τ keeps instructions
    match instruction with
    | .make id recipe =>
        rest toss (Function.update σ id (recipe tables τ (σ, κ)), κ)
    | .draw counts arrays matrix => .toss fun coins => rest (toss + 1)
        ((Step.draw 0 counts arrays matrix).next toss (σ, κ) coins)
    | .message id shape => .message
        (bytesOf (entryWidth id) shape (σ id)) (rest toss (σ, κ))
    | .oracle id entries => .oracle (fun i =>
        bytesOf (entryWidth id) [entries - 1] fun l => σ id (i :: l))
        (rest toss (σ, κ))

/-! **Prover programs.** The _prover program_ of an interactive proof consists of the following.

- Instructions (`Instruction`) for the first and for the second attempt, given the random string.
- The numbers of lines and cells of its tape (`RandomTape.sample`).
- _Rules_, which are a condition on tables, given the public arrays.
- A function that computes a reader's mask from the tape and the arrays that the reader knows beforehand. Only the prover program of a batch uses it. -/
structure ProverProgram where
  instructions : (second : Bool) → (string : List Bytes) →
    List Instruction
  (lines cells : ℕ)
  Rules : (publicArrays tables : Arrays Scalar) → Prop
  mask : RandomTape → Arrays Scalar → List ℕ → Scalar

/-! **Tails in front of a matrix.** Here a matrix is an array with the column as its first index and the row as its second. A matrix _with $t$ tails_ has $t$ columns of another matrix put in front of it. -/
def withTails (t columns rows : ℕ) (tails matrix : List ℕ → Scalar) :
    List ℕ → Scalar :=
  within [columns - 1, rows - 1] fun l =>
    if l.headD 0 < t then tails l
    else matrix ((l.headD 0 - t) :: l.tail)

/-! **Encoding with a line of the tape.** A line of a tape _encodes_ a matrix by three arrays: random tails (`RandomTape.array`), the matrix with these tails, and its values at the first $n$ points of the code (`withDomain`). -/
def CommitmentFormat.encode (S : CommitmentFormat) (τ : RandomTape)
    (line n : ℕ) (matrix : List ℕ → Scalar) :
    (List ℕ → Scalar) × (List ℕ → Scalar) × (List ℕ → Scalar) :=
  let rows := S.rows + S.spareRows
  let columns := S.tails + S.columns
  let tails := τ.array line [S.tails - 1, rows - 1]
  let padded := withTails S.tails columns rows tails matrix
  (tails, padded, valuesAt n columns rows (withDomain 0 0) padded)

/-! **Replacing arrays.** Listed arrays replace those with the same numbers. -/
def withArrays (listed : List (ℕ × (List ℕ → Scalar)))
    (held : Held) : Held :=
  (fun i => (listed.lookup i).getD (held.1 i), held.2)

/-! **The committer of a prover program.** Let $S$ be a commitment format (`CommitmentFormat`), with a prover program (`ProverProgram`) of its commit or its link IOP. Let each random string give a matrix $M$, which is the secret with its spare rows, and tables. With a tape $\rho$, they give the following committer (`Committer`).
Line $0$ of $\rho$ encodes $M$ for the word, and line $1$ for the copy.
The prover follows the prover program (`follow`). It starts from what the verifier starts from at the point of the index (`CommitmentFormat.start`), with $M$ and both encodings under the listed numbers. It keeps an attempt in which the equations of the proof are solved. -/
def CommitmentFormat.committer (S : CommitmentFormat) (linking : Bool)
    (program : ProverProgram)
    (M : (string : List Bytes) → List ℕ → Scalar)
    (tables : (string : List Bytes) → Arrays Scalar) (ρ : RandomTape) :
    Committer S.encoding :=
  let word string := S.encode ρ 0 S.symbols (M string)
  let copy string := S.encode ρ 1 S.copySymbols (M string)
  let padded string (r k : ℕ) := (word string).2.1 [k, r]
  { randomness := padded
    copy string i := bytesOf 16 [S.rows + S.spareRows - 1] fun l =>
      (copy string).2.2 (i :: l)
    prover second string point indexPoint :=
      let (tails, matrix, values) := word string
      let (tails', matrix', values') := copy string
      follow (tables string) ρ
        (fun held => ∀ equation ∈
          (S.proof linking second).schedule.equations,
            held.Solves equation)
        (program.instructions second string) 0
        (withArrays [(5, M string), (8, tails), (4, matrix),
            (1, values), (9, tails'), (10, matrix'), (6, values')]
          (S.start string point (S.answer (padded string) point)
            indexPoint)) }

/-! **Sums over a cube.** The _sum of terms over a cube_ of $n$ coin vectors is the sum of their values (`valueOfTerms`) over the $2^n$ ways to make each of these vectors all $0$ or all $1$. -/
def sumOverCube {R : Type} [CommRing R] (σ : Arrays R)
    (terms : List KL.Term) (e : KL.Var → ℕ) :
    (cube : List (ℕ × ℕ)) → CoinTable R → R
  | [], κ => valueOfTerms σ κ terms e
  | k :: cube, κ => sumOverCube σ terms e cube (Function.update κ k 0) +
      sumOverCube σ terms e cube (Function.update κ k 1)

/-! **Coefficients.** Let $\epsilon$ be a map from a set $W$ to a ring, which is the identity of the ring unless given. The _coefficients_ of a function $f$ up to degree $D$ are $\epsilon(a_0), \epsilon(a_1), \dots$ for some $a_i \in W$ with $f(x) = \sum_{i \le D} \epsilon(a_i) x^i$ for all $x$ (`chosen`), or zeros if there are none. No condition is put on $a_i$ for $i > D$. -/
def coefficients {R W : Type} [CommRing R] (ε : W → R) (D : ℕ)
    (f : R → R) : ℕ → R :=
  (chosen fun a : ℕ → W =>
    ∀ x, f x = ∑ i ∈ Finset.range (D + 1), ε (a i) * x ^ i).elim 0 (ε ∘ ·)

/-! **Coefficients in several variables.** For a function of several coin vectors, coefficient $e$ is that of the monomial whose exponents are the digits of $e$ to base $D + 1$, the lowest first. -/
def jointCoefficient {R : Type} [CommRing R] (D : ℕ)
    (f : CoinTable R → R) : List (ℕ × ℕ) → CoinTable R → (e : ℕ) → R
  | [], κ, _ => f κ
  | k :: ks, κ, e => coefficients id D (fun x => jointCoefficient D f ks
      (Function.update κ k fun _ => x) (e / (D + 1))) (e % (D + 1))

/-! **The polynomial of a sumcheck round.** Let terms be summed over a cube, with all entries of a further coin vector equal to $x$. The _round polynomial_ is the array of the coefficients of this function of $x$, for a given degree and map $\epsilon$. -/
def roundPolynomial {R W : Type} [CommRing R] (ε : W → R)
    (σ : Arrays R) (κ : CoinTable R) (k : ℕ × ℕ) (cube : List (ℕ × ℕ))
    (terms : List KL.Term) (D : ℕ) (l : List ℕ) : R :=
  coefficients ε D (fun x => sumOverCube σ terms 0 cube
    (Function.update κ k fun _ => x)) (l.headD 0)

end Statements
