-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.Schedule
import KL.KindRun
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Statements

/-! **Dealings.** A _dealing_ describes a sparse integer matrix.

The _vertices_ $0, 1, \dots$ are cut into _cubes_ of $2^k$ consecutive ones. Each cube has $k + 1$ _halves_, and half $q$ of cube $m$ has the number $(k + 1) m + q$.
Each row of the matrix has a vertex and a sign.
The columns come in _blocks_ of $16$. Each half has a block, and an integer coefficient for each column of this block.
The dealing also gives its numbers of halves and of blocks, and the number of bytes from which it is drawn. -/
structure Dealing where
  k : ℕ
  vertex : (row : ℕ) → ℕ
  sign : (row : ℕ) → ℤ
  block : (half : ℕ) → ℕ
  coefficient : (half column : ℕ) → ℤ
  (halves blocks bytes : ℕ)

/-! **The halves of a cube.** For $q \ne k$, a vertex is _in half_ $q$ of its cube if bit $q$ of its place in the cube is $1$. It is in half $k$ if bit $0$ is $0$. -/
def InHalf (k place q : ℕ) : Prop :=
  if q = k then ¬ place.testBit 0 else place.testBit q

/-! **The matrix of a dealing.** The _entry_ at a row and a column is the row's sign times the sum of the column's coefficients, over the halves that have the column's block and contain the row's vertex. -/
def Dealing.entry (D : Dealing) (x t : ℕ) : ℤ :=
  D.sign x * ∑ q ∈ Finset.range (D.k + 1),
    let half := D.vertex x / 2 ^ D.k * (D.k + 1) + q
    if InHalf D.k (D.vertex x % 2 ^ D.k) q ∧ D.block half = t / 16
    then D.coefficient half (t % 16) else 0

/-! **Numbers from bytes.** Let $\xi : \mathbb{N} \to \mathbb{N}$. A number is read off consecutive bytes of $\xi$ (`digitAt`) within one $\xi(i)$, the lowest first. -/
def numberAt (ξ : ℕ → ℕ) (start length : ℕ) : ℕ :=
  ξ (start / 32) / 2 ^ (8 * (start % 32)) % 2 ^ (8 * length)

/-! **Ranks.** The _rank_ of one of $n$ keys is the number of keys that are smaller, or are equal and come earlier. -/
def rankOf (key : ℕ → ℕ) (n x : ℕ) : ℕ :=
  Nat.count (fun y => key y < key x ∨ key y = key x ∧ y < x) n

/-! **Drawing a dealing.** Let $S$, $A$, $k$ and $c$ be given. A dealing (`Dealing`) of $S$ rows is _drawn_ from the bytes of $\xi$, from a given one on. It has $S / 2^k$ cubes, and one block for every $c$ halves, rounded up. Let $N$ be $c$ times the number of blocks. The bytes give $S$ keys and then $N$ keys, of $8$ bytes each, and then $N$ lists of $16$ numbers of $2$ bytes each.
The vertex of row $x$ is $x$ or, if the dealing is _shuffled_, the rank of key $x$ among the first $S$. Its sign is $-1$ if this key is odd, and $1$ otherwise.
Let $r$ be the rank of key $f$ among the other $N$. Half $f$ has the block $\lfloor r / c \rfloor$. Its coefficients are the numbers of list $r$, each taken modulo $A$, less $\lfloor A / 2 \rfloor$. -/
def drawDealing (ξ : ℕ → ℕ) (S A k c : ℕ) (shuffled : Bool)
    (start : ℕ) : Dealing :=
  let halves := S / 2 ^ k * (k + 1)
  let blocks := halves ⌈/⌉ c
  let N := blocks * c
  let key (i : ℕ) : ℕ := numberAt ξ (start + 8 * i) 8
  let rank := rankOf (fun f => key (S + f)) N
  { k, halves, blocks, bytes := 8 * S + 40 * N
    vertex x := if shuffled then rankOf key S x else x
    sign x := 1 - 2 * (key x % 2 : ℕ)
    block f := rank f / c
    coefficient f j :=
      (numberAt ξ (start + 8 * (S + N) + 32 * rank f + 2 * j) 2 % A : ℕ) -
        (A / 2 : ℕ) }

/-! **Kinds of matrices.** A _kind of matrices_ consists of the following.

The numbers $S$ and $A$, a pair $(k, c)$ for each of three dealings (`drawDealing`), and a number of tries (`MatrixKind.dealing`).
A number of base matrices (`baseMatrix`) to skip, a number $n$ of base matrices in a group, and for each group a list of lengths.
A bit that says whether the kind stands for the offsets of its matrix, and a width for these (`parityCheckMatrix`). -/
structure MatrixKind where
  (S A tries : ℕ)
  (k c : (dealing : ℕ) → ℕ)
  (skip n : ℕ)
  groups : List (List ℕ)
  offsets : Bool
  width : ℕ

/-! **Valid kinds.** A kind of matrices is _valid_ if it has at least one try and $1$ to $64$ base matrices in its groups, $0 < S \le 2^{26}$, $2 \le A \le 256$, and the lengths of each group add up to at most $S$. In each dealing, $5 \le k \le 11$, $2^k$ divides $S$, $c$ is a positive multiple of $4$, and $c$ times the number of blocks is at most $2^{26}$ (`drawDealing`). -/
def MatrixKind.Valid (K : MatrixKind) : Prop :=
  0 < K.tries ∧ K.n * K.groups.length ∈ Set.Icc 1 64 ∧
    K.S ∈ Set.Icc 1 (2 ^ 26) ∧ K.A ∈ Set.Icc 2 256 ∧
    (∀ lengths ∈ K.groups, lengths.sum ≤ K.S) ∧
    ∀ j < 3, K.k j ∈ Set.Icc 5 11 ∧ 2 ^ K.k j ∣ K.S ∧
      0 < K.c j ∧ 4 ∣ K.c j ∧
      (drawDealing 0 K.S K.A (K.k j) (K.c j) false 0).blocks * K.c j ≤
        2 ^ 26

/-! **Tries.** A _try_ draws the three dealings of a kind (`MatrixKind`), of which the last two are shuffled. The dealings of the tries $0, 1, \dots$ follow one another in the bytes of $\xi$. -/
def MatrixKind.dealing (K : MatrixKind) (ξ : ℕ → ℕ) (i j : ℕ) :
    Dealing :=
  let draw (j : ℕ) := drawDealing ξ K.S K.A (K.k j) (K.c j) (j ≠ 0)
  let before (j : ℕ) : ℕ := ∑ e ∈ Finset.range j, (draw e 0).bytes
  draw j (i * before 3 + before j)

/-! **Good tries.** A try is _good_ unless there are four rows whose vertices share a cube in all three dealings. -/
def MatrixKind.Good (K : MatrixKind) (ξ : ℕ → ℕ) (i : ℕ) : Prop :=
  let cube (j x : ℕ) : ℕ := (K.dealing ξ i j).vertex x / 2 ^ K.k j
  ¬ ∃ rows : Finset (Fin K.S), rows.card = 4 ∧
    ∀ x ∈ rows, ∀ y ∈ rows, ∀ j < 3, cube j x = cube j y

/-! **The dealings of a base matrix.** Each base matrix, also a skipped one, uses up the kind's number of tries. Its _dealings_ are those of the first good one of these tries, or else of the last. The base matrices after the skipped ones are numbered from $0$. -/
def MatrixKind.chosen (K : MatrixKind) (ξ : ℕ → ℕ) (s : ℕ) :
    ℕ → Dealing :=
  let first := (K.skip + s) * K.tries
  K.dealing ξ (((List.range' first (K.tries - 1)).find?
    (K.Good ξ ·)).getD (first + (K.tries - 1)))

/-! **Base matrices.** A _base matrix_ consists of the matrices of three dealings (`Dealing`), side by side. -/
def baseMatrix (D : ℕ → Dealing) (x t : ℕ) : ℤ :=
  let m := 16 * (D 0).blocks
  let n := 16 * ((D 0).blocks + (D 1).blocks)
  if t < m then (D 0).entry x t
  else if t < n then (D 1).entry x (t - m) else (D 2).entry x (t - n)

/-! **The matrix of a kind.** The _matrix_ of a kind (`MatrixKind`) is a list of rows of its base matrices (`baseMatrix`). Group $g$ has the base matrices $gn, \dots, gn + n - 1$, and its lengths cut the first rows of each into consecutive pieces. The list goes by groups, then by pieces, then by base matrices, and then by rows.
A kind that stands for the _offsets_ has one row instead. Its entry in a column is $2^{\mathrm{width} - 1}$, less a number for each base matrix of the groups, which is half the sum of this column over all $S$ rows, rounded down. Outside its rows and columns, a matrix is $0$. -/
def parityCheckMatrix (K : MatrixKind) (ξ : ℕ → ℕ) (i t : ℕ) : ℤ :=
  let rows : List (ℕ × ℕ) := K.groups.zipIdx.flatMap fun (lengths, g) =>
    lengths.zipIdx.flatMap fun (length, piece) =>
      (List.range' (g * K.n) K.n).product
        (List.range' (lengths.take piece).sum length)
  let entry (s x : ℕ) : ℤ := baseMatrix (K.chosen ξ s) x t
  if 16 * ∑ j ∈ Finset.range 3, (K.dealing ξ 0 j).blocks ≤ t then 0
  else if ¬ K.offsets then rows[i]?.elim 0 fun (s, x) => entry s x
  else if i ≠ 0 then 0
  else 2 ^ (K.width - 1) - ∑ s ∈ Finset.range (K.n * K.groups.length),
    (∑ x ∈ Finset.range K.S, entry s x) / 2

/-! **The tables of a kind.** A number $m$ names a _table_ of a kind (`MatrixKind`), which lists a part of dealing $\min(\lfloor m / 8 \rfloor \bmod 4, 2)$ of its base matrices (`baseMatrix`). The part depends on $m \bmod 8$.
For $1$ and $2$, the table has a row for each row $x$ of each base matrix in turn. For $1$ this row has the sign of $x$ everywhere, and for $2$ it is the indicator of the vertex of $x$.
For $3$ and $4$, the table has a row for each half of each base matrix in turn. For $3$, this row lists the coefficients of this half and the dealing's later ones, and then $-\lfloor A / 2 \rfloor$. For $4$, it is the indicator of $\lfloor m / 32 \rfloor \lfloor b / h \rfloor + (b \bmod h)$, where $b$ is the half's block and $h$ is half the number of blocks, rounded down.
Otherwise its entry at $(i, t)$ says whether place $i$ of a cube is in half $t$. -/
def matrixTable (K : MatrixKind) (ξ : ℕ → ℕ) (m i t : ℕ) : ℤ :=
  let D (s : ℕ) : Dealing := K.chosen ξ s (min (m / 8 % 4) 2)
  let F := (D 0).halves
  match m % 8 with
  | 1 => (D (i / K.S)).sign (i % K.S)
  | 2 => if t = (D (i / K.S)).vertex (i % K.S) then 1 else 0
  | 3 => if i % F + t / 16 < F
      then (D (i / F)).coefficient (i % F + t / 16) (t % 16)
      else -(K.A / 2 : ℕ)
  | 4 =>
      let b := (D (i / F)).block (i % F)
      let h := (D 0).blocks / 2
      if t = m / 32 * (b / h) + b % h then 1 else 0
  | _ => if InHalf (D 0).k i t then 1 else 0

/-! **The kinds in the verifier description.** The verifier description writes a kind (`MatrixKind`) under other names. -/
def matrixKindOf (K : KL.Run.MatKind) : MatrixKind :=
  { S := K.slots, A := K.range, tries := K.tries
    k j := (K.dealings.getD j 0).1, c j := (K.dealings.getD j 0).2
    skip := K.skip, n := K.sides, groups := K.places :: K.more
    offsets := K.offsets, width := K.width }

/-! **The named matrices of a verifier description.** The verifier description lists kinds of matrices under numbers. The number of a valid kind _names_ its matrix (`parityCheckMatrix`). Any other number $2^{24} m + e$, with $e < 2^{24}$, names table $m$ of kind $e$ (`matrixTable`) if this kind is valid, and otherwise the matrix $0$. -/
def matricesOf (kinds : List (ℕ × KL.Run.MatKind)) (number : ℕ)
    (ξ : ℕ → ℕ) (l : List ℕ) : Scalar :=
  let kind (e : ℕ) : Option MatrixKind :=
    ((kinds.lookup e).map matrixKindOf).filter (·.Valid)
  match kind number, kind (number % 2 ^ 24) with
  | some K, _ => parityCheckMatrix K ξ (l.headD 0) (l.getD 1 0)
  | none, some K =>
      matrixTable K ξ (number / 2 ^ 24) (l.headD 0) (l.getD 1 0)
  | none, none => 0

end Statements
