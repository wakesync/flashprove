-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Steps, tosses, secrets and parameters, as plain data. -/
import Protocol.Floats.Readings
import Protocol.ForProofs.Signs
import KL.Sheet
namespace Readable
open KL
deriving instance Hashable for Var, Aff, Head, KL.Term
deriving instance BEq for Main.Given

/-- Protocol/Overview says what each step hashes. send and query give sizes less 1 (tops). -/
inductive Step
  | draw
  | send (id : ℕ) (shape : List ℕ)
  | commit (id n rows leafRule : ℕ)
  | query (id oracle positions opened n rows : ℕ)
  | define (id : ℕ) (params : List Var) (body : List KL.Term)
  | ghost (id : ℕ) (g : Ghost)
/-- What a run of random strings serves for. It decides their order in a toss (Protocol/CircuitInputs): first the step's own,
then lines of coins over the prime, then all other strings by rank. -/
inductive Use | own | coins (line : ℕ) | strings (rank : ℕ)
deriving DecidableEq, Inhabited
/-- A toss: its bits of work, its runs of random strings, and the arrays that are made of them. -/
structure Toss where
  work : ℕ
  runs : Array (ℕ × Use) := #[]
  made : Array (ℕ × ℕ × Made) := #[]
  /-- For proofs: by run as drawn, the chance that it lets a false claim pass. -/
  risks : Array ℚ≥0 := #[]
deriving Inhabited

/-- An array that the prover has fixed and the verifier can't see, or a part of one. entry gives its entries from the whole's. -/
structure Secret where
  key : ℕ
  shape : List ℕ
  entry : (List Ix → Ex) → List Ix → Ex := id
  /-- Of an array in a sheet: it lies ahead of this entry of the sheet. -/
  stop : ℕ := 0
deriving Inhabited
/-- The array with the entries f x, which are linear in x. -/
def Secret.view (x : Secret) (shape : List ℕ) (f : (List Ix → Ex) → List Ix → Ex) : Secret :=
  ⟨x.key, shape, fun whole => f (x.entry whole), x.stop⟩

/-- The part of x with these sizes that begins at the entry first of its last axis. -/
def Secret.part (x : Secret) (first : ℕ) (shape : List ℕ) : Secret :=
  let n := x.shape.length - 1
  x.view (x.shape.dropLast ++ shape) fun y is => y (is.take n ++ [first + digits ((is.drop n).zip shape)])

/-- An oracle of n positions. The index's is opened once. -/
structure Codeword where
  (id n rows : ℕ) (index : Bool := false)
deriving Inhabited
/-- t one-hot rows of length n, for among = (n, t); perhaps in distinct cells. -/
structure Positions extends Leaf where
  (among : ℕ × ℕ) (cell : Option ℕ)
/-- The points of a copy. -/
structure TiedLeaf extends Leaf
instance : Coe TiedLeaf Leaf := ⟨(·.toLeaf)⟩
def placing (n t : ℕ) (cell : Option ℕ) : Made := cell.elim (.spots n t) (.cells n t)
/-- An array that only the last checks read. -/
structure Sealed where leaf : Leaf
deriving Inhabited
/-- An array that each reader has for itself. Number 0 is its mask. -/
structure Own where (number : ℕ) (shape : List ℕ)
deriving Inhabited
def ownNumber (n : ℕ) : ℕ := if n = 0 then KL.mask else 2 ^ 24 + 16 + n % 2 ^ 20
def Own.leaf (x : Own) : Leaf := ⟨ownNumber x.number, x.shape⟩

/-- The circuit to which the arithmetic is handed (Circuit.Solves in Top/Iop), with the arrays of its inputs and outputs. -/
structure Circuit where
  inputs : List ℕ
  (outputs file cards cells sixteens twos ones fed handed : ℕ)
  /-- A secret array that inputs and outputs may read, and the verifier doesn't. -/
  words : Option ℕ := none

/-- A model's words on a card, at equal steps. -/
structure Stride where (card first step : ℕ)
deriving DecidableEq, Hashable, Inhabited
/-- The bounds of the digits of a chunk's number. It is live if these masks are 1, each at its digit or else at 0. -/
structure Chunks where (bounds : List ℕ) (masks : List (Stride × ℕ))
deriving DecidableEq, Inhabited
/-- Labels of pages among a model's words (Protocol/Hiding), with the blank address and the chunks from each first address on. -/
structure Paged where
  (name : String) (pages bits blank : ℕ) (members : List (ℕ × Chunks))
deriving DecidableEq, Inhabited
structure Parameters where
  cards : ℕ
  /-- Bits of work ahead of most coins, the rounds of step 6, random 0/1 weights, positions and queries, and a single fold. -/
  (work lanesWork bitsWork queryWork foldWork : ℕ)
  /-- How many folded rows an opening has, and how many masks are committed at a time. -/
  (folds pool : ℕ)
  /-- Oracles are folded until their rows add up to at most this length. -/
  lastLength : ℕ
  /-- Whether leaves have salts, and whether the arithmetic is handed to a circuit. -/
  (salted delegates : Bool)
  /-- If no circuit is at hand, the verifier computes the outputs itself. -/
  direct : Bool := false
  /-- How many narrow slices a long place may have under a binary root; if set, the best A of a large copy. -/
  (narrow : ℕ := 1) (copyAlong : ℕ := 0)
  /-- Whether there are advised arrays (Protocol/Floats). Only then do steps look into expressions. -/
  advice : Bool := false
  /-- How many arrays each reader has beside its mask. -/
  owns : ℕ := 0
  /-- Of a class: how many words each card has, their runs (name, first, length), those that label pages, and tiles. -/
  (share : ℕ := 0) (words : List (String × ℕ × ℕ) := []) (forms : List Paged := []) (tiles : List (String × List ℕ) := [])
deriving Inhabited
/-- Advised arrays have no definitions. -/
def Parameters.lazy (p : Parameters) : Bool := p.advice && !p.direct

/-- Linear forms, by secret and power. -/
abbrev Terms := Assoc (ℕ × ℕ) (Array ((List Ix → Ex) → Ex))
/-- A *late* running claim, modulo the drawn prime q (Protocol/Floats). Its sum-checks multiply all other terms by their coins.
The terms on secrets from before sum-check k are kept apart, with the factor that they have gained since. -/
structure Late where
  (q : Leaf) (older : List (Leaf × Terms) := [])
  /-- The claim is over G = GF(2 ^ 127) instead (Protocol/Chain). An element is held as two words. -/
  third : Bool := false
end Readable
