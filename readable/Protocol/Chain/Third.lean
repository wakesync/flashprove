-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The running claim over G = GF(2 ^ 127) (spec/LONG.md, section 3). -/
import Protocol.Floats.Stage
import Protocol.Chain.Switch
import Protocol.CircuitInputs
namespace Readable.Chain
open KL List

/-- **G's claim** says that public terms and terms on masks add up to 0, with those that callers owe. -/
structure Parked where
  (known : Array Ex := #[]) (terms : Terms := {})
/-- The masks are the pairs of a table of their own, on (card, column, pair). Pieces may still gain terms. -/
structure Third where
  (key masks work : ℕ) (poolTable : Table) (used : ℕ := 0) (pieces : List Table := []) (parked : Parked := {})
def Third.pool (s : Third) : Secret := { key := s.key, shape := [s.masks] }
/-- Steps over G, and steps between these. -/
abbrev G := StateT Third P
abbrev T := StateT Third L
/-- What has its meaning in G. -/
structure InG (α : Type) where get : α

/-! ## Steps over G -/
/-- Runs x on G's claim: strings give coins in G, messages have elements of G, and definitions are sums in G. -/
def runG {α : Type} (x : G α) (s : Third) : P (InG α × Third) := do
  let outer ← notLate get
  modify ({ s.parked, · with work := s.work, late := some { q := domain, third := true }, modulus := some ⟨2, []⟩ })
  let (y, s) ← x s
  modifyGet fun t => ((⟨y⟩, { s with parked := { t with } }), { t with
    known := outer.known, terms := outer.terms, reached := outer.reached, work := outer.work, late := none, modulus := none })
def inG {α : Type} (x : G α) : T (InG α) := (runG x ·)
/-- An array modulo p as integers; in exponents, two words as one number, and the index itself. -/
def _root_.Readable.Leaf.integers (x : Leaf) : List Ix → Ex := x.reading 4
def _root_.Readable.Leaf.halves (x : Leaf) : List Ix → Ex := x.reading 1
def indexAt (i : Ix) : Ex := domain.reading 3 [i]
/-- The move of Protocol/Sheet over G. All rounds have the degree of the last. -/
def moveG (summands : List Summand) : G Outcome := do
  require (summands.all fun s => s.operands.all (·.1.all (· < s.dims.length))) "axes"
  let rounds := (summands.map (·.rounds)).foldl max 1; let summands := summands.map (·.placed rounds)
  let D := (degrees rounds summands false).last; let g : Degrees := ⟨rounds, D, D, D⟩; let n := g.masks + padsOf summands
  let s ← getModify fun s => { s with used := s.used + n }
  require (s.pieces.any (·.id = s.poolTable.id) ∧ s.used + n ≤ s.masks) "no masks"
  require (summands.all (·.fits g true)) "a summand doesn't fit"
  hint "masks" s; hint "products" (g, summands)
  sumcheck g summands (s.pool.part s.used [n]) s.work
/-- T to the power of a sum modulo 2 ^ 127 - 1. -/
def exp (name : String) (a : Arr) : W Leaf := return ⟨← remember 3 name a fun id vs ts => .ghost id (sumIn 3 vs ts), a.shape⟩
/-- Numbers from 1 to 2 ^ 127 - 2 in two words, off the last toss. -/
def exponents (n : ℕ) (risk := degreeRisk 2) : P Leaf := do made "exponents" (← rawStrings n risk) (.expo n)

/-! ## Pairs under binary roots -/
def beginThird (masks work : ℕ) : P Third := do
  let key := (← newSecret [masks]).key; let poolTable ← piece "pool" (masks / (← cards))
  require ((← cards) ∣ masks ∧ masks ≤ 2 ^ 18 ∧ poolTable.id < 2 ^ 24) "pool"
  hint "pool" poolTable; pure { key, masks, work, poolTable }
/-- A root whose pieces wait for the switch. With tables, it takes the folded rows of roots that can close. -/
def waitingRoot (tables pieces : List Table) : T Unit := do
  hashTables (tables ++ pieces) (rootA := !tables.isEmpty); modify fun s => { s with pieces := s.pieces ++ pieces }
def switched (table : Table) (W : Arr) (column pair : List Ix → Ix) : P Switched :=
  return ⟨table.asHashed, (← define "switched weights" W).wordsG, fun is => 32 * column is + pair is⟩
/-- Pairs count as elements, or by their bits with the weights onBit. -/
def lastOfG (elements byBits : List Switched) (onBit : Arr) : G Switch := do
  let c ← cards; let s ← get; let t := s.poolTable; let onMask ← define "weights on" (← weightsOn s.pool)
  let masks ← switched t (arr card < c, column < t.A, s < 32; onMask [32 * (t.A * card + column) + s]) (·[1]!) (·[2]!)
  let units ← define "units" (arr b < 128; twoPower b - same b 127 * twoPower 127)
  let onBits (w : Arr) : P WordsG := return (← define "on bits" (arr i < 128, b < 128; units [i] * w [b])).wordsG
  noTermsLeft; pure ⟨[(elements ++ [masks], ← onBits units), (byBits, ← onBits onBit)], (← absorb).wordsG⟩
end Readable.Chain
