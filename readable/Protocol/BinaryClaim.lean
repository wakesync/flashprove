-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The binary claim, and how roots close (spec/PROTOCOL.md, section 5). -/
import Protocol.BinaryRoot
import Protocol.Queries
namespace Readable
open KL List

/-- Elements of E whose bits (card, i, bit) lie in a sheet, and their weights in the binary claim. -/
structure Spelled where
  bits : Secret
  weights : List (Ix → Ix → ExE) := []
deriving Inhabited
/-- **The binary claim** says that these add up to 0 in E: public terms, terms on tables' words, on spelled elements, and on the
fingerprints' parities, and the weights on folded rows, which the roots keep. -/
structure Binary where
  known : List ExE := []
  terms : List (Hashed × RootTerm) := []
  spelled : Array Spelled := #[]
  parities : List (Secret × Leaf) := []
  /-- Roots that aren't folded yet, the tables under all roots so far, and those that have all their terms. -/
  (roots : List BinaryRoot := []) (hashed done : List Hashed := [])
  /-- Unused masks, by the number of the spelled array and the first element; sheets that stay open to the binary end. -/
  (masks : List (ℕ × ℕ) := []) (held : List Sheet := [])
  /-- Masks are kept ready for so many closings. -/
  closings : ℕ := 1
def Binary.empty (s : Binary) : Bool :=
  s.known.isEmpty ∧ s.terms.isEmpty ∧ s.spelled.isEmpty ∧ s.parities.isEmpty ∧ s.roots.isEmpty
abbrev B := StateT Binary D

/-- The public terms, and one more, as one element. -/
def absorbE (more : ExE) : B Leaf := do
  let x ← defineWords "binary public" (arrE ; totalE (more :: (← get).known))
  modify ({ · with known := [x.asElements []] }); pure x
def Sheet.holdToEnd (sheet : Sheet) : B Unit := do sheet.hold; modify fun s => { s with held := sheet :: s.held }
/-- Room for the bits of n elements on each card. -/
def Sheet.spell (sheet : Sheet) (n : ℕ) (masks := false) : B ℕ := do
  let k := (← get).spelled.size
  require (k < 2 ^ 20 ∧ (← cards) * n < 2 ^ 40) "too many elements"
  let bits ← sheet.add [n, 128]; hint "spelled" (bits, k, masks); sheet.holdToEnd
  modifyGet fun s => (s.spelled.size, { s with spelled := s.spelled.push { bits } })
def weighSpelled (k : ℕ) (w : Ix → Ix → ExE) : B Unit := do
  let some x := (← get).spelled[k]? | throw "no such elements"
  fixed x.bits
  modify fun s => { s with spelled := s.spelled.modify k fun x => { x with weights := w :: x.weights } }
/-- Masks for so many sum-checks, each of so many messages. -/
def Sheet.addMasksE (sheet : Sheet) (count messages : ℕ) : B (List (ℕ × ℕ)) := do
  let k ← sheet.spell (ceilDiv (27 * messages * count) (← cards)) (masks := true)
  pure ((range count).map (k, 27 * messages * ·))
/-- The caller moves the summands' terms; the masks' weights and the public terms join the claim here. -/
def maskedSumcheckE (masks : ℕ × ℕ) (messages bits : ℕ) (further : ℕ → ℚ≥0 := 0) : B OutcomeE := do
  hint "masks in E" ((← get).spelled[masks.1]!.bits, masks)
  let x ← sumcheckE messages bits further; let n := (← get).spelled[masks.1]!.bits.shape[1]!
  weighSpelled masks.1 fun card i => sumE t < 27 * messages; x.onMasks [t] * sameE (masks.2 + t) (n * card + i)
  modify fun s => { s with known := x.known :: s.known }; pure x

/-- A root whose rows are folded, with the terms on tables that the sum-check took. -/
structure FoldedRoot where
  (root : BinaryRoot) (terms : Hashed → List RootTerm) (fold : OutcomeE)
/-- Roots that have all their terms share one sum-check over the six bits of the row. Its point folds the rows. -/
def foldRoots : B (List FoldedRoot) := do
  let s ← get
  let (ready, roots) := s.roots.partition (·.tables.all (· ∈ s.done))
  if ready.isEmpty then return []
  let mask :: masks := s.masks | throw "no binary masks"
  let (taken, terms) := s.terms.partition (·.1 ∈ ready.flatMap (·.tables))
  set { s with roots, masks, terms }
  hint "rows in E" (ready, taken)
  let more ← choicesOf "fold work"; setChoices "fold work" more.tail -- The author may add work (spec/LONG.md).
  let fold ← maskedSumcheckE mask 2 (18 + (more.headD []).sum) fun round => (ready.map (·.plan.foldRisk round)).sum
  pure (ready.map (⟨·, fun t => (taken.filter (·.1 = t)).map (·.2), fold⟩))
/-- The folded rows are committed by now. Returns their lengths and the weights on them. -/
def openRoots (folded : List FoldedRoot) : B (List (ℕ × RowWeights)) := folded.mapM fun x => do
  let (known, weights) ← openRoot x.root x.terms x.fold
  discard (absorbE known); pure (x.root.length, weights)
def commitWithFolded (tables : List Hashed) (folded : List FoldedRoot) : B Unit := do
  let hashed := tables ++ (← get).hashed
  require (tables.all (hashed.count · = 1)) "a table under two roots"
  hint "folded rows" folded
  let root ← commitRoot tables (folded.map (·.root.length))
  let folded ← openRoots folded
  modify fun s => { s with roots := s.roots ++ [{ root with folded }], hashed }
/-- Commits tables under a binary root. A root A also takes the folded rows of the roots that can close. -/
def hashTables (tables : List Table) (rootA := false) : B Unit := do
  commitWithFolded (tables.map (·.asHashed)) (← if rootA then foldRoots else pure [])
end Readable
