-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Links and twins (spec/PROTOCOL.md, section 13). -/
import Protocol.Last
import Protocol.CircuitInputs
namespace Readable
open KL List

def Oracle.openAndTest (o : Oracle) (blocks : List Block) (w : Secret) : P Unit := do
  fixed w
  let columns ← o.open
  o.test columns blocks w (← coins o.code.t) (← coins 2) (← coins 2)
/-- **A link** is the tie alone. It commits two folds of all rows, and tests both against the first table. -/
def link (o : Oracle) (oracles : List Kept) : O Tie := do
  let x ← tie o; let c ← cards; let sheet ← newSheet "folds"
  let blocks ← drawBlocks [o.code] oracles
  require (o.covered blocks ∧ blocks.all fun b => b.first + b.count ≤ o.rows) "rows"
  let w := foldedRows o.code (← layFolds o blocks sheet o.code.randomness (o.code.length / c))
    (← layFolds o blocks sheet 0 (o.code.randomness / c))
  sheet.commit
  o.openAndTest blocks w
  x.batchIn o blocks w
  openAll; pure x
/-- **A twin** shows that two stacks have the same rows: one fold of the entries is tested against both, each with its own fold of
random coefficients. -/
def twin (model root : Oracle) (oracles : List Kept) : O Unit := do
  discard (coins (apart := true)) -- No check reads it.
  let c ← cards; let sheet ← newSheet "folds"
  let blocks ← drawBlocks [model.code, root.code] oracles
  require (model.covered blocks ∧ blocks.all fun b => b.first + b.count ≤ model.rows) "rows"
  let entries ← layFolds model blocks sheet model.code.randomness (model.code.length / c)
  let rows ← [model, root].mapM fun o => return foldedRows o.code entries (← layFolds o blocks sheet 0 (o.code.randomness / c))
  sheet.commit
  for (o, w) in [model, root].zip rows do o.openAndTest blocks w
  openAll

/-- Proofs without requests add their errors to those of all batches, so they take more work and fold twice. -/
def Parameters.seldom (cards : ℕ) (salted delegates : Bool) : Parameters :=
  { cards, work := 13, lanesWork := 21, bitsWork := 22, queryWork := 24, foldWork := 0, folds := 2, pool := 2 ^ 17
    lastLength := 512, salted, delegates, direct := !delegates }
/-- A stack's code, and each oracle's rows on a card. The code of a copy is so many times as long. -/
structure Frame where
  (cards n randomness length : ℕ) (rows : List ℕ) (longer : ℕ := 1)
def Frame.oracles (f : Frame) : List Kept :=
  f.rows.zipWith (fun rows first => ⟨0, f.cards * first, rows, [], [], none⟩) (f.rows.scanl (· + ·) 0)
def Frame.copy (f : Frame) : Frame := { f with n := f.longer * f.n }
/-- The stack that a proof is given under this number, in places of width words. -/
def Frame.stack (f : Frame) (word width : ℕ) : P Stack := givenStack word f.n f.randomness f.length (f.cards * f.rows.sum) width
def Tie.finish (x : Tie) : P Program := return { ← Readable.finish with result := (x.points.id, x.answers.id) }
def proveLink (first : P Stack) (oracles : List Kept) : P Tie := do (link (← first).oracle oracles).run' {}
def linkText (f : Frame) : Text := .mk (.seldom f.cards true false) (proveLink (f.stack 1 1) f.oracles >>= Tie.finish)
/-- There is one request, whose bits and mask are 0. -/
def proveTwin (first second : P Stack) (oracles : List Kept) : P Unit := do
  checkOwn (· ⟨9, []⟩); checkOwn (· ⟨0, []⟩)
  (twin (← first).oracle (← second).oracle oracles).run' {}
/-- The root's code has its own length. The request's own arrays are unused, but for the last. -/
def twinText (f : Frame) (n : ℕ) : Text := .mk { Parameters.seldom f.cards false false with owns := 9 } do
  proveTwin (f.copy.stack 1 1) ({ f with n }.stack 8 1) f.oracles
  let own := [[1], [], [], [1], [1], [1], [1], [1, 1], []].mapIdx fun i => Own.mk (i + 1)
  return { ← finish with own := own.map (·.leaf), told := own.getLast!.leaf.id }
end Readable
