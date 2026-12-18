-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/HidesSim.lean: the simulator. It knows the programs, a view and the size of a seed; no weights, witness or plan. -/
import KL.Prover
set_option linter.unusedSectionVars false
noncomputable section
namespace KL
open Finset Function FlashProve FlashProve.Compiler VerifiableInference
open scoped ENNReal NNRat Classical

variable {p : ℕ} [Big p]
/-- What the verifier sees of a move, from the shown leaves. -/
def Move.seen (σ : Leaves (ZMod p)) : Move → List (Iop.Move ℕ)
  | .draw _ counts _ _ => [.toss counts.sum]
  | .send id shape => [.message (writeAt (width id) shape (σ id))]
  | .commit id n rows => [.oracle id ⟨n, width id * rows⟩]
  | .query id f M s i r => [.answer [f] (placesOf (σ M) (s.top + 1) (i.top + 1)) [(placesOf (σ M) (s.top + 1) (i.top + 1)).map fun place =>
      columnAt (width f) (r.top + 1) (σ id) (((List.range (s.top + 1)).map (placeOf (σ M) (i.top + 1))).idxOf place)]]
  | _ => []
def movesOf (σ : Leaves (ZMod p)) (ms : List Move) : List (Iop.Move ℕ) := ms.flatMap (Move.seen σ)

namespace System
variable (S : System p)
abbrev firstMoves (batch : Bool) : List Move := Plans.moves S.toPrograms batch false
abbrev lastState (batch : Bool) : State := S.last batch (S.firstMoves batch)
abbrev toss (batch : Bool) (tosses : Tosses) : Tossed p := tossed S.toGround tosses (S.firstMoves batch)
/-- The drawn leaves beside those that the verifier holds at the start. -/
def pub (batch : Bool) (tosses : Tosses) (seen : Leaves (ZMod p)) : Leaves (ZMod p) := fun i =>
  if i ∈ drawn (S.firstMoves batch) then (S.toss batch tosses).leaves i else seen i
/-- Leaves that fit the coins, the start, the seeds, in a batch the copy's columns, the definitions and the shared checks. -/
structure Consistent (batch : Bool) (view : View) {size : ℕ} (tosses : Tosses) (seen : Leaves (ZMod p)) (table : ℕ → Bytes)
    (seeds : Tape p view.items.length size) (σ : Leaves (ZMod p)) : Prop where
  known : ∀ i ∈ [dom, givenZ] ++ (S.lent batch).map (·.1) ++ (S.part batch).book.base ++ drawn (S.firstMoves batch) ++ (if batch then [givenAns] else []), σ i = S.pub batch tosses seen i
  columns : batch → ∀ id M s i r, .query id given M s i r ∈ S.firstMoves batch → σ id = clip [s.top, r.top] fun l =>
    readLeaf [S.rows - 1] (table (placeOf ((S.toss batch tosses).leaves M) (i.top + 1) (l.headD 0))) l.tail
  items : ∀ (j : ℕ) (item : Item), view.items[j]? = some item →
    item.Fits (S.lastState batch) (showings S.toGround (S.pub batch tosses seen) view (S.firstMoves batch) (S.skipAt batch)) σ (tapeLeaf seeds j)
  clipped : ∀ q ∈ (S.lastState batch).fixed, q.1 ∈ (S.lastState batch).shown → q.1 ∈ (S.part batch).book.base ∨ clip q.2 (σ q.1) = σ q.1
  defined : ∀ id params body, .define id params body ∈ S.firstMoves batch → id ∈ (S.lastState batch).shown → σ id = bodyVal σ (S.toss batch tosses).coins params [] body
  ghosts : ∀ id g, .ghost (.is id g) ∈ S.firstMoves batch → id ∈ (S.lastState batch).shown → σ id = g.val σ
  checks : ∀ c ∈ (S.lastState batch).checks, c.shared (S.cfg batch) → c.Holds σ (S.toss batch tosses).coins (S.lastState batch).now
  made : ∀ id how, .made id how ∈ view.solve → how.bare → σ id = how.val 0 0 σ (S.toss batch tosses).coins
  domain : σ dom = domLeaf S.toGround
/-- The shown part of consistent leaves. -/
def solved (batch : Bool) (view : View) {size : ℕ} (tosses : Tosses) (seen : Leaves (ZMod p)) (table : ℕ → Bytes) (seeds : Tape p view.items.length size) :
    Leaves (ZMod p) := visible (S.lastState batch) (Classical.epsilon (S.Consistent batch view tosses seen table seeds))
def seenOnce (point : Bytes) : Leaves (ZMod p) := S.seen false S.onceData (samplePoints p point) 0
/-- The word (number 0) and the copy: the values of their seeds. -/
def seedColumn (view : View) {size : ℕ} (seeds : Tape p view.items.length size) (number : ℕ) : ℕ → Bytes :=
  column S.rows (encoded (S.codeAt (number != 0)).n S.tail S.rows (domLeaf S.toGround)
    (tapeLeaf seeds (view.items.idxOf (.rows (if number = 0 then given else copy) 0 S.rows S.tail)) [S.tail - 1, S.rows - 1]))
/-- **The simulator of the commitment.** -/
def simulateOnce (view : View) (size : ℕ) (coins : Iop.SetupCoins) : PMF (List (Iop.Offline ℕ)) :=
  (PMF.uniformOfFintype (Tape p view.items.length size)).map fun seeds =>
    let σ := S.solved false view coins.2 (S.seenOnce (digestBytes coins.1)) (fun _ => []) seeds
    [⟨writeLeaf [1, S.rows - 1] (σ givenAns), movesOf σ (S.firstMoves false), S.index (S.offline false) σ, [[]],
      fun number place => if number ≤ 1 ∧ place < (S.codeAt (number != 0)).n then S.seedColumn view seeds number place else []⟩]
/-- The places at which a batch reads the copy. -/
def opened (tosses : Tosses) : Finset ℕ := ((S.firstMoves true).flatMap fun
  | .query _ f M s i _ => if f = given then (List.range (s.top + 1)).map (placeOf ((S.toss true tosses).leaves M) (i.top + 1)) else [] | _ => []).toFinset
/-- **The simulator of a batch.** -/
def simulateBatch (view : View) (size : ℕ) (mode : S.Mode) (tosses : Tosses) (index : Bytes) (table : ℕ → Bytes) : PMF (Bytes × List (Iop.Move ℕ) × Outcome p) :=
  (PMF.uniformOfFintype (Tape p view.items.length size)).map fun seeds =>
    let σ := S.solved true view tosses (S.seenBatch mode index) table seeds
    ([0, 0], movesOf σ (S.firstMoves true), false, σ, (S.toss true tosses).coins)
end System
end KL
