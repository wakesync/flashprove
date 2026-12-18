-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The prover of a commit proof. -/
import Prover.Sets
import Prover.Offer
import Direct.Format
import Direct.Take
import Direct.Twins.Descent
import Protocol.CommitProof
noncomputable section
open scoped Classical
namespace Readable.Direct
open Model
twin_structure Counted
twin Atom.rowsOnCard Atom.claimLeaves Atom.counted Format.reading Format.oracles Format.sets Format.byOracle
twin bringToRows openKept prove weightsOf stateFormat guardFormat
variable [Setting] [Outline]
abbrev NumberedKept := List ((List Shape × Kept.V) × ℕ)
/-- The tensors that the committed matrix w holds, on (part, entry) by oracle. -/
def NumberedKept.tensors (oracles : NumberedKept) (f : Frame) (w : Values) : Tabs F := fun number l => (oracles.find? (·.2 = number)).elim 0
  fun ((shapes, k), _) => held shapes.length (limbsIn ⟨0, k.first, k.rows, k.parts, k.tensors, none⟩ shapes f.cards (f.length / f.cards) w) l
/-- The entry in a card's row. -/
def _root_.Readable.Atom.V.inRow (w : Atom.V) (θ : Tabs F) (card row i : ℕ) : F :=
  w.entry θ ((Atom.rowsOnCard.V w).2 * ((Atom.rowsOnCard.V w).1 * card + row) + i)
/-- The same, or its limbs. -/
def _root_.Readable.Atom.V.limbsInRow (w : Atom.V) (q : Readable.Values) (θ : Tabs F) (card row i : ℕ) : List F := q.unit.elim [w.inRow θ card row i]
  fun _ => (List.range 4).map (w.limb θ ((Atom.rowsOnCard.V w).2 * ((Atom.rowsOnCard.V w).1 * card + row) + i))
/-- Advice that shows the format, the members' entries with their sets, and the advice's rows for their commitment. -/
def Mind.format (m : Mind) : Format.V × Frame × NumberedKept → Mind := fun (x, f, oracles) =>
  let θ (h : Hid) : Tabs F := Offer.pick h.leaves Offer.joined fun θ => x.Holds θ ∧
    ∀ i ≠ x.advice, θ i = oracles.tensors f (fun l => m.rows KL.given h ((f.randomness + l.headD 0) :: l.tail)) i
  let entries (n : ℕ) h (l : List ℕ) : F := let q := (Format.byOracle.V x)[n]!
    if l.length = 3 then (Format.sets.V x).idxOf q.2 else (q.1.limbsInRow q.2 (θ h) l[0]! l[1]! l[2]!).getD l[3]! 0
  Mind.operands { m with get := Function.update (Function.update m.get "table" fun i h => θ h i) "entries" entries }
    fun j _ h l => (Format.reading.V x x.advice)[j]!.1.inRow (θ h) l[0]! l[1]! l[2]!
at_hint "format" b : Format × Frame × List ((List Shape × Kept) × ℕ) => (·.format b)
end Readable.Direct
namespace Readable.Direct
twin proveFormat
end Readable.Direct
