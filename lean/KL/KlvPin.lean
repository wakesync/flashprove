-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KlvPin.lean: the texts are fixed ahead. A verifier holds one digest of them all, and runs on no others. -/
import KL.Sheet
namespace KL.Main
open KL.Klv KL.Hash
open Quick.Run (L)

/-- The digest of, role after role, a byte for whether the text is there and its digest; then the number and digest of each later text. -/
def pinOf (src : Sources) : ByteArray :=
  blake false (((roles.map fun r => Task.spawn fun _ => (src r).elim (⟨#[0]⟩ : ByteArray) fun a => ⟨#[1]⟩ ++ blake false a) ++
    further.mapIdx fun i r => Task.spawn fun _ => (src r).elim .empty fun a => ⟨#[2 + i.toUInt8]⟩ ++ blake false a).foldl (· ++ ·.get) .empty)
/-- A note, which no check reads: how many of the words with answers at outside points have no pad. -/
def padNote (T : Papers) : String :=
  let skips (ms : List Move) : List ℕ := ms.flatMap fun
    | .draw _ _ _ watch => watch.filterMap fun | .outside _ _ _ C => some C.skip | .luck (.outside O) | .luck (.ready O _) => some O.code.skip | .luck (.foldOutside O) => some O.code.skip | _ => none
    | _ => []
  let once (h : Half) := h.code.skip :: skips h.ties.1.moves ++ h.links.elim [] (skips ·.1.moves)
  let all := once T.model ++ once T.guard ++ skips T.moves.1
  if 0 ∈ all then s!"pads: {all.count 0} of {all.length} oracles have none" else s!"pads: all {all.length} oracles have one"
variable {β : Type} (no : β) (go : Papers → ByteArray × ByteArray → β) (pin : ByteArray) (src : Sources)
def laidOf : ByteArray × ByteArray := ((src "laid").getD .empty, (src "glaid").getD .empty)
/-- **The program runs only on the pinned texts**, with a safeguard. -/
def pinned : β := if L (pinOf src) = L pin then let laid := laidOf src; match papers src with | .ok (T, true) => go T laid | _ => no else no
theorem pinned_eq : pinned no go pin src = no ∨ L (pinOf src) = L pin ∧ ∃ T, papers src = .ok (T, true) ∧ pinned no go pin src = go T (laidOf src) := by
  unfold pinned; generalize pinOf src = d; generalize papers src = x
  split; swap; exact .inl rfl
  rcases x with _ | ⟨T, _ | _⟩
  exacts [.inl rfl, .inl rfl, .inr ⟨‹_›, T, rfl, rfl⟩]
/-- The programs print the note. -/
def noting : β := if L (pinOf src) = L pin then let laid := laidOf src; match papers src with | .ok (T, true) => dbgTrace (padNote T) fun _ => go T laid | _ => no else no
@[csimp] theorem pinned_noting : @pinned = @noting := rfl
end KL.Main
