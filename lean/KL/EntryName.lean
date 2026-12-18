-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/EntryName.lean: notes tell whether the function is far (the ending). -/
import KL.EntrySplit
namespace KL.Entry
open KL.Klv KL.Main KL.Hash
/-- The ending of these texts. -/
def farIn (src : Sources) : Bool := (Bridge.readSetup (laidOf src).1).1.afar
theorem farIn_eq (src) : farIn src = (Bridge.laidBy (laidOf src)).lineup.afar := rfl
/-- The ending that a note tells. Toys name no line-up, nor does the part that rooms share, which takes no batch. -/
def farOf (note : String) : Option Bool := let a := (note.splitOn ", ").getD 3 ""; if a.startsWith "line-up " ∧ a ≠ "line-up none" then some (a.startsWith "line-up far ") else none
def endsAs (note : String) (far : Bool) : Bool := (farOf note).all (· = far)
/-- As keep, and the note tells the ending. -/
def keepNamed (pin : ByteArray) (src : Sources) (proofs : Run.Proofs) (once batch : List Bridge.Named) (text : Option String) (tokens build : String) : Option ByteArray :=
  (keep pin src proofs once batch text tokens build).filter fun a => farOf (noteOf a) = some (farIn src)
@[noinline] def endsFar (far : Bool) (a : Option ByteArray) : Option ByteArray := a.filter fun a => farOf (noteOf a) = some far
/-- The same, and the texts' bytes are let go early. -/
def keepNamedEarly (pin : ByteArray) (src : Sources) (proofs : Run.Proofs) (once batch : List Bridge.Named) (text : Option String) (tokens build : String) : Option ByteArray :=
  endsFar (farIn src) (keep pin src proofs once batch text tokens build)
attribute [local irreducible] keep farIn farOf noteOf in
@[csimp] theorem early_eq : @keepNamed = @keepNamedEarly := by funext; unfold keepNamed keepNamedEarly endsFar; rfl
theorem keepNamed_eq {pin src proofs once batch text tokens build a} (h : keepNamed pin src proofs once batch text tokens build = some a) :
    keep pin src proofs once batch text tokens build = some a ∧ ∀ far, endsAs (noteOf a) far ↔ far = farIn src :=
  let ⟨k, n⟩ := Option.filter_eq_some_iff.1 h; ⟨k, fun far => by simp [endsAs, of_decide_eq_true n, eq_comm]⟩
attribute [local irreducible] noteOf blake readKept readThin writeThin writeKept fits hold unheld opening base bare in
/-- Held and split files carry the kept file's note. -/
theorem notes {text log c c' f later build digest a digest' a'} :
    (∀ b ∈ holding text log c c' f later build digest a, noteOf b 3 = noteOf a) ∧ (∀ b ∈ split build digest a, noteOf b.2 3 = noteOf a) ∧ (∀ b ∈ join text c c' build digest a digest' a', noteOf b 3 = noteOf a 3) := by
  refine ⟨fun _ m => of_decide_eq_true (Option.filter_eq_some_iff.1 m).2, fun _ m => ?_, fun _ m => ?_⟩ <;>
    simp only [split, join, Option.mem_def, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at m
  · obtain ⟨_, -, k, rfl⟩ := m; exact k.1.2
  · obtain ⟨_, -, _, -, k, rfl⟩ := m; exact k.2.2
end KL.Entry
