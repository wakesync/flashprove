-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalRoomsMore.lean: further statements for rooms: numbers, the client's bar, which room takes a long request, pieces, and 1 and 2 of FlashProve 0.16.0. -/
import KL.FinalRooms
import KL.FinalStrong
import KL.FinalLong
import KL.PublishedKit
import KL.CardsChat
namespace KL.Final.Rooms
open KL.Klv KL.Bridge KL.Ends FlashProve.Compiler
open VerifiableInference hiding finalSoundnessError finalBindingError soundnessErrorInQueries errorFactorPerQuery verifierQueryAllowance
variable {kinds : ℕ → Bool} (rooms : Rooms kinds)
/-- **Long requests in integers**: of the texts that some room takes, a room takes those that fit its rows, short of a shut one. -/
theorem whichRoomTakes (two : ∀ i, (rooms.files i).layout.lineup matches .every ..) (prompt output) (taken : ∃ other, (rooms.setup other).WellFormed prompt output) (room) :
    let asked := request prompt output; let terms := (rooms.files room).schedules.terms
    (rooms.setup room).WellFormed prompt output ↔ asked.length + terms.added ≤ terms.upTo terms.rows := by
  let f : Lineup → ℕ := fun | .ten S => S.dims.tokens | _ => 0
  have ends i : (rooms.files i).schedules.terms.vocabulary = f (rooms.files room).layout.lineup.core ∧ (rooms.files i).schedules.terms.start = (rooms.files 0).schedules.terms.start := by
    refine ⟨?_, congrArg (·.start) (rooms.alike i).function.2⟩
    rw [Proof.near rooms room i]
    obtain ⟨X, m⟩ := List.exists_mem_of_length_pos (l := pair (rooms.files i).schedules (rooms.files i).layout) Lineup.length_members.1
    rw [← show X.ends.toTerms = (rooms.files i).schedules.terms from ((Final.Proof.whole (rooms.setup i) (Final.Proof.spread (two i))).2 X m).1]
    have t := two i
    unfold pair pairAt Bridge.Setup.members at m; generalize unshared _ _ = B at m; generalize (rooms.files i).layout.lineup = U at m t ⊢
    cases U <;> first | (cases t; done) | (cases List.mem_singleton.1 m; rfl)
  obtain ⟨j, a, b, c, d, e, f, ⟨g, -⟩, -⟩ := taken
  have r : Single.rows (rooms.setup room).schedules (rooms.setup room).layout = (rooms.setup room).schedules.terms.rows := if_pos (by have := two room; revert this; simp only [setup]; cases (rooms.files room).layout.lineup <;> rintro ⟨⟩ <;> rfl)
  have q := Final.Proof.question (rooms.setup room); have p := (Final.Proof.long (rooms.setup room) (two room)).1.2
  simp only [Terms.le_upTo]
  refine ⟨fun fit => ⟨?_, fit.2.2.2.2.2.2.2.2⟩, fun ⟨y, free⟩ => ⟨a, b, c, d, e, fun t m => ((f t m).trans_eq (ends j).1).trans_eq (ends room).1.symm, ⟨fun s m => g s ((ends j).2.trans ((ends room).2.symm.trans m)), fun n m => ?_⟩, ?_, free⟩⟩
  · have u := fit.2.2.2.2.2.2.2.1; have v := fit.2.2.2.2.2.2.1.2; rw [if_neg q] at u; rw [r] at u v; unfold Manner.added; simp only [setup] at p u v ⊢; revert p v
    rcases (rooms.files room).schedules.terms.prompted with _ | n <;> intro p v; · exact u
    have := (v n rfl).trans_eq (p n rfl); simp only [Option.getD_some]; omega
  · rw [r, p n m]; rw [Manner.added, show (rooms.files room).schedules.terms.prompted = some n from m] at y; simp only [setup, Option.getD_some] at y ⊢; omega
  · rw [if_neg q, r]; exact le_trans (Nat.add_le_add_left (Nat.le_add_right ..) _) y
end KL.Final.Rooms
