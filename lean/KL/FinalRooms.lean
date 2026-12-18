-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalRooms.lean: statements 1 to 3, 17 and 18 for rooms on one pair of commitments. The prover picks room, places and links with each proof. -/
import KL.RoomsProof
namespace KL.Final.Rooms
open KL.Klv KL.Ends FlashProve FlashProve.Compiler VerifiableInference
open Quick.Run (L)
variable {kinds : ℕ → Bool} (rooms : Rooms kinds)
/-- **1.** -/
theorem soundness (prover : rooms.Prover) :
    SoundForWith (rooms.system prover) rooms.extractor rooms.ValidOutput soundnessError ∧ BindsWith (rooms.system prover) rooms.extractor soundnessError :=
  ⟨soundFor_of_each (Proof.many rooms prover _ (by simp)).oneProof, fun a b c d e f g => ((Final.Proof.binds (rooms.setup 0)).1 prover.1 a b c d e f g).trans le_self_add⟩
/-- **The room doesn't change what is said.** All rooms have one function and, with marks, the same verdicts. -/
theorem roomsAgree (weights : rooms.Weights) (room) : (rooms.setup room).nextToken (weights.at room) = rooms.nextToken weights ∧ ∀ prompt output,
    ((rooms.setup room).ValidOutput (weights.at room) prompt output ↔ (rooms.setup room).WellFormed prompt output ∧ rooms.ValidOutput weights prompt output) ∧
    ∀ other, (rooms.files other).schedules.terms.marked → ∀ safeguard verdict places places', ((rooms.further other).isSome → (rooms.setup other).WellFormed prompt output) →
      rooms.IsReading weights safeguard prompt output (⟨room, places⟩, verdict) → rooms.IsReading weights safeguard prompt output (⟨other, places'⟩, verdict) :=
  ⟨(Proof.agree room 0 weights).1, fun p o => ⟨⟨fun v => ⟨v.1, Proof.valid v⟩, fun v => v.2.2 room v.1⟩, fun j m s v _ _ => (Proof.agree room j weights).2.2 m s p o v⟩⟩
/-- All rooms give one text the same logits, whatever their lengths. -/
theorem roomsShareTheLogits (weights : rooms.Weights) (room other) :
    (weights.at room).function.map (·.logits (weights.at room).tensors) = (weights.at other).function.map (·.logits (weights.at other).tensors) := by
  obtain ⟨e, t⟩ := Proof.any (i := room) (j := other) (f := (·.logits)) (Lineup.core_cards (Proof.near rooms room other) (·.2.2.1.1)) (Lineup.same_weights (·.2.2)) weights
  rw [show (weights.at room).tensors = (weights.at other).tensors from t _ _]
  simpa only [Option.map_map, Function.comp_def] using congrArg (Option.map (· (weights.at other).tensors)) e
end KL.Final.Rooms
