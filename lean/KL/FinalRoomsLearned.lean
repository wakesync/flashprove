-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalRoomsLearned.lean: over rooms too, the statement's lists of what is learned are complete; and a room can be booked ahead of the reply. -/
import KL.FinalRoomsServe
namespace KL.Final
open KL.Klv KL.Bridge KL.Ends FlashProve FlashProve.Compiler VerifiableInference
open StatementLanguage (Learned Statement)
/-- **Booking needs no reply.** A setup that takes a prompt with one output takes it with all that are no longer. -/
theorem shorterOutputsFit (setup : Setup) {prompt longest output : List Token} (fits : setup.WellFormed prompt longest) (some : output ≠ []) (shorter : output.length ≤ longest.length)
    (known : ∀ token ∈ output, token < setup.schedules.terms.vocabulary) : setup.WellFormed prompt output := by
  obtain ⟨a, b, c, -, e, f, ⟨g, i⟩, j⟩ := fits; have := List.length_pos_iff.2 some
  simp only [request, Request.length, Request.token, List.length_append, List.forall_mem_append] at c f g i j
  refine ⟨a, b, c, ?_, e, List.forall_mem_append.2 ⟨f.1, known⟩, ⟨fun s m => ?_, fun n m => ?_⟩, ?_⟩ <;> simp only [request, Request.length, Request.token, List.length_append]
  · rw [List.length_drop]; omega
  · rw [← List.length_drop] at c; rw [← g s m, List.getD_append _ _ _ _ c, List.getD_append _ _ _ _ c]
  · have := i n m; omega
  · omega
namespace Rooms
variable {shared : ℕ → Bool} {rooms : Rooms shared} (provider : rooms.Provider) (safeguard : rooms.Safeguard) (weights : rooms.Weights)
/-- **What a word tells of a batch.** The length classes are the room that was asked for, and the mode is the one that proved it. -/
noncomputable def Provider.told (batch : VerifiableInference.Batch (Option rooms.Places)) (asked : rooms.Places) (word : Learned) : Told rooms.Places :=
  let picked := provider.pick weights safeguard asked (batch.members.map (·.1)); let room := picked.1
  let texts := batch.members.map fun member => ((provider.score weights room member.1).getD 0 :: member.1.prompt, member.1.output)
  match word with
  | .ownRequests => .requests batch.corrupted | .ownScores => .scores (batch.corrupted.map (provider.score weights room)) | .orderInBatch => .numbers (Final.Provider.numbers batch)
  | .otherLengthClasses => .places asked | .mode => .places picked
  | word => .ofVerdicts (rooms.further room) ((List.range (rooms.files room).schedules.slots).map fun slot => (rooms.setup room).wholeVerdict picked.2 (weights.at room) (safeguard.at room) texts slot) word
end Rooms
end KL.Final
