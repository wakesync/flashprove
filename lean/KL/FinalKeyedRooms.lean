-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalKeyedRooms.lean: statements 4 to 6 over rooms, for files as served and the verifier under keys. -/
import KL.FinalKeyedServe
noncomputable section
namespace KL.Final.Rooms
open KL.Klv KL.Paths FlashProve FlashProve.Compiler VerifiableInference CommitAndProve
open scoped ENNReal Classical
variable {kinds : ℕ → Bool} (rooms : Rooms kinds)
/-- The indexers of all rooms, one after the other. -/
def indexing : Indexing rooms.Places Tag := ⟨_, (List.finRange _).mapM fun room => (rooms.setup room).sealing.make (Final.Proof.facts _).2.1.some, fun made places => made.getD places.1 ⟨someTag, [], fun _ => [], default⟩⟩
def named : (Σ room, (rooms.setup room).Places × Tag) ≃ rooms.Places × Tag := ⟨fun m => (⟨m.1, m.2.1⟩, m.2.2), fun m => ⟨m.1.1, m.1.2, m.2⟩, fun _ => rfl, fun _ => rfl⟩
/-- **What a provider adds**: all seals at the start, and in each batch the tag and the openings of its room's index. -/
abbrev adding := rooms.sealing.recast rooms.indexing rooms.named ℕ
/-- A batch's file names room and places that proved it. -/
abbrev keyedInterface : Interface := naming (keyedTurns rooms.Places)
variable {rooms}
namespace Provider
variable (provider : rooms.Provider)
variable (budget : LinkBudget) (safeguard : rooms.Safeguard) (weights : rooms.Weights) (hash : Hash)
omit provider in
def keyedReadings (commitments : Commitment × Commitment) (shared : rooms.KeyedProof) (evidence : List Bytes) := (rooms.keyedBitCheck.read commitments (rooms.keyedBitCheck.shared shared) evidence).evaluate hash
/-- As Final.Provider.KeyedProved, in the proof's room. -/
def KeyedProved (commitments : Commitment × Commitment) (member : ClientRequest) (proof shared : rooms.KeyedProof) (evidence : List Bytes) : Prop :=
  ∃ scoreClass ∈ provider.score weights proof.1.1.1 member, let prompt := scoreClass :: member.prompt
    (rooms.keyedVerify commitments.1 prompt member.output proof).evaluate hash = true ∧ (rooms.keyedBitCheck.check commitments prompt member.output proof).evaluate hash = true ∧
    rooms.keyedBitCheck.shared proof = rooms.keyedBitCheck.shared shared ∧ ∃ reading ∈ keyedReadings hash commitments shared evidence (rooms.keyedBitCheck.slot proof), rooms.IsKeyedReading weights safeguard prompt member.output reading
/-- As Final.Provider.KeyedServedWithLinks‡, at the rooms that ran. Each proves all that are well formed in the room for which it stands. -/
def KeyedServedAsRun (view : ServiceView (keyedTurns rooms.Places)) : Prop :=
  ∃ first ∈ view.published.head?, let commitments := (view.commitment, first.safeguardCommitment)
  Final.Provider.Opens (setup := rooms.setup 0) safeguard weights hash commitments ∧ view.ServedWithin budget ∧
  (∀ turn places file own more, view.batches[turn]? = some (some places, some (.inl file), own :: more) → OnFiles ((view.linkBefore turn).getD view.published) file.2.1) ∧
  ∀ index places file packages, view.withoutLinks.batches[index]? = some (places, file, packages) → let proof := rooms.sealing.proofOf first places file.1; let shared := file.2.1
    ∃ evidence reports, (∀ part, (index, (), part) ∈ view.withoutLinks.parts → part = some (shared, evidence, reports)) ∧
      (∀ slot < (rooms.files places.1).schedules.slots, (keyedReadings hash commitments (proof shared) evidence slot).isSome) ∧
      ∀ member slot own, (member, slot, own) ∈ packages → if (rooms.setup (provider.standsFor places).1).WellFormed (0 :: member.prompt) member.output then
        ∃ client ∈ own, provider.KeyedProved safeguard weights hash commitments member (proof { shared with client }) (proof shared) evidence
      else own = none
end Provider

/-! ## Proofs -/

namespace Keyed.Proof
open Final.Keyed.Proof Rooms.Proof
variable (formed : rooms.Formed)
include formed
theorem honest (h mode) : rooms.sealing.Honest h (rooms.indexing.at (rooms.indexing.run.evaluate h) mode) mode := by
  have k := Final.Keyed.Proof.honest (formed mode.1).1 h (Final.Proof.facts (rooms.setup mode.1)).2.1.some mode.2
  have e : rooms.indexing.at (rooms.indexing.run.evaluate h) mode = ((rooms.setup mode.1).sealing.make (Final.Proof.facts _).2.1.some).evaluate h := by
    simp only [indexing, evaluate_mapM, List.getD_eq_getElem?_getD, List.getElem?_map]; erw [List.getElem?_eq_getElem (by simpa using mode.1.2), List.getElem_finRange]; rfl
  have one : (rooms.setup mode.1).tagged.randomString = rooms.tagged.randomString := Rooms.Proof.once rooms (·.pieces) mode.1
  rw [e]; exact ⟨k.1, ⟨one ▸ k.2.1, one ▸ k.2.2, by show given ≠ indexWord; decide, by rintro _ ⟨⟩; show guardWord ≠ indexWord; decide⟩, k.3, k.4, k.5⟩
section
variable (provider : rooms.Provider) {budget} (renews : provider.Renews budget) {s : rooms.Safeguard} {w : rooms.Weights} (routine : Routine provider.toStaff s w) (picks : provider.PicksBy routine)
include picks
omit formed in
theorem keeps [Lifetime] : let labels := Cards.Rooms.scores provider.troupe provider.firstClass w; ∀ m l, provider.limits.admits m l → let picked := provider.route s w m l
    (Limits.withLinks ⟨(adopting routine).troupe.Fits (w, s), 0, 0, 0⟩).admits picked (l.map (labels.tag picked)) ∧ picked.map provider.standsFor = m := fun
  | none, _, y => ⟨List.map_eq_nil_iff.2 y, rfl⟩
  | some m, l, y => by
    refine ⟨(congrArg ((adopting routine).troupe.Fits (w, s) (provider.pick w s m l) <| l.map ·) (tag_eq _ w _ (provider.pick w s m l).2)).mpr ?_, congrArg some (provider.picks w s m l y).1⟩
    have := fits_adopting routine (w, s); erw [if_pos rfl] at this
    exact (picks m l y).elim (fun e => e.symm ▸ Rooms.Proof.fits (adopting routine) w s m l y) (congrFun₂ this ..).mpr
end
end Keyed.Proof
end KL.Final.Rooms
