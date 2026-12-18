-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalSides.lean: two sides that were held alone give the file that klv pair writes with hold=, so all statements on held files hold for them. -/
import KL.EntrySides
import KL.FinalEntry
namespace KL.Final
open KL.Klv KL.Hash FlashProve FlashProve.Compiler VerifiableInference
attribute [local irreducible] Entry.noteOf blake readKept readThin writeThin writeKept Entry.fits Entry.sideNote Kept.side Entry.sideIds in
/-- **One check of the model serves later keys.** The model's side was held on one kept file or base and the safeguard's on another. Their join on a third is the file that hold= gives there, unless digests of two sides collide. A side alone is no held file. -/
theorem joinedSides_isHeld {program build build₁ build₂ given given₁ given₂ log₁ log₂ file file₁ file₂ model safeguard} {commitment safeguardCommitment : Commitment} {shared : Shared} {links : Option ByteArray × Option ByteArray}
    (one : model ∈ Entry.holdSide false given₁ log₁ commitment build₁ program (blake false file₁) file₁ shared.weights links.1 shared.names)
    (two : safeguard ∈ Entry.holdSide true given₂ log₂ safeguardCommitment build₂ program (blake false file₂) file₂ shared.guardWeights links.2 shared.guardNames) (noCollision : Entry.SidesApart false file file₁ ∧ Entry.SidesApart true file file₂) :
    (∀ held ∈ Entry.joinSides given commitment safeguardCommitment build program (blake false file) file (blake false model) model (blake false safeguard) safeguard,
      ∀ log, held ∈ Entry.holding given log commitment safeguardCommitment shared links build (blake false file) file) ∧
    ∀ side ∈ [model, safeguard], ∀ given id id' build, Entry.held given id id' build (blake false side) side = none := by
  refine ⟨fun held joined log => ?_, List.forall_mem_cons.2 ⟨Entry.side_unheld one, List.forall_mem_singleton.2 (Entry.side_unheld two)⟩⟩
  have say {β} (l s) (x : Unit → β) : Act.say l s x = x () := by cases l <;> rfl
  have quiet (g t l) : Entry.holdSide g t l = Entry.holdSide g t log := by
    have r {α} : Act.rounds (α := α) l = Act.rounds log := by funext mk works tree out a; induction a <;> funext h i j <;> simp only [Act.rounds, Act.Held.check, *]
    have t (T) : Klv.tied T l = Klv.tied T log := by funext; simp only [Klv.tied, r]
    have o (T) : Klv.once T l = Klv.once T log := by funext; simp only [Klv.once, t]
    have h (k : Kept) : k.head g l = k.head g log := by funext; simp only [Kept.head, t, o]
    funext; unfold Entry.holdSide; simp only [h]
  exact Entry.joinSides_eq (quiet .. ▸ one) (quiet .. ▸ two) joined noCollision
end KL.Final
