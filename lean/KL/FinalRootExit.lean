-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalRootExit.lean: what the exit codes of klo mean for a twin. -/
import KL.FinalRootMore
import KL.FinalName
import KL.BondMain
namespace KL.Final
open KL.Klv KL.Main KL.Hash KL.Bond KL.Cards FlashProve FlashProve.Compiler VerifiableInference
open Quick.Run (L)
variable (setup : Setup) (twinPin : ByteArray) (twinTexts : Sources) (certificates : Run.Proofs) (told own : Commitment) (files : Rooted.Files)
/-- The pinned texts give a root without an index, the twin's check passes under BLAKE2b, and the code is 0 just if the root names the frame of the weights. -/
def TwinPassed (code : UInt32) : Prop := ∃ root : Bond.Root, (L (pinOf twinTexts) = L twinPin ∧ papers twinTexts = .ok (root.papers, true) ∧ root = rootOf root.papers (laidOf twinTexts).1 certificates ∧ root.papers.index = {}) ∧
  TakesRoot setup root ∧ (twinTo setup root told own (files.given false told own)).evaluate blake2b ∧ (code = 0 ↔ ¬root.alone)
/-- **Exit codes 0 and 2 of klo**, on the texts and behind one's own keep, at the setup of the plan's pin. The note of a kept file tells the setup's ending. -/
theorem twinExits {pin texts statement tokens} (read : setup.Read pin texts statement tokens) (log) : let Means code := code ≠ 1 → TwinPassed setup twinPin twinTexts certificates told own files code
    (let answer := check false log statement tokens certificates told own files pin twinPin texts twinTexts; Means (exit answer.1 (answer.2 = ""))) ∧
    ∀ head, ∀ kept ∈ keepTold statement tokens certificates pin twinPin texts twinTexts head, let note := Entry.noteOf kept
      Means (exit (onKept false log told own files (blake false kept) kept) (note.endsWith ". ")) ∧ farNoted note = setup.ending := by
  intro Means
  have k {named : Bool} (same : ∀ B, papers twinTexts = .ok (B, true) → (named ↔ ¬(rootOf B (laidOf twinTexts).1 certificates).alone)) : Means (exit (check false log statement tokens certificates told own files pin twinPin texts twinTexts).1 named) := fun yes => by
    obtain e | ⟨p, B, d, e, _, -, -, -, h⟩ := check_eq false log statement tokens certificates told own files pin twinPin texts twinTexts setup read
    · rw [e] at yes; exact absurd rfl yes
    rw [e] at yes ⊢; dsimp only at yes ⊢
    have y : (twinTo setup _ told own (files.given false told own)).evaluate blake2b = true := by_contra fun n => yes (by rw [twinTo] at n; rw [Bool.eq_false_iff.2 n]; rfl)
    refine ⟨rootOf B _ certificates, ⟨p, d, rfl, (of_decide_eq_true (Bool.and_eq_true_iff.1 h).2).2.2.2 rfl⟩, (twin_atTheProgram ..).2 _ _ y, y, ?_⟩
    rw [← same B d, show DeterministicOracleAlgorithm.evaluate _ (compares ..) = true from y]; cases named <;> decide
  refine ⟨?_, fun head kept m => ?_⟩
  · obtain e | ⟨-, B, d, e, -⟩ := check_eq false log statement tokens certificates told own files pin twinPin texts twinTexts setup read
    · exact fun yes => absurd (by rw [e]; rfl) yes
    exact k fun _ d' => by cases d.symm.trans d'; rw [e, decide_eq_true_iff]; exact limit_eq ..
  obtain ⟨keeps, B, d, far, named, -⟩ := keepTold_eq _ _ _ _ _ _ _ m
  exact ⟨onKept_eq _ _ _ _ _ _ _ _ _ _ _ _ keeps ▸ k fun _ d' => by cases d.symm.trans d'; simp [named], far.trans (ending_onTexts read)⟩
end KL.Final
