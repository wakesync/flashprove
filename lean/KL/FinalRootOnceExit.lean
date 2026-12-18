-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalRootOnceExit.lean: what the exit codes of klo mean for a twin, under the seal of the index of the weights' one-time program. After KL/FinalRootExit. -/
import KL.FinalRootExit
import KL.FinalOnceAnyRoots
import KL.FinalOnceEntry
import KL.BondOnceMain
namespace KL.Final.Once
open KL.Klv KL.Main KL.Hash KL.Bond KL.Cards KL.Paths FlashProve FlashProve.Compiler VerifiableInference
open Quick.Run (L)
variable (setup : Setup) (twinPin : ByteArray) (twinTexts : Sources) (certificates : Run.Proofs) (told own : Commitment) (files : Rooted.Files) (stamp : ByteArray)
/-- As TwinPassed, for a root whose stack has no index, with the weights' one-time file under the key of the stamp: its first 64 bytes are the tag, the others the seal. The root's texts passed klo's tests beside the plan's. -/
def TwinPassed (code : UInt32) : Prop := ∃ root : Bond.Root, (L (pinOf twinTexts) = L twinPin ∧ papers twinTexts = .ok (root.papers, true) ∧ root = rootOf root.papers (laidOf twinTexts).1 certificates ∧ root.papers.index = {} ∧ root.papers.guard.part.near = none ∧ Bridge.onceTied root.papers.guard ∧
    ∃ pin texts statement tokens, setup.Read pin texts statement tokens ∧ ∃ said ∈ Bond.statement statement tokens setup.schedules setup.layout,
      Speaks false root said ∧ Listed.listed (root.on setup.schedules false) root.proofs ∧ hashed false twinTexts setup.schedules root) ∧
  TakesRoot setup root ∧ (∃ tag : Tag, (setup.kernel.hasIndex false → tag.1 = (L stamp).take 64) ∧ (comparesOnce setup (some root) false told own (files.given false told own, tag, (L stamp).drop 64)).evaluate blake2b) ∧ (code = 0 ↔ ¬root.alone)
attribute [local irreducible] readKept writeKept Entry.noteOf blake in
/-- **Exit codes 0 and 2 of klo**, behind one's own keep and seal, in one call or in three (without an index the stamp is empty, and keep seals), at the setup of the plan's pin. The note of the sealed file tells the setup's ending. -/
theorem twinExits {pin texts statement tokens} (read : setup.Read pin texts statement tokens) (log head) : 
    let Means out := (let note := Entry.noteOf out; let code := exit (onKept false log told own files (blake false out) out) (note.endsWith ". ")
      (code ≠ 1 → TwinPassed setup twinPin twinTexts certificates told own files stamp code) ∧ farNoted note = setup.ending)
    (∀ kept ∈ keepTold statement tokens certificates pin twinPin texts twinTexts head, ∀ out ∈ Bond.sealing (blake false kept) kept stamp, Means out) ∧
    ∀ out ∈ keptSealed statement tokens certificates pin twinPin texts twinTexts head stamp, Means out := by
  intro Means
  suffices k : _ from ⟨k, fun _ m => let ⟨_, a, b⟩ := Option.bind_eq_some_iff.1 m; k _ a _ b⟩
  intro kept m out seals
  obtain ⟨keeps, B, d, far, named, tied, -⟩ := keepTold_eq _ _ _ _ _ _ _ m
  obtain ⟨_, -, -, _, -, -, -, note⟩ := sealing_some seals
  refine ⟨fun yes => ?_, note ▸ far.trans (ending_onTexts read)⟩
  unfold Bond.keep at keeps
  obtain e | ⟨-, p, T, B', b, d', q, stated, ⟨speaks, listed, h⟩, e⟩ := onTexts_eq false statement tokens certificates pin twinPin texts twinTexts none _ <;> rw [e] at keeps; · cases keeps
  cases d.symm.trans d'; cases read.read.1.symm.trans b; rw [read.read.2] at keeps stated
  simp only [keepOn, Option.bind_eq_some_iff, keptOf_thin, Option.ite_none_right_eq_some, Option.some.injEq] at keeps
  obtain ⟨K, ahead, r, rfl⟩ := keeps
  obtain ⟨tag, tagged, same⟩ := onSealed_eq ahead r seals setup.kernel.bareKinds id log told own files
  rw [same, note, named] at yes ⊢
  generalize y : DeterministicOracleAlgorithm.evaluate _ _ = said at yes ⊢
  cases said; · exact absurd rfl yes
  exact ⟨rootOf B _ certificates, ⟨p, d, rfl, (of_decide_eq_true (Bool.and_eq_true_iff.1 h).2).2.2.2 rfl, sealing_bare r seals, tied, _, _, _, _, read, q, stated, speaks, listed, h⟩, Option.isSome_of_mem ahead, ⟨tag, tagged, y⟩, by cases Root.alone _ <;> decide⟩
omit setup twinPin twinTexts certificates told own files stamp
/-- **What klo passed is among the files that a prover may pick under a root**, and passes that game's check. -/
theorem TwinPassed.picked {setup : Setup} {twinPin twinTexts certificates told own files stamp code} (passed : TwinPassed setup twinPin twinTexts certificates told own files stamp code) (formed : setup.FormedOnce) :
    ∃ bond : BondedOnce false, bond.1.plan.files = setup.toPublicFiles ∧ papers twinTexts = .ok (bond.1.root.papers, true) ∧ bond.1.half = bond.1.root.half false ∧ (code = 0 ↔ ¬bond.1.root.alone) ∧
      ∃ tag : Tag, (setup.kernel.hasIndex false → tag.1 = (L stamp).take 64) ∧ (comparesAnyOnce false told own (some (bond, files.given false told own, tag, (L stamp).drop 64))).evaluate blake2b = true := by
  obtain ⟨root, ⟨-, d, -, x, y, -, _, _, _, _, read, taken⟩, takes, ⟨tag, named, yes⟩, exit⟩ := passed
  obtain ⟨bond, a, rfl, b, c⟩ := anyBond_atTheProgram setup read false root d taken nofun (Final.Proof.twinFormed formed takes ⟨y, by rw [x]⟩) yes
  exact ⟨bond, a, d, b, exit, tag, named, c⟩
end KL.Final.Once
