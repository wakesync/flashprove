-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.FlashProveInterpreter
import Proofs.Compiler.Requests
import Proofs.Earlier.Core
import Proofs.Earlier.Sites
import Proofs.Steps.SoundSteps

/-! The check of a slot is the client's check with one string of evidence. -/

noncomputable section
open scoped Classical
namespace Proofs.Core
open Statements Proofs.Steps
variable {P : HolographicProtocol} {h : Hash}

/-- The older form of a request. -/
abbrev older (r : ProofRequest) : RequestWithVerdict := ⟨r.prompt, r.output, some r.bits⟩
/-- The older form of a proof. -/
abbrev olderProof (π : RequestProof) : ProofWithEvidence := ⟨π.copy, π.copy', π.batch, π.slotString, [π.opening]⟩

/-- The verifier of a request is the older one at the request's score, with the bits as verdict. -/
theorem verifyRequest_iff {p key cm cm' r π} : (P.verifyRequest p key cm cm' r π).evaluate h = true ↔ P.Allows p (r.score :: r.prompt) ∧
    (P.verifyWithVerdict p r.score key cm cm' (older r) (olderProof π)).evaluate h = true := by
  simp only [HolographicProtocol.verifyRequest, HolographicProtocol.verifyWithVerdict, decides_iff, Check.at_bind, Check.at_liftM, Check.at_monadLift, Option.bind_some]
  rcases Check.at _ (checkCopy _ _ _ _ π.copy) with _ | x; · simp
  simp only [Option.bind_some]
  rcases Check.at _ (checkCopy _ _ _ _ π.copy') with _ | y; · simp
  simp only [Option.bind_some]
  rcases Check.at _ (P.checkBatchString ..) with _ | z; · simp
  simp only [Option.bind_some, Statements.checkSlot_iff, Statements.readOpening_iff]
  rcases Check.at _ (P.checkSlotString ..) with _ | u; · simp
  simp only [Option.bind_some, Option.isSome_some, if_true, Check.at_bind, Check.at_guard]
  rcases Check.at _ (P.checkOpenings _ _ _ _ _ false) with _ | w <;> simp

/-- All checks in one are the compiled verifier with the bit check's reading of the opening. -/
theorem checkAll_reads {C C' r} {π : P.Proof} {opening} : (decides (P.checkAll C C' r π opening)).evaluate h = true ↔
    P.Allows π.1 (r.score :: r.prompt) ∧ π.2.2.safeguardCommitment = C' ∧ (P.verify C (r.score :: r.prompt) r.output π).evaluate h = true ∧
      (P.readOpenings (C, C') π [opening] false).evaluate h (slotNumber π.2.2.slotString) = some r.bits := by
  rw [Statements.checkAll_iff, Statements.checkWithoutTexts_iff]

/-- All checks in one are the steps in a row. -/
theorem checkAll_steps {C p key r} {files : ProofStrings} {opening} :
    let C' := files.safeguardCommitment
    let Pass {Secret} (S : Encoding Secret) ofSafeguard C (own : SecretStrings) : Prop :=
      let accepts linking string := (S.verify ofSafeguard linking P.drawString own.key (S.split C string).1 (S.split C string).2).evaluate h
      (S.keyPasses own.key).evaluate h ∧ accepts false own.commitString ∧ ∀ link ∈ own.link, accepts true link
    let current {Secret} (S : Encoding Secret) C (own : SecretStrings) := (S.split C (own.link.getD own.commitString)).1
    (decides (P.checkAll C C' r (p, key, files) opening)).evaluate h = true ↔
      (P.keyPasses p key).evaluate h ∧ Pass P.weights false C files.weights ∧ Pass P.safeguard true C' files.safeguard ∧
      (P.verifyRequest p key (current P.weights C files.weights) (current P.safeguard C' files.safeguard) r
        ⟨files.weights.copy, files.safeguard.copy, files.batch, files.slotString, opening⟩).evaluate h := by
  intro C' Pass current
  rw [checkAll_reads, verifyRequest_iff, and_iff_right rfl, and_left_comm (b := P.Allows _ _), and_left_comm (b := P.Allows _ _), and_left_comm (b := P.Allows _ _)]
  refine and_congr_right' (Iff.trans ?_ (Proofs.Steps.verifierInSteps P h C p key r.score (older r) files [opening]))
  exact and_congr_right fun _ => ⟨fun e v mv => Option.some.inj mv ▸ e, fun k => k _ rfl⟩

end Proofs.Core
