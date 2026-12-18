-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalLater.lean: further final statements: the compiled protocol at fixed places, files picked after the string and no credit for work. -/
import KL.FinalMore
import KL.StringFamily
import KL.BareFamily
namespace KL.Final
open KL.Klv KL.Bridge KL.Ends FlashProve FlashProve.Compiler VerifiableInference Counted
open scoped ENNReal

/-! ## Fixed places, no links -/

noncomputable section
namespace PublicFiles
variable (files : PublicFiles) (places : files.Places)
def protocolAt : Protocol files.Weights files.Safeguard ℕ := files.protocols.at places
end PublicFiles
end
namespace Proof
variable (setup : Setup) (m : setup.Places)
theorem toReply {w outcome slot tail masks output} {Q : List Token → Prop} (h : ∀ prompt : List Token, prompt.tail = tail → setup.kernel.client m outcome slot masks prompt output → setup.kernel.claim m w.1 prompt output ∧ Q prompt)
    (prompt : List Token) (a : prompt.tail = tail) (c : setup.kernel.client m outcome slot masks prompt output) : setup.ValidOutput w prompt output := by
  refine (relation_iff setup w m ..).1 ⟨(h prompt a c).1, ?_⟩
  simp only [Guarded.client, System.input, decide_eq_true_eq] at c
  refine ⟨c.1, fun _ _ => ?_⟩
  cases e : setup.kernel.inputs m prompt output <;> simp_all [System.input]
theorem few (c p o f) : ((setup.protocolAt m).verify c p o f).asExperimentStep.QueryBound setup.kernel.calls :=
  FewAlg.queryBound (Q := Any) (FewAlg.bind (Guarded.spun_client setup.kernel.bareKinds id m (checked setup.accepted).1.passes ..) (fun _ _ => trivial) le_rfl)
end Proof

/-! ## The interactive oracle proof is sound -/

/-- Round by round, for outputs and for verdicts. With proofs of work credited a round errs by 2^-128, the string by stringError, and all files of one check by 23/2^124. -/
theorem iop_isSound (setup : Setup) : let at' := Iop.Family.at (T := setup.types) setup.iop; ∃ errors charge,
    Nonempty (Iop.Family.RoundByRound (T := setup.types) setup.iop (fun places => (at' places).replyGoal setup.ValidOutput) errors) ∧
    Nonempty (Iop.Family.RoundByRound (T := setup.types) setup.iop (fun places => (at' places).verdictGoal false setup.IsVerdict) errors) ∧
    Iop.Family.Regular (T := setup.types) setup.iop setup.fileLayout errors (1 / 2 ^ 128) stringError charge 1 ∧ charge .sample + ∑ kind, charge kind ≤ 23 / 2 ^ 124 := by
  obtain ⟨c, -⟩ := Proof.checked setup.accepted; let S := setup.kernel; obtain ⟨m⟩ := (Proof.facts setup).2.1
  have r := c.allRegular S.bareKinds id (Proof.apart _) m
  rw [show up (1 / 2 ^ 128) = 1 / 2 ^ 128 by simp [up], up_strung] at r
  refine ⟨_, _, c.allRounds S.bareKinds id fun m _ _ _ _ _ => Proof.toReply setup m, c.allRounds S.bareKinds id fun _ _ g _ _ _ h prompt _ a b v hv => ⟨g, rfl, (Proof.right_iff ..).1 ((h prompt a b).2 v hv)⟩, r, ?_⟩
  have := Pair.charged_le c.count.1 0 0 1 le_rfl (most := fun _ => 1) fun _ => le_rfl
  rw [chargedOnceError, FlashProve.Final.collisionAsForOneProof (by omega), Errors.compiledForMany, ENNReal.add_le_add_iff_right (by unfold collisionError; finiteness), show up perCheck = 23 / 2 ^ 124 by simp [up]] at this
  simpa using this
end KL.Final
