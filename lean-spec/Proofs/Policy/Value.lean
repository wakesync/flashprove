-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Earlier.PickedJudges

/-! Messages of a game with served requests and judges. -/

noncomputable section
open scoped Classical
namespace Statements

structure Announcement (j : ℕ) where
  served : Commitment × Commitment
  name : Fin j ↪ String
  judge : Fin j → Commitment × Commitment

inductive JointMessage (j : ℕ)
  | served (F : PickedVerifierDescription) (r : Submission)
      (π : F.iop.Proof) (b : SlotRequest)
  | judged (i : Fin j) (J : PickedJudge) (r : Submission)
      (π : J.iop.Proof) (b : SlotRequest)
  | published (i : Fin j) (J : PickedJudge) (proofStrings : ProofStrings)

structure JointReply where
  prompts : List (List Token) := []
  passed : Bool := false

structure JointExtractors where
  served : Extractors PickedVerifierDescription.iop
  judges : Extractors PickedJudge.iop

def JointMessage.IsTrue {j : ℕ}
    (A : Announcement j) (E : JointExtractors) (Q : Trace)
    (reply : JointReply) : JointMessage j → Prop
  | .served F r π b => ∀ x ∈ reply.prompts,
    ∃ w ∈ E.served.weights F A.served.1 Q,
      F.iop.ValidOutput w x r.output ∧
      (π.2.2.safeguardCommitment = A.served.2 →
        ∃ g ∈ E.served.safeguard F A.served.2 Q,
          reply.passed → b.slot = slotNumber π.2.2.slotString →
            b.bits = F.iop.bits π.1 w g x r.output)
  | .judged i J r π b => ∀ x ∈ reply.prompts,
    ∃ w ∈ E.judges.weights J (A.judge i).1 Q,
      π.2.2.safeguardCommitment = (A.judge i).2 →
        ∃ g ∈ E.judges.safeguard J (A.judge i).2 Q,
          reply.passed → b.slot = slotNumber π.2.2.slotString →
            J.judge.IsRight w g (request x r.output) b.bits
  | .published i J _ => reply.passed →
    (E.judges.weights J (A.judge i).1 Q).isSome ∧
      (E.judges.safeguard J (A.judge i).2 Q).isSome

end Statements
