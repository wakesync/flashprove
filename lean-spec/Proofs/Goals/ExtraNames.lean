-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The types of theorems, for their proofs. -/
import Statements.Code.FlashProveInterpreter
import Statements.Code.Slots
import Proofs.Earlier.Core
import Proofs.Earlier.Sites
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements

def Goal.checksJoinedByBatchDigest [KL.Final.Intake] : Prop :=
  ∀
    (pp : SeparatedParameters flashProveChecker flashProveTranslator),
    let I := pp.published.translated
    let P := I.iop
    ∃ E E', BindsWith P.commit E fixedBindingError ∧
      BindsWith P.commitSafeguard E' fixedBindingError ∧
      let Message := P.Proof × Bytes × (ProofRequest ⊕ SlotRequest)
      ∀ (n n' k : ℕ) (committer : Bounded n ((Commitment × Commitment) ×
          {a : AdaptiveAdversary Message Bool // a.Bound n' k})),
        Prob (do
            let (((C, C'), adversary), Q) ← committer.val.withTrace
            let run ← adversary.val.run fun
              | (π, name, .inl r) => do
                let found ← P.batchDigest (C, π.strings.safeguardCommitment) π
                pure (found = some name &&
                  (← P.verify C (r.score :: r.prompt) r.output π))
              | (π, name, .inr x) => do
                let found ← P.batchDigest (C, C') π
                pure (found = some name &&
                  (← decides (P.checkWithoutMessages C C' x π)))
            pure (∃ name π r π' x, pp.onTensors.Permits r ∧
              ((π, name, .inl r), true) ∈ run ∧
              ((π', name, .inr x), true) ∈ run ∧
              x.slot = slotNumber π.strings.slotString ∧
              ¬ (pp.onTensors.WellFormed r
                  (pp.shapes.longest (P.indexOf π'.layout)) ∧
                ∃ w ∈ E C Q, ∃ g ∈ E' C' Q, tensorRelation.Holds pp.onTensors
                  (I.weights w) (I.safeguard g) { r with bits := x.bits })))
          {won | won} ≤ soundnessErrorForMany (n + n') k

end Statements
