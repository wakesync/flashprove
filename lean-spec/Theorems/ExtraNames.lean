-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.DescriptionBoxes
import Statements.Code.Slots
import Proofs.Extra.Names
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements

/-! **The check of prompt and output and the check of safeguard bits combine by the batch digest.** Fix separated parameters before the hash function, under their published separators (`SeparatedParameters.published`). There are extractors of the IOP's secrets with which both commitments are binding (`BindsWith`, `fixedBindingError`), such that the following holds.
A submission consists of a proof (`HolographicProtocol.Proof`), a byte string as its stated batch digest, and either a request or a request by slot (`SlotRequest`). A committer makes at most $n$ hash queries, with query log $Q$. It returns digests $C$, $C'$ and an adaptive adversary (`AdaptiveAdversary`), which makes at most $n'$ queries and at most $k$ submissions.
The response to a submission says whether it _passes_.

- With a request, it passes if the batch has the stated batch digest (`HolographicProtocol.batchDigest`) under $C$ and the commitment to the safeguard in the proof, and the compiled verifier (`HolographicProtocol.verify`) accepts score, prompt and output under $C$.
- With a request by slot, it passes if, under $C$ and $C'$, the batch has the stated batch digest and the check without prompt and output accepts (`HolographicProtocol.checkWithoutMessages`).
With probability at most the soundness error for $k$ proofs at $n + n'$ queries (`soundnessErrorForMany`), two submissions with the same batch digest pass as follows. One has a proof $\pi$ and a permitted request $r$ (`SpecOnTensors.MeetsScore`). The other has a proof $\pi'$ and a request by slot $x$ at the client's slot of $\pi$ (`slotNumber`). At least one of the following fails.

- The request $r$ is well formed up to the length bound of the length variant of $\pi'$ (`SpecOnTensors.WellFormed`).
- Secrets are extracted from $C$, $C'$ and $Q$, and $r$ with the safeguard bits of $x$ is satisfied for their tensors (`tensorRelation`). -/
theorem checksJoinedByBatchDigest
    (pp : SeparatedParameters validityChecker.core translator.core) :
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
          {won | won} ≤ soundnessErrorForMany (n + n') k := by
  with_reducible_and_instances exact @Proved.checksJoinedByBatchDigest _ pp

end Statements
