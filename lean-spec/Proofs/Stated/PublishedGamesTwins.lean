-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The types of theorems of Theorems/PublishedGamesTwins.lean as the page states them, for the proofs in Proofs/Family. -/
import Statements.Code.TwinsBoxes
import Proofs.Earlier.Page.PublishedGamesTwins
import Proofs.Earlier.Twins
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements

def Stated.publishedSameWeightsArgumentsAreKnowledgeSound : Prop :=
    ∃ (extractors : PublishedExtractors)
      (X : PublishedSameWeights → Commitment → Trace →
        Option KL.Eval.LanguageModel),
      extractors.Interoperable ∧ ∀ files,
      (publishedProtocols files).AreKnowledgeSound extractors ∧
      (∀ name, let T := sameWeightsProtocols files name
        let served := name.claim.served
        T.KnowledgeSound (extractors.model served) (X name)
          (knowledgeErrorForMany 1) ∧
        T.KnowledgeSoundForRequests
          ((publishedProtocols files).protocol served).iop served.claim.spec
          (X name) (extractors.constraints served)
          knowledgeErrorUnderReference ∧
        T.batchArgument.constraints.Binding T.batchArgument.index
          KeySet.constraintsKey (ignoringHeader (X name)) knowledgeError ∧
        StableExtractor (X name) stabilityError) ∧
      ∀ name name', name.claim.reference = name'.claim.reference →
        name.claim.served.claim.definition.proves =
          name'.claim.served.claim.definition.proves →
        X name = X name'

def Stated.publishedSameWeightsArgumentsAreCompleteAndZeroKnowledge : Prop :=
  ∀
    (files : AuxiliaryFiles)
    (name : PublishedSameWeights),
    let T := sameWeightsProtocols files name
    let served := name.claim.served
    served ∉ Published.restricted →
    ((∀ x ∈ T.domain, T.model x.weights = T.reference x.safeguard) ∧
      (let S := ((publishedProtocols files).protocol served).iop.weights
      ∀ x, x ∈ T.domain ↔ ∃ w ρ ρ' ρ'', ∀ string,
        T.iop.weights.encode string x.weights ρ' = S.encode string w ρ ∧
        T.iop.safeguard.encode string x.safeguard ρ'' = S.encode string w ρ) ∧
      T.argumentProvers.Nonempty ∧ ∀ w, ∃ x ∈ T.domain, T.model x.weights =
        ((publishedProtocols files).protocol served).model w) ∧
    (T.batchArgument.index.toRandomized.QueryBound (2 ^ 54) ∧
      ∀ prover ∈ T.argumentProvers,
        prover.QueryBound (2 ^ 55) ∧ (∀ k, prover.Complete ⟨0, k⟩) ∧
        ∀ w m, prover.InDomain w m → ∀ hash key C π state,
          ((C, π), state) ∈ ((prover.commitModel key w).run hash).support →
          let A := ((publishedProtocols files).protocol served).batchArgument
          ∃ o,
            (A.model.opens key C (prover.model w) o).evaluate hash = true) ∧
    (∀ prover ∈ T.argumentProvers, ∀ hash,
      ∀ keys ∈ T.iop.generateKeys.evaluate hash,
      ∀ batches t k (session : (prover.stateful ⟨0, batches⟩).Session t k),
      ∀ view ∈ ((session.real keys).run hash).support,
      ∀ C head π M head' π', view.key = (((C, head), π), (M, head'), π') →
      ∀ p slot r copy copy' batch slotString opening,
        (some (p, [(slot, r)]),
          .inr ((copy, copy', batch), [(slotString, opening)])) ∈ view.proofs →
        (T.accepts C M (p, r,
          ⟨⟨head.append π, copy, none, keys.commitKeys.weights⟩,
            ⟨head'.append π', copy', none, {}⟩, M, batch, slotString⟩,
          opening)).evaluate hash = true) ∧
    1 ≤ name.claim.proofs ∧ ∃ simulator, ∀ prover ∈ T.argumentProvers,
      (prover.stateful ⟨0, name.claim.proofs⟩).IsZeroKnowledge
        T.batchArgument.index simulator name.claim.proofs
        (upTo64 (1 / 2 ^ 146))

end Statements
