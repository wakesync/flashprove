-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Written by a script: the types of the theorems of Theorems/Surface/Twins.lean. -/
import Statements.Surface.Code.TwinsBoxes
import Statements.Surface.Refined

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements.Surface

def New.publishedSameWeightsArgumentsAreKnowledgeSound : Prop :=
    ∃ (X : PublishedExtractors) (E₀ : ProtocolName → Commitment → Trace →
        Option KL.Eval.LanguageModel),
      (∀ files, let S := publishedProtocols files
      (X.AreInteroperable S ∧
        S.AreKnowledgeSoundForMany X knowledgeErrorForMany ∧
        ∀ name, (S name).IsRefinedKnowledgeSound (X.model name)
          (X.constraints name)) ∧
      (∀ name, let T := sameWeightsProtocols files name
        let P := S name
        T.IsKnowledgeSound (X.model name) (E₀ name)
          (knowledgeErrorForMany 1) ∧
        T.IsKnowledgeSoundForRequests P.iop P.spec (E₀ name)
          (X.constraints name) knowledgeErrorUnderReference ∧
        T.argument.constraints.IsBinding T.argument.index
          KeySet.constraintsKey (ignoringHeader (E₀ name)) knowledgeError ∧
        StableExtractor (E₀ name) stabilityError) ∧
      ∀ (j : ℕ) (name : Fin j → ProtocolName),
        let iop i := (S (name i)).iop
        let spec i := (S (name i)).spec
        let ε tC tP k := 2 * j * knowledgeErrorForMany 1 tC tP k
        ExplicitSameWeights.IsKnowledgeSoundForLateCommitments
          (sameWeightsProtocols files ∘ name) iop spec (E₀ ∘ name)
          (X.constraints ∘ name) ε) ∧
      let variant (name : ProtocolName) :=
        (publishedClasses name.claim.className).definition.proves
      ∀ name name' : ProtocolName, name.Shares name' .weights →
        variant name = variant name' → E₀ name = E₀ name'

def New.publishedSameWeightsArgumentsAreCompleteAndZeroKnowledge : Prop :=
  ∀ (files : AuxiliaryFiles) (name : ProtocolName),
    let T := sameWeightsProtocols files name
    let P := publishedProtocols files name
    ¬ name.IsRestricted →
    ((∀ x ∈ T.domain, T.model x.weights = T.reference x.safeguard) ∧
      (let S := P.iop.weights
      ∀ x, x ∈ T.domain ↔ ∃ w ρ ρ' ρ'', ∀ string,
        T.iop.weights.encode string x.weights ρ' = S.encode string w ρ ∧
        T.iop.safeguard.encode string x.safeguard ρ'' = S.encode string w ρ) ∧
      T.provers.Nonempty ∧
      ∀ w, ∃ x ∈ T.domain, T.model x.weights = P.model w) ∧
    (T.argument.index.toRandomized.QueryBound (2 ^ 54) ∧
      ∀ H ∈ T.provers, let prover := T.argumentProver H
        prover.QueryBound (2 ^ 55) ∧
        (∀ batches, prover.IsComplete { batches, links := 0 }) ∧
        (∀ w m, prover.InDomain w m → ∀ hash key C π state,
          ((C, π), state) ∈ ((prover.commitModel key w).run hash).support →
          ∃ o, (P.argument.model.opens key C (prover.model w) o).evaluate
            hash = true) ∧
        ∀ hash batches secrets C head π C₀ head' π' steps,
          let keys := T.iop.generateKeys.evaluate hash
          ((((C, head), π), (C₀, head'), π'), steps) ∈ (prover.stateful
            { batches, links := 0 }).possibleRuns hash keys secrets →
          ∀ p slot r copy copy' batch part,
            (.prove p [(slot, r)],
              .inr ((copy, copy', batch), [part])) ∈ steps →
            (T.accepts C C₀ ⟨p, r,
              ⟨⟨head.append π, copy, none, keys.modelKey⟩,
                ⟨head'.append π', copy', none, {}⟩, batch⟩,
              part⟩).evaluate hash = true) ∧
    let proofs := name.claim.bound.links + 1
    ∃ simulator, ∀ H ∈ T.provers,
      ((T.argumentProver H).stateful
        { batches := proofs, links := 0 }).IsZeroKnowledge T.argument.index
        simulator (errorUpTo proofs (1 / 2 ^ 146))

def New.publishedSameWeightsVerifiersAreTheVerifiers : Prop :=
  ∀ (files : AuxiliaryFiles) (name : ProtocolName),
    let T := sameWeightsProtocols files name
    let P := publishedProtocols files name
    (∃ p, (∀ q, q = p) ∧
      (T.iop.indices = [] ∧ T.iop.safeguard.index = none) ∧
      ∀ C C₀ r shared part,
        sameWeightsVerifier files name C C₀ r shared part =
          (T.accepts C C₀ ⟨p, r, shared, part⟩).evaluate blake2bHash) ∧
    (T.iop.weights.index = P.iop.weights.index ∧ ∀ hash key C,
      (∀ π, (T.argument.model.verify key C π).evaluate hash =
        (P.argument.model.verify key C π).evaluate hash) ∧
      ∀ M o, (P.argument.model.opens key C M o).evaluate hash = true →
        ∃ o', (T.argument.model.opens key C M o').evaluate hash = true) ∧
    ∀ C C₀ r proof part,
      (T.iop.checkAll C C₀ r proof part).run.toRandomized.QueryBound
        (2 ^ 49)

end Statements.Surface
