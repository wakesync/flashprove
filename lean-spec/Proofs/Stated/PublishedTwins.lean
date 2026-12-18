-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The types of theorems of Theorems/PublishedTwins.lean as the page states them, for the proofs in Proofs/Family. -/
import Proofs.Earlier.Page.BatchCompiler
import Statements.Code.TwinsBoxes
import Proofs.Earlier.Twins
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements

def Stated.publishedSameWeightsProofsAreSound : Prop :=
    ∃ (E : Published → Commitment → Trace → Option KL.Eval.LanguageModel)
      (E' : Published → Commitment → Trace → Option KL.Eval.ConstraintSet)
      (X : PublishedSameWeights → Commitment → Trace →
        Option KL.Eval.LanguageModel), ∀ files,
      (publishedProtocols files).AreBindingAndSound E E' ∧
      (∀ name, let T := sameWeightsProtocols files name
        let E := E name.claim.served
        RarelyFooledRepeatedly (fun (C, M) => T.accepts C M)
          (fun (C, M) Q _ accepted => accepted ∧
            ¬ ∃ N ∈ X name M Q, N ∈ E C Q)
          (errorForManyCommitments 1) ∧
        (let served := name.claim.served
        let P := ((publishedProtocols files).protocol served).iop
        let (s, ε) := (served.claim.spec, errorForManyCommitments 1)
        RarelyFooledRepeatedly
          (fun ((M, C, C'), π)
              ((r, proof, opening) : ProofRequest × P.Proof × Bytes) => do
            pure ((← T.accepts C M π) &&
              (← decides (P.checkAll C C' r proof opening))))
          (fun ((M, _, C'), _) Q (r, _) accepted => accepted ∧
            ¬ ∃ N ∈ X name M Q, ∃ B ∈ E' served C' Q,
              ∃ x, encode s x = r ∧ classRelation.Holds s N B x)
          fun n k => ε n k + ε n 1) ∧
        (let extractor : T.batchArgument.Extractor :=
          ⟨fun (C, _) => E C, fun (M, _) => X name M⟩
        extractor.RarelyFooled soundnessErrorForOne
          (fun keys _ M (N, opening) =>
            T.batchArgument.constraints.opens keys.constraintsKey M N opening)
          fun _ extracted (N, _) => extracted ≠ some N) ∧
        IsStable (X name) fixedBindingError) ∧
      ∀ name name', name.claim.reference = name'.claim.reference →
        name.claim.served.claim.definition.proves =
          name'.claim.served.claim.definition.proves →
        X name = X name'

def Stated.publishedSameWeightsProofsAreCompleteAndHide : Prop :=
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
      T.batchProviders.Nonempty ∧ ∀ w, ∃ x ∈ T.domain, T.model x.weights =
        ((publishedProtocols files).protocol served).model w) ∧
    (T.batchArgument.index.toRandomized.QueryBound (2 ^ 54) ∧
      ∀ provider ∈ T.batchProviders,
        provider.QueryBound (2 ^ 55) ∧ (∀ k, provider.Complete ⟨0, k⟩) ∧
        ∀ w m, provider.Holds w m → ∀ hash key C π state,
          ((C, π), state) ∈ ((provider.commitModel key w).run hash).support →
          let A := ((publishedProtocols files).protocol served).batchArgument
          ∃ o,
            (A.model.opens key C (provider.model w) o).evaluate hash = true) ∧
    (∀ provider ∈ T.batchProviders, ∀ hash,
      ∀ keys ∈ T.iop.generateKeys.evaluate hash,
      ∀ batches n k (session : (provider.stateful ⟨0, batches⟩).Session n k),
      ∀ view ∈ ((session.real keys).run hash).support,
      ∀ C head π M head' π', view.key = (((C, head), π), (M, head'), π') →
      ∀ p slot r copy copy' batch slotString opening,
        (some (p, [(slot, r)]), .inr ((copy, copy', batch), [(slotString, opening)]))
          ∈ view.proofs →
        (T.accepts C M (p, r,
          ⟨⟨head.append π, copy, none, keys.commitKeys.weights⟩,
            ⟨head'.append π', copy', none, {}⟩, M, batch, slotString⟩,
          opening)).evaluate hash = true) ∧
    1 ≤ name.claim.proofs ∧ ∃ simulator, ∀ provider ∈ T.batchProviders,
      (provider.stateful ⟨0, name.claim.proofs⟩).Hides T.batchArgument.index
        simulator name.claim.proofs
        fun n _ => if n ≤ 2 ^ 64 then 1 / 2 ^ 146 else 1

def Stated.publishedSameWeightsVerifiersAreTheVerifiers : Prop :=
  ∀
    (files : AuxiliaryFiles)
    (name : PublishedSameWeights),
    let T := sameWeightsProtocols files name
    let P := (publishedProtocols files).protocol name.claim.served
    (∃ p, (∀ q, q = p) ∧
      (T.iop.indices = [] ∧ T.iop.safeguard.index = none) ∧
      ∀ logging C M r strings opening,
        sameWeightsVerifier files name logging C M r strings opening =
          (T.accepts C M (p, r, strings, opening)).evaluate blake2bHash) ∧
    (T.iop.weights.index = P.iop.weights.index ∧ ∀ hash key C,
      (∀ π, (T.batchArgument.model.verify key C π).evaluate hash =
        (P.batchArgument.model.verify key C π).evaluate hash) ∧
      ∀ N o, (P.batchArgument.model.opens key C N o).evaluate hash = true →
        ∃ o', (T.batchArgument.model.opens key C N o').evaluate hash = true) ∧
    ∀ C M r proof opening,
      (T.iop.checkAll C M r proof opening).run.toRandomized.QueryBound
        (2 ^ 49)

end Statements
