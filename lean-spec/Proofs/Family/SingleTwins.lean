-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.TwinsBoxes
import Proofs.Earlier.Twins

/-! Theorems on same-weights protocols, for arguments that prove one request. -/

noncomputable section
open scoped ENNReal Classical
namespace Statements

def Earlier.publishedSameWeightsVerifiersAreTheVerifiers : Prop :=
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
      (∀ π, (T.argument.model.verify key C π).evaluate hash =
        (P.argument.model.verify key C π).evaluate hash) ∧
      ∀ N o, (P.argument.model.opens key C N o).evaluate hash = true →
        ∃ o', (T.argument.model.opens key C N o').evaluate hash = true) ∧
    ∀ C M r proof opening,
      (T.iop.checkAll C M r proof opening).run.toRandomized.QueryBound
        (2 ^ 49)

def Earlier.publishedSameWeightsProofsAreCompleteAndHide : Prop :=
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
      T.providers.Nonempty ∧ ∀ w, ∃ x ∈ T.domain, T.model x.weights =
        ((publishedProtocols files).protocol served).model w) ∧
    (T.argument.index.toRandomized.QueryBound (2 ^ 54) ∧
      ∀ provider ∈ T.providers,
        provider.QueryBound (2 ^ 55) ∧ provider.Complete ∧
        ∀ w m, provider.Holds w m → ∀ hash key C π state,
          ((C, π), state) ∈ ((provider.commitModel key w).run hash).support →
          let A := ((publishedProtocols files).protocol served).argument
          ∃ o,
            (A.model.opens key C (provider.model w) o).evaluate hash = true) ∧
    (∀ provider ∈ T.providers, ∀ hash,
      ∀ keys ∈ T.iop.generateKeys.evaluate hash,
      ∀ n k (session : provider.stateful.Session n k),
      ∀ view ∈ ((session.real keys).run hash).support,
      ∀ C head π M head' π', view.key = (((C, head), π), (M, head'), π') →
      ∀ p r (x : RequestProof), ((p, r), x) ∈ view.proofs →
        (T.accepts C M (p, r,
          ⟨⟨head.append π, x.copy, none, keys.commitKeys.weights⟩,
            ⟨head'.append π', x.copy', none, {}⟩, M, x.batch, x.slotString⟩,
          x.opening)).evaluate hash = true) ∧
    1 ≤ name.claim.proofs ∧ ∃ simulator, ∀ provider ∈ T.providers,
      provider.stateful.Hides T.argument.index simulator name.claim.proofs
        fun n _ => if n ≤ 2 ^ 64 then 1 / 2 ^ 146 else 1

end Statements
