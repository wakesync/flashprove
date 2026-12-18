-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.TwinsBoxes
import Proofs.Earlier.Page.PublishedGamesTwins
import Proofs.Family.Expand
import Proofs.Family.PublishedGamesTwins
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements

/-! **Same-weights proofs tie the committed model to the reference commitment.** There are extractors $\mathcal E_\nu, \mathcal E'_\nu$ for the published protocols (`PublishedExtractors`), and for each published same-weights protocol $\Xi$ (`PublishedSameWeights`) an extractor $\mathcal X_\Xi$, which maps a commitment and a trace to a model or $\bot$. The first are interoperable (`PublishedExtractors.Interoperable`), and the following holds for all auxiliary files (`AuxiliaryFiles`).
The published protocols are binding and knowledge sound with $\mathcal E_\nu, \mathcal E'_\nu$ (`PublishedProtocols.AreKnowledgeSound`).
Let $\Xi$ ("The published same-weights protocols" of STATEMENTS.html) serve $P$, named $\nu$. The proofs of $\Xi$ are knowledge sound (`ExplicitSameWeights.KnowledgeSound`) with $\mathcal E_\nu$, $\mathcal X_\Xi$ and the knowledge error for many proofs at $l = 1$ (`knowledgeErrorForMany`).
Requests of the IOP of $P$, with its model class, are knowledge sound under a reference commitment for $\Xi$ (`ExplicitSameWeights.KnowledgeSoundForRequests`) with $\mathcal X_\Xi$, $\mathcal E'_\nu$ and the error $\varepsilon_0$ (`knowledgeErrorUnderReference`).
In the argument of $\Xi$ (`ExplicitSameWeights.batchArgument`), the commitment scheme for reference weights is binding (`CommitmentScheme.Binding`) under the indexer of this argument and the commit key $\mathsf{ck}'$ for reference weights in its keys, with $\mathcal X_\Xi$, which ignores headers (`ignoringHeader`), and the knowledge error for one proof (`knowledgeError`).
Each $\mathcal X_\Xi$ is stable (`StableExtractor`) with the stability error (`bindingError`).
$\mathcal X_\Xi = \mathcal X_{\Xi'}$ if $\Xi$ and $\Xi'$ have the same reference number, and the class definitions of their served protocols name the same model variant, or both name none (`KL.Dsl.Model`). -/
theorem publishedSameWeightsArgumentsAreKnowledgeSound :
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
        X name = X name' := by
  with_reducible_and_instances exact @Bridged.publishedSameWeightsArgumentsAreKnowledgeSound

/-! **Same-weights proofs are complete and zero knowledge.** Let $\Xi = (\Pi, \mu, \mu', \mathcal D, \mathsf{Provers})$ be a published same-weights protocol (`ExplicitSameWeights`), $\mathcal I$ the indexer of its argument (`ExplicitSameWeights.batchArgument`), and $P$ its served protocol, whose weights $w'$ have models $M_{w'}$. Let $P$ not be restricted (`Published.restricted`).

There is a specified argument prover (`ExplicitSameWeights.argumentProvers`), and
$$\forall (w, g) \in \mathcal D : \mu(w) = \mu'(g), \qquad \forall w'\ \exists (w, g) \in \mathcal D : \mu(w) = M_{w'}.$$
With the encoders (`Encoding`) of weights and reference weights in $\Pi$ and of weights in $P$, $(w, g) \in \mathcal D$ if and only if
$$\exists w', \omega, \omega_1, \omega_2\ \forall \Sigma : \operatorname{Enc}_\Sigma(w, \omega_1) = \operatorname{Enc}'_\Sigma(g, \omega_2) = \operatorname{Enc}^P_\Sigma(w', \omega).$$
$\mathcal I$ makes at most $2^{54}$ queries. Every specified argument prover is complete for all chosen proof bounds $(0, k)$ (`BatchArgument.Prover.Complete`) and has the query bound $2^{55}$ (`BatchArgument.Prover.QueryBound`). For $(w, g) \in \mathcal D$ and all $H$, $\mathsf{ck}$, each commitment $\hat C$ that it can make to $w$ under $\mathsf{ck}$ has an $o$ with $\mathsf{Open}_P^H(\mathsf{ck}, \hat C, \mu(w), o) = 1$ in the argument of $P$ (`ExplicitProtocol.batchArgument`).
Let $K = \mathcal I^H \ne \bot$ and $v \in \operatorname{supp} \mathsf{Real}^H(S, K)$ for any $H$ and session $S$ with a specified argument prover for $(0, k)$ (`StatefulProver.Session.real`), with published commitments $C$, $C_0$. For each batch step under $p$ in $v$ with one disclosed request $r$, and the opening $o$ in its private part $\sigma$,
$$\mathsf{Acc}^H(C, C_0, (p, r, \Psi, o)) = 1$$
(`ExplicitSameWeights.accepts`). Here $\Psi$ has the published commit strings (`Encoding.split`), the strings of $\sigma$ and of the shared proof, no link proofs, $C_0$, the commit key in $K$ for the weights and the empty one for the reference weights.
The claim (`PublishedSameWeights`) has $N \ge 1$ same-weights proofs. By one simulator, every specified argument prover for $(0, N)$ has zero knowledge for $\mathcal I$ and $N$ proofs (`StatefulProver.IsZeroKnowledge`), with error $2^{-146}$ up to $2^{64}$ queries (`upTo64`):
$$\Delta(\mathcal L_{\mathsf{Real}}, \mathcal L_{\mathsf{Ideal}}) \le 2^{-146} \quad \text{if } t + t' \le 2^{64}.$$ -/
theorem publishedSameWeightsArgumentsAreCompleteAndZeroKnowledge
    (files : AuxiliaryFiles)
    (name : PublishedSameWeights) :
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
        (upTo64 (1 / 2 ^ 146)) := by
  with_reducible_and_instances exact @Bridged.publishedSameWeightsArgumentsAreCompleteAndZeroKnowledge _ files name

end Statements
