-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Surface.Code.TwinsBoxes
import Statements.Surface.Refined
import Proofs.Bridge.Twins

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements.Surface

/-! **Same-weights proofs tie the committed model to the reference commitment.** For the names $\nu$ of the published protocols (`ProtocolName`) there are extractors $\mathcal E_\nu, \mathcal E'_\nu$ of models and of constraint sets (`PublishedExtractors`), and extractors $\mathcal E^0_\nu$, which map a commitment and a trace (`Trace`) to a model or $\bot$, as follows. For all auxiliary files (`AuxiliaryFiles`), $\mathcal E_\nu, \mathcal E'_\nu$ are interoperable (`PublishedExtractors.AreInteroperable`), and with them the published protocols are knowledge sound for many proofs (`PublishedProtocols.AreKnowledgeSoundForMany`, `knowledgeErrorForMany`) and each is refined knowledge sound (`ExplicitProtocol.IsRefinedKnowledgeSound`). For these files and any $\nu$, let $P$ be the published protocol ("The published protocols" of STATEMENTS.html) and $\Xi$ the same-weights protocol of $\nu$ ("The published same-weights protocols" of STATEMENTS.html).
The proofs of $\Xi$ are knowledge sound (`ExplicitSameWeights.IsKnowledgeSound`) with $\mathcal E_\nu$, $\mathcal E^0_\nu$ and the knowledge error for many proofs at one commitment (`knowledgeErrorForMany`).
Requests of the IOP of $P$, with its model class, are knowledge sound under a reference commitment for $\Xi$ (`ExplicitSameWeights.IsKnowledgeSoundForRequests`) with $\mathcal E^0_\nu$, $\mathcal E'_\nu$ and the knowledge error under a reference commitment (`knowledgeErrorUnderReference`).
In the argument of $\Xi$ (`ExplicitSameWeights.argument`), the commitment scheme for reference weights binds the committer to one secret (`CommitmentScheme.IsBinding`) under the indexer of this argument and the commit key for reference weights in its keys, with $\mathcal E^0_\nu$, taken to ignore headers (`ignoringHeader`), and the knowledge error for one proof (`knowledgeError`). The extractor $\mathcal E^0_\nu$ is stable (`StableExtractor`) with the stability error (`bindingError`).
For these files and any names $\nu_1, \dots, \nu_j$, which may repeat, requests of the IOPs of their published protocols, with their model classes, are knowledge sound for late commitments (`ExplicitSameWeights.IsKnowledgeSoundForLateCommitments`) with their same-weights protocols, the extractors $\mathcal E^0_{\nu_i}$, $\mathcal E'_{\nu_i}$ and $2 j$ times the knowledge error for many proofs at one commitment.
For names $\nu, \nu'$, $\mathcal E^0_\nu = \mathcal E^0_{\nu'}$ if they share the weights (`ProtocolName`), and their class definitions name the same model variant, or both name none (`KL.Dsl.Spec`, `KL.Dsl.Model`). -/
theorem publishedSameWeightsArgumentsAreKnowledgeSound :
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
        variant name = variant name' → E₀ name = E₀ name' := by
  with_reducible_and_instances exact @Bridge.publishedSameWeightsArgumentsAreKnowledgeSound

/-! **Same-weights proofs are complete and zero knowledge.** Take a name that isn't restricted (`ProtocolName`), with published protocol $P$ ("The published protocols" of STATEMENTS.html), whose weights $w'$ have models $M_{w'}$. Take its same-weights protocol ("The published same-weights protocols" of STATEMENTS.html, `ExplicitSameWeights`) with IOP $\Pi$, maps $\mu$ of weights $w$ and $\mu'$ of reference weights $g$ to models, and domain $\mathcal D$. Let $\mathcal I$ be the indexer of its argument (`ExplicitSameWeights.argument`).

There is a specified argument prover, and
$$\begin{gathered} \forall (w, g) \in \mathcal D : \mu(w) = \mu'(g), \\ \forall w'\ \exists (w, g) \in \mathcal D : \mu(w) = M_{w'}. \end{gathered}$$
Let $\operatorname{Enc}$, $\operatorname{Enc}'$ and $\operatorname{Enc}^P$ be the encoders (`Encoding`) of weights and of reference weights in $\Pi$ and of weights in $P$. They take a random string $\Sigma$ and randomness $\omega_1$, $\omega_2$, $\omega$. Then $(w, g) \in \mathcal D$ if and only if
$$\exists w', \omega, \omega_1, \omega_2\ \forall \Sigma : \operatorname{Enc}_\Sigma(w, \omega_1) = \operatorname{Enc}'_\Sigma(g, \omega_2) = \operatorname{Enc}^P_\Sigma(w', \omega).$$
$\mathcal I$ makes at most $2^{54}$ queries. Every specified argument prover is complete for all proof bounds without renewals (`ProofBound`, `BatchArgument.Prover.IsComplete`) and has the query bound $2^{55}$ (`BatchArgument.Prover.QueryBound`). Let $\mathsf{Open}_P$ be the opening check (`CommitmentScheme`) for the model in the argument of $P$ (`ExplicitProtocol.argument`). For $(w, g) \in \mathcal D$, all hash functions $H$ and commit keys $\mathsf{ck}$, each commitment with header $\hat C$ (`Encoding.checkProof`) that such a prover can make to $w$ under $\mathsf{ck}$ has an opening $o_{\mathsf c}$ with $\mathsf{Open}_P^H(\mathsf{ck}, \hat C, \mu(w), o_{\mathsf c}) = 1$.
Take any hash function $H$ with keys $K = \mathcal I^H$, and such a prover as a prover with a state for a proof bound without renewals (`BatchArgument.Prover.stateful`). Take a possible execution under $H$ and $K$, for any secrets (`StatefulProver.possibleRuns`), with published commitments $C$ to the weights and $C_0$ to the reference weights. Take a batch step in it (`ProvingStep`) under a batch layout $p$, with one disclosed request $r$. Let its response be a shared proof with one private part $\sigma$. Let $\Psi$ be the proof-string tuple (`HolographicIOP.checkBatch`) with the published commit strings (`Encoding.split`), the strings of the shared proof, no link proofs, the commit key in $K$ for the weights and the empty one for the reference weights. For the check $\mathsf{Acc}$ (`ExplicitSameWeights.accepts`),
$$\mathsf{Acc}^H(C, C_0, (p, r, \Psi, \sigma)) = 1.$$
Let $N$ be one more than the number of renewals in the proof bound of $P$. By one simulator, every specified argument prover, as a prover with a state for $N$ batches and no renewal, has zero knowledge under $\mathcal I$ (`StatefulProver.IsZeroKnowledge`), with the error $2^{-146}$ up to $2^{64}$ queries and $N$ steps (`errorUpTo`). -/
theorem publishedSameWeightsArgumentsAreCompleteAndZeroKnowledge
    (files : AuxiliaryFiles) (name : ProtocolName) :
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
        simulator (errorUpTo proofs (1 / 2 ^ 146)) := by
  with_reducible_and_instances exact @Bridge.publishedSameWeightsArgumentsAreCompleteAndZeroKnowledge files name

/-! **The same-weights verifier accepts exactly what the verifier of the IOP accepts with BLAKE2b.** Take a name (`ProtocolName`) with published protocol $P$ ("The published protocols" of STATEMENTS.html) and same-weights protocol $\Xi$ ("The published same-weights protocols" of STATEMENTS.html), whose IOP is $\Pi$.

$\Pi$ has just one batch layout $p$. Neither its batches nor the commit IOP of the reference weights have an index (`HolographicIOP`, `Encoding`). For the same-weights verifier $\mathsf W_\Xi$ ("The same-weights verifiers (Lean)" of STATEMENTS.html), the check $\mathsf{Acc}$ (`ExplicitSameWeights.accepts`) and the hash function $H_0 = \text{BLAKE2b}$ (`blake2bHash`) and for all commitments $C, C_0$, requests to prove $r$ (`ProofRequest`), proof-string tuples $\Psi$ (`HolographicIOP.checkBatch`) and slot proofs $\sigma$ (`HolographicIOP.checkSlot`),
$$\mathsf W_\Xi(C, C_0, r, \Psi, \sigma) = \mathsf{Acc}^{H_0}(C, C_0, (p, r, \Psi, \sigma)).$$
The commit IOP of the weights has the same index in $\Pi$ as in the IOP of $P$. Let $\mathsf{CV}$ be the commit verifier and $\mathsf{Open}$ the opening check for the model (`CommitmentScheme`), in the arguments of $\Xi$ and $P$ (`ExplicitSameWeights.argument`, `ExplicitProtocol.argument`). For all hash functions $H$, commit keys $\mathsf{ck}$, commitments with header $\hat C$ (`Encoding.checkProof`), commit proofs $\pi_{\mathsf c}$, models $M$ and openings $o_{\mathsf c}$ of commitments,
$$\begin{array}{l} \mathsf{CV}_\Xi^H(\mathsf{ck}, \hat C, \pi_{\mathsf c}) = \mathsf{CV}_P^H(\mathsf{ck}, \hat C, \pi_{\mathsf c}), \\ \mathsf{Open}_P^H(\mathsf{ck}, \hat C, M, o_{\mathsf c}) = 1 \\ \qquad \Rightarrow \exists o'_{\mathsf c} : \mathsf{Open}_\Xi^H(\mathsf{ck}, \hat C, M, o'_{\mathsf c}) = 1. \end{array}$$
Without the proof-of-work fallback (`workFallback`), the full request check of $\Pi$ (`HolographicIOP.checkAll`) makes at most $2^{49}$ queries on any input. -/
theorem publishedSameWeightsVerifiersAreTheVerifiers
    (files : AuxiliaryFiles) (name : ProtocolName) :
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
        (2 ^ 49) := by
  with_reducible_and_instances exact @Bridge.publishedSameWeightsVerifiersAreTheVerifiers files name

end Statements.Surface
