-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Parts are from Alessandro Chiesa, Giacomo Fenzi and Guy Weissenberg (CREDITS.md).
import Statements.Surface.Code.Boxes
import Statements.Surface.Refined
import Statements.Surface.Batches
import Statements.Surface.Common
import Proofs.Bridge.RefinedProved

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements.Surface

/-! **Weight interoperability, and refinements of knowledge soundness.** There are extractors $\mathcal E_\nu, \mathcal E'_\nu$ for each name $\nu$ (`PublishedExtractors`) such that the following holds for all auxiliary files (`AuxiliaryFiles`).

The extractors are interoperable (`PublishedExtractors.AreInteroperable`). With them the published protocols ("The published protocols" of STATEMENTS.html) are knowledge sound for many proofs (`PublishedProtocols.AreKnowledgeSoundForMany`, `knowledgeErrorForMany`), and each is refined knowledge sound (`ExplicitProtocol.IsRefinedKnowledgeSound`).
Take a name $\nu$ with model class $s$, numbers $t_{\mathcal C}, t_{\mathcal P}, k \in \mathbb N$ and an adversary $(\tilde{\mathcal C}, \tilde{\mathcal P})$ (`StatefulAdversary`), a $t_{\mathcal C}$-query cheating committer without input and an adaptive $(t_{\mathcal P}, k)$-algorithm (`BoundedAdaptive`). All algorithms query a hash function $H$.

1. The trace $\mathsf{tr}$ records the queries and answers of this step, in which $\tilde{\mathcal C}$ names commitments $C, C'$, and hands a state $\mathsf{st}$ on.
2. $\tilde{\mathcal P}$, given $\mathsf{st}$, submits triples $(r, \pi, \sigma)$ of a request to prove, a proof and a slot proof (`AdaptiveAdversary.submissions`). The reply is the decision of the full request check of $\nu$ on $(C, C', r, \pi, \sigma)$ (`HolographicIOP.checkAll`).

Let $M = \mathcal E_\nu(C, \mathsf{tr})$ and $B = \mathcal E'_\nu(C', \mathsf{tr})$, let $\mathsf{enc}_s$ be the encoding of requests (`encode`), and let $\mathsf{Holds}_s(M, B, \hat r)$ say that a request $\hat r$ with safeguard bits is satisfied for $M$ and $B$ (`classRelation`), which is false if $M = \bot$ or $B = \bot$. The adversary _wins_ if for some accepted $(r, \pi, \sigma)$ no $\hat r$ has $\mathsf{enc}_s(\hat r) = r \wedge \mathsf{Holds}_s(M, B, \hat r)$. For a random oracle $H$ it wins with probability at most the knowledge error for one protocol and $k$ proofs at $t_{\mathcal C}, t_{\mathcal P}$ (`knowledgeErrorForOneProtocol`). -/
theorem publishedWeightsAreInteroperable :
    ∃ X : PublishedExtractors, ∀ files,
    let S := publishedProtocols files
    (X.AreInteroperable S ∧
      S.AreKnowledgeSoundForMany X knowledgeErrorForMany ∧ ∀ name,
      (S name).IsRefinedKnowledgeSound (X.model name) (X.constraints name)) ∧
    ∀ name, let (P, s) := ((S name).iop, (S name).spec)
    let Submission := ProofRequest × P.Proof × SlotProof
    let respond C C' : Submission → DeterministicAlgorithm Bool
      | (r, proof, part) => decides (P.checkAll C C' r proof part)
    ∀ (tC tP k : ℕ) (adversary : StatefulAdversary Unit
        (Commitment × Commitment) tC (BoundedAdaptive tP k Submission Bool)),
      Pr (do
          let (((C, C'), state), tr) ←
            (adversary.firstStage ()).val.withTrace
          let responses ←
            (adversary.secondStage state).val.submissions (respond C C')
          pure (∃ r rest, ((r, rest), true) ∈ responses ∧
            ¬ ∃ M ∈ X.model name C tr, ∃ B ∈ X.constraints name C' tr,
              ∃ y, encode s y = r ∧ (classRelation s).Holds M B y))
        ≤ knowledgeErrorForOneProtocol tC tP k := by
  with_reducible_and_instances exact @Bridge.publishedWeightsAreInteroperable

/-! **The explicit verifier accepts the disclosed proofs of batch provers.** Let $P$ be a published protocol ("The published protocols" of STATEMENTS.html), and $K$ the keys that its indexer makes (`HolographicIOP.generateKeys`) with BLAKE2b (`blake2bHash`). Take a proof bound that the proof bound of $P$ dominates (`ProofBound`), specified provers (`ExplicitProtocol`), their batch prover (`HolographicIOP.batchProver`) for this bound and valid requests (`ExplicitProtocol.IsValid`), and a possible execution under BLAKE2b and $K$, for any secrets (`StatefulProver.possibleRuns`). Let $C, C'$ be its published commitments. Take a batch step in it with batch layout $p$ and $l \in \mathbb N$ disclosed requests, whose response has the proof-string tuple $\Psi$ and a list of slot proofs (`Publication`). Let $\mathcal V$ be the explicit verifier of $P$ ("The explicit verifiers (Lean)" of STATEMENTS.html, `ExplicitVerifier`), $i$ the position that $p$ gives in the list of indices (`HolographicIOP`), $\mathsf{vk}_p$ the verifier key of $p$ in $K$, and $\vec r$ the list of the disclosed requests, paired in order with these slot proofs. Write $1^l$ for the list of $l$ ones and $()$ for the empty list. For some $b$, a byte string or $\bot$,
$$\mathcal V(i, b, \mathsf{vk}_p, C, C', \Psi, \vec r, ()) = (1^l, ()).$$
For a restricted protocol (`ProtocolName`) the theorem is empty. -/
theorem explicitVerifiersAcceptHonestProofs
    (files : AuxiliaryFiles) (name : ProtocolName) :
    let P := publishedProtocols files name
    let keys := P.iop.generateKeys.evaluate blake2bHash
    ∀ bound, name.claim.bound.Covers bound → ∀ H ∈ P.provers,
    ∀ secrets C C' first steps, (((C, C'), first), steps) ∈
      (P.iop.batchProver P.IsValid H bound).possibleRuns
        blake2bHash keys secrets →
    ∀ p disclosed D' shared parts,
      (.prove p disclosed, (D', shared), parts) ∈ steps →
      let (_, requests) := disclosed.unzip
      ∃ bytes,
        explicitVerifier files name (P.iop.indexOf p) bytes
            (keys.verifierKey p) C C' shared (requests.zip parts) [] =
          (.replicate disclosed.length true, []) := by
  with_reducible_and_instances exact @Bridge.explicitVerifiersAcceptHonestProofs files name

end Statements.Surface
