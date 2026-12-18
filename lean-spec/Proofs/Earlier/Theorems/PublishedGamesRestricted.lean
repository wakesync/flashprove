-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Earlier.Page.ArgumentGames
import Statements.Code.LinkedBoxes
import Statements.Code.RestrictedBoxes
import Proofs.Earlier.Page.GameErrors
import Proofs.Family.PublishedGamesRestricted
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements

/-! **Restricted provers are complete on provable batches and zero knowledge.** Let $P$ be a restricted protocol (`Published.restricted`) with name $\nu$ and IOP $\Pi$. Let $\mathcal R$ be the set of its restricted provers ("The restricted provers" of STATEMENTS.html), pairs $(\Phi, \mathsf{Prv})$ of honest provers and a provability condition, and let $\mathsf{Nar}$ hold for narrow batches (`RestrictedProvers`). Let $w$, $g$, $x$, $p$ and $u$ range over the weights, safeguards, secrets and batch layouts of $\Pi$ and over lists of requests to prove. Then
$$\begin{array}{l} \exists (\Phi, \mathsf{Prv}) \in \mathcal R\ \forall x, p, u : \\ \quad \mathsf{Nar}(x, p, u) \Rightarrow \mathsf{Prv}(x, p, u), \\ \exists w\ \forall g, p, u : \mathsf{Nar}((w, g), p, u). \end{array}$$
The batches of $P$ conform to batch shapes (`ExplicitProtocol.FormsBatches`) for $V$ length variants, with length bounds $\ell_h$ for $h < V$ (`BatchShapes.longest`), as follows. Let $i(p)$ be the position that $p$ gives in the list of indices (`HolographicProtocol`). For each $h < V$ there is $h' < V$ with
$$\begin{array}{l} \ell_{h'} = \ell_h \ \wedge\ \forall (\Phi, \mathsf{Prv}) \in \mathcal R\ \forall x, p, u : \\ \quad i(p) = h' \Rightarrow \mathsf{Prv}(x, p, u). \end{array}$$
Some name $\nu'$ that isn't restricted has the claim of $\nu$ (`ProtocolClaim`). If this claim has $m$ declared lengths, the explicit verifiers ("The explicit verifiers (Lean)" of STATEMENTS.html) of $\nu$ and $\nu'$ agree on all inputs in which the number of the length variant is below $m$.
Let $\mathsf b$ be a chosen proof bound (`ChosenProofBound`), with $\mathsf b_{\mathsf{link}}$ link proofs, that the proof bound of $P$ dominates (`ProofBound.Covers`). There is a simulator $\mathcal S$ (`StatefulSimulator`) such that the rest holds for all $(\Phi, \mathsf{Prv}) \in \mathcal R$. Take the batch prover of $\Phi$ (`HolographicProtocol.batchProver`) for $\mathsf b$, valid requests (`ExplicitProtocol.IsValid`) and all secrets. Let $Z$ be this prover under the condition (`StatefulProver.restrictedTo`) that $\mathsf{Prv}(x, p, u)$ holds at each batch step, for its secrets $x$, the batch layout $p$ and the list $u$ of all requests of the batch.
$Z$ has the query bounds $2^{66}$ and $2^{55}$ (`StatefulProver.QueryBound`). Let $\mathcal I$ be the indexer of $\Pi$ (`HolographicProtocol.generateKeys`). Take a hash function $H$, keys $K = \mathcal I^H \ne \bot$, a session with $Z$ and secrets $x$ within any bounds (`StatefulProver.Session`), and a possible view $v$ of its real execution under $H$ and $K$ (`StatefulProver.Session.real`). In $v$, the disclosed proofs pass for $x$, $H$ and $K$ (`HolographicProtocol.DisclosedPass`).
For the pairs $(N, \zeta)$ of a number and an error in `HoldsWithBatchErrors` at $\mathsf b_{\mathsf{link}}$ link proofs, $Z$ has zero knowledge for $N$ proofs (`StatefulProver.IsZeroKnowledge`) by $\mathcal S$ under $\mathcal I$ with error $\zeta$. -/
theorem restrictedProversAreCompleteAndZeroKnowledge
    (files : AuxiliaryFiles) (name : Published) :
    name ∈ Published.restricted →
    let P := (publishedProtocols files).protocol name
    let restricted := (restrictedProvers files name).pairs
    let Narrow := (restrictedProvers files name).Narrow
    ((∃ provers Provable, (provers, Provable) ∈ restricted ∧
      ∀ x p requests, Narrow x p requests → Provable x p requests) ∧
      ∃ w, ∀ g p requests, Narrow (w, g) p requests) ∧
    (∃ shapes, P.FormsBatches shapes ∧ ∀ i < shapes.variants,
      ∃ j < shapes.variants, shapes.longest j = shapes.longest i ∧
        ∀ provers Provable, (provers, Provable) ∈ restricted →
        ∀ x p requests, P.iop.indexOf p = j → Provable x p requests) ∧
    (∃ other ∉ Published.restricted, other.claim = name.claim ∧
      ∀ logging, ∀ i < name.claim.lengths.length,
        explicitVerifier files other logging i =
          explicitVerifier files name logging i) ∧
    ∀ chosen, name.claim.bound.Covers chosen →
    ∃ simulator : StatefulSimulator _ _ (DisclosedStep P.iop) _,
      ∀ provers Provable, (provers, Provable) ∈ restricted →
      let Y := P.iop.batchProver P.IsValid provers chosen .univ
      let Z := Y.restrictedTo fun x _ step requests =>
        ∀ p disclosed, step = some (p, disclosed) → Provable x.val p requests
      (Z.QueryBound (2 ^ 66) (2 ^ 55) ∧
        ∀ hash, ∀ keys ∈ P.iop.generateKeys.evaluate hash,
        ∀ t k (session : Z.Session t k),
        ∀ view ∈ ((session.real keys).run hash).support,
          P.iop.DisclosedPass session.secrets.val hash keys.commitKeys
            keys.indexKey view) ∧
      HoldsWithBatchErrors
        (Z.IsZeroKnowledge P.iop.generateKeys simulator) chosen.links := by
  with_reducible_and_instances exact @Bridged.restrictedProversAreCompleteAndZeroKnowledge _ files name

/-! **Restricted provers can enforce their proof bound.** Let $P$ be a restricted protocol (`Published.restricted`) with IOP $\Pi$ and indexer $\mathcal I$ (`HolographicProtocol.generateKeys`), and $\mathsf b$ a chosen proof bound (`ChosenProofBound`), with $\mathsf b_{\mathsf{link}}$ link proofs, that its proof bound dominates (`ProofBound.Covers`). There is a simulator $\mathcal S$ (`StatefulSimulator`), whose algorithm at a batch step doesn't depend on the batch number (`BatchInstruction`), such that the following holds for all restricted provers ("The restricted provers" of STATEMENTS.html), with honest provers $\Phi$ and provability condition $\mathsf{Prv}$ (`RestrictedProvers`). For $N \in \mathbb N$, take the bound-enforcing batch prover of $\Phi$ (`HolographicProtocol.boundEnforcingProver`) for $\mathsf b$, correctly scored requests (`ExplicitProtocol.IsCorrectlyScored`), all secrets and $N$ proving steps. Its secrets $(x, u)$ have secrets $x$ of $\Pi$ and a list $u_h$ of requests for each batch number $h$. Let $Z_N$ be this prover under the condition (`StatefulProver.restrictedTo`) that $\mathsf{Prv}(x, p, u_h)$ holds for each batch step $(p, h)$, with batch layout $p$, among the instruction and the earlier ones, refused or not.
Each $Z_N$ has the query bounds $2^{66}$ and $2^{55}$ (`StatefulProver.QueryBound`). Write $\mathsf{Exec}$ for the sets of possible executions (`StatefulProver.possibleRuns`). For all $N$, hash functions $H$, keys $K$, secrets $(x, u)$, published values $\mathsf{pub}$ and lists $L$ of instructions with responses (`HolographicProtocol.InstructionsPass`),
$$\begin{array}{l} K = \mathcal I^H \ne \bot \ \wedge\ (\mathsf{pub}, L) \in \mathsf{Exec}_{Z_N}(H, K, (x, u)) \\ \implies L \text{ passes for } \Pi, \mathsf b, x, H, K, \mathsf{pub}. \end{array}$$
For the pairs $(N, \zeta)$, with $\zeta$ an error, of `HoldsWithBatchErrors` at $\mathsf b_{\mathsf{link}}$ link proofs, $Z_N$ has zero knowledge (`StatefulProver.IsZeroKnowledge`) by $\mathcal S$ under $\mathcal I$ with error $\zeta$, for every number of instructions. -/
theorem restrictedBoundEnforcingProversAreZeroKnowledge
    (files : AuxiliaryFiles) (name : Published) :
    name ∈ Published.restricted →
    let P := (publishedProtocols files).protocol name
    ∀ chosen, name.claim.bound.Covers chosen →
    ∃ simulator : StatefulSimulator _ _ (BatchInstruction P.iop) _,
      (∀ state p number number', let S := simulator.simulateProof state
        S (.inl (some (p, number))) = S (.inl (some (p, number')))) ∧
      ∀ provers Provable,
        (provers, Provable) ∈ (restrictedProvers files name).pairs →
      let Y := P.iop.boundEnforcingProver P.IsCorrectlyScored provers chosen
        .univ
      let Z steps := (Y steps).restrictedTo
        fun (x, batches) earlier instruction _ => ∀ p number,
          Sum.inl (some (p, number)) ∈ instruction :: earlier →
          Provable x.val p (batches number)
      (∀ steps, (Z steps).QueryBound (2 ^ 66) (2 ^ 55) ∧
        ∀ hash, ∀ keys ∈ P.iop.generateKeys.evaluate hash,
        ∀ own batches published instructions, (published, instructions) ∈
            (Z steps).possibleRuns hash keys (own, batches) →
          P.iop.InstructionsPass chosen own.val hash keys published
            instructions) ∧
      let Hidden steps ζ := ∀ instructions, (Z steps).IsZeroKnowledge
        P.iop.generateKeys simulator instructions ζ
      HoldsWithBatchErrors Hidden chosen.links := by
  with_reducible_and_instances exact @Bridged.restrictedBoundEnforcingProversAreZeroKnowledge _ files name

/-! **For linked provers, provability is a condition only in restricted length variants.** Let $l \in \mathbb N$. For $i \le l$, take a published same-weights protocol $\Xi_i$ (`PublishedSameWeights`) with served protocol $P_i$, whose claim has $m_i$ declared lengths (`ProtocolClaim`), a chosen proof bound and numbers for its two commitments. Let them run together (`PublishedSameWeights.RunTogether`). Secrets are pairs $((x_i)_{i \le l}, g^\star)$ of secrets $x_i$ of $P_i$ and reference weights $g^\star$ of $\Xi_0$. For a set $X$ of secrets, let $\mathcal J(X)$ be the set of specified linked provers ("The linked provers" of STATEMENTS.html), and for such provers $J$ let $\mathsf{Prv}^J_i$ be their provability condition for $P_i$ (`LinkedProvers`). Let $x$, $p$ and $u$ range over secrets and batch layouts of $P_i$ and lists of requests to prove, and let $h(p)$ be the position that $p$ gives in the list of indices (`HolographicProtocol`).

- For all $X$, $J \in \mathcal J(X)$, $i$, $x$, $p$ and $u$, $\mathsf{Prv}^J_i(x, p, u)$ holds if $P_i$ isn't restricted (`Published.restricted`) or $h(p) < m_i$.
- For all $i$ and $x$ there are secrets $z = ((x_j)_j, g^\star)$ with $x_i = x$ and $J \in \mathcal J(\{z\})$ such that $\mathsf{Prv}^J_j(x_j, p, u)$ holds for all $j$ and all narrow batches of $P_j$ ("The restricted provers" of STATEMENTS.html).
- There are secrets $z = ((x_i)_i, g^\star)$ and $J \in \mathcal J(\{z\})$ with $\mathsf{Prv}^J_i(x_i, p, u)$ for all $i$, $p$ and $u$. -/
theorem linkedProversFindBatchesProvable
    (files : AuxiliaryFiles) {last : ℕ}
    (name : Fin (last + 1) → PublishedSameWeights)
    (chosen : Fin (last + 1) → ChosenProofBound)
    (number : Fin (last + 1) → ForBoth ℕ) :
    PublishedSameWeights.RunTogether name chosen number →
    let served i := (name i).claim.served
    let iop i := ((publishedProtocols files).protocol (served i)).iop
    let provers := (linkedProvers files name number).on
    (∀ secrets, ∀ J ∈ provers secrets, ∀ i x p requests,
      served i ∉ Published.restricted ∨
        (iop i).indexOf p < (served i).claim.lengths.length →
      J.Provable i x p requests) ∧
    (∀ i own, ∃ z, z.1 i = own ∧ ∃ J ∈ provers {z}, ∀ j p requests,
      (restrictedProvers files (served j)).Narrow (z.1 j) p requests →
      J.Provable j (z.1 j) p requests) ∧
    ∃ x, ∃ reference : (sameWeightsProtocols files (name 0)).iop.Safeguard,
      ∃ J ∈ provers {(x, reference)},
      ∀ i p requests, J.Provable i (x i) p requests := by
  with_reducible_and_instances exact @Bridged.linkedProversFindBatchesProvable files last name chosen number

end Statements
