-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Surface.Code.JointBoxes
import Statements.Surface.Enforcing
import Proofs.Bridge.Joint

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements.Surface

/-! **Batches and same-weights proofs on shared commitments are complete and zero knowledge.** Let $l \in \mathbb N$. For $i \le l$, take a published protocol $P_i$ ("The published protocols" of STATEMENTS.html), the same-weights protocol $\Xi_i$ of its name ("The published same-weights protocols" of STATEMENTS.html), a proof bound $\mathsf b_i$ (`ProofBound`) with $\mathsf b_{i,\mathsf{link}}$ renewals, and numbers $d_i, d'_i \in \mathbb N$ for its commitments to weights and to the safeguard. Let them be in linked use (`ProtocolName.RunLinked`), with $m = \sum_i (\mathsf b_{i,\mathsf{link}} + 1)$ working copies. Let $\mathcal I$ run the indexers of the $P_i$ (`HolographicIOP.generateKeys`) in order (`allKeys`). Secrets are pairs $(x, g^\star)$ of joint secrets $x = (x_i)_{i \le l}$ of the $P_i$ and reference weights $g^\star$ of $\Xi_0$ (`LinkedProvers`). For a set $X$ of secrets, let $\mathcal J(X)$ be the set of specified linked provers ("The linked provers" of STATEMENTS.html).
$\mathcal I$ makes at most $2^{60}$ queries. Specified linked provers draw shared randomness, random tapes, the encoding prover for reference weights and the online provers of same-weights steps without queries.
Let $X^\circ$ be the set of secrets $z$ with $\mathcal J(\{z\}) \ne \emptyset$. For the reference weights $g^\star$ of each pair in the domain of $\Xi_0$ (`ExplicitSameWeights`) there are joint secrets $x$ with $(x, g^\star) \in X^\circ$. Write $x_j = (w_j, g_j)$, with weights $w_j$ and a safeguard $g_j$. For all $i \le l$ and weights $\hat w$ of $P_i$ there are reference weights $g^\star$ such that, for all sets $F \subseteq \{0, \dots, l\}$ on which $j \mapsto d'_j$ is injective, and safeguards $\hat g_j$ of $P_j$, $j \in F$,
$$\exists (w_j, g_j)_j : ((w_j, g_j)_j, g^\star) \in X^\circ \wedge w_i = \hat w \wedge \forall j \in F : g_j = \hat g_j.$$
For one simulator $\mathcal S$ (`StatefulSimulator`), the rest holds for all sets $X$ of secrets, $J \in \mathcal J(X)$ and the linked batch prover $Z$ of $J$, $X$ and the $\mathsf b_i$ (`linkedProver`) for valid requests (`ExplicitProtocol.IsValid`). $Z$ has the query bounds $0$ and $2^{56}$ (`StatefulProver.QueryBound`).
Take a hash function $H$, the keys $K = (K_i)_i = \mathcal I^H$, secrets $(x, g^\star) \in X$, and the list $L$ of instances and proofs in a possible execution of $Z$ (`StatefulProver.possibleRuns`). For $i \le l$ there are publications $\mathsf{pub}_i$ (`Publication`), with commitments $C_i$ to weights and $C'_i$ to the safeguard, such that for all $i$:

- For all $j \le l$, $d_i = d_j \Rightarrow C_i = C_j$ and $d'_i = d'_j \Rightarrow C'_i = C'_j$.
- $\mathsf{pub}_i$ and $L$ without its same-weights steps (`leftEntries`) pass for $i$ (`StaggeredPass`) with $x_i$, $K_i$ and $H$.

There is one commitment $C^\star$ to $g^\star$ under $H$ in the IOP of $\Xi_0$ (`HolographicIOP.commit`) as follows. For $i \le l$, let $\mathsf{Acc}_{\Xi_i}$ be the check of same-weights proofs of $\Xi_i$ (`ExplicitSameWeights.accepts`), $p_i$ its batch layout in $J$ and $r_\emptyset$ the empty request (`emptyRequest`). For each same-weights step $i$ in $L$ there are a proof-string tuple $\Psi$ and a slot proof $\sigma$ such that its proof is $(\mathsf{pub}_i, ((C^\star, \Psi), (\sigma)))$ and
$$\mathsf{Acc}_{\Xi_i}^H(C_i, C^\star, (p_i, r_\emptyset, \Psi, \sigma)) = 1.$$
For each $N$ with $2^{22} \le N \le 2^{30}$ (`StepCount`), $Z$ has zero knowledge (`StatefulProver.IsZeroKnowledge`) by $\mathcal S$ under $\mathcal I$, with the error $(m + 1) N / 2^{156}$ up to $2^{64}$ queries and $N$ steps (`errorUpTo`). -/
theorem linkedProversAreCompleteAndZeroKnowledge
    (files : AuxiliaryFiles) {last : ℕ}
    (name : Fin (last + 1) → ProtocolName)
    (bound : Fin (last + 1) → ProofBound)
    (number : Fin (last + 1) → ForBoth ℕ) :
    ProtocolName.RunLinked name bound number →
    let P i := publishedProtocols files (name i)
    let T i := sameWeightsProtocols files (name i)
    let iop i := (P i).iop
    let iop' i := (T i).iop
    let IsValid i := (P i).IsValid
    let index := allKeys iop
    let provers := (linkedProvers files name number).on
    let copies := ∑ i, ((bound i).links + 1)
    let error (steps : ℕ) : ℝ≥0∞ := (copies + 1) * steps / 2 ^ 156
    (index.toRandomized.QueryBound (2 ^ 60) ∧
      ∀ secrets, ∀ H ∈ provers secrets, H.draw.QueryBound 0 ∧
        (∀ reference, (H.committer reference).QueryBound 0) ∧
        ∀ i, ((H.provers i).sampleTape.QueryBound 0 ∧
            (H.provers i).sampleLinkTape.QueryBound 0 ∧
            ∀ p, ((H.provers i).sampleBatchTape p).QueryBound 0) ∧
          ∀ x tape reference ρ,
            (H.onlineProver i x tape reference ρ).QueryBound 0) ∧
    (∀ y ∈ (T 0).domain, ∃ x, (provers {(x, y.safeguard)}).Nonempty) ∧
    (let safeguardNumber j := (number j).safeguard
    ∀ i w, ∃ reference, ∀ g : ∀ j, Option (iop j).Safeguard,
      Set.InjOn safeguardNumber {j | (g j).isSome} →
      ∃ x, (provers {(x, reference)}).Nonempty ∧
        (x i).weights = w ∧
        ∀ j, ∀ own ∈ g j, (x j).safeguard = own) ∧
    ∃ simulator, ∀ secrets, ∀ H ∈ provers secrets,
      let Z := linkedProver iop iop' IsValid bound H secrets
      Z.QueryBound 0 (2 ^ 56) ∧
      (∀ hash x reference held steps, let keys := index.evaluate hash
      ((), steps) ∈ Z.possibleRuns hash keys ⟨(x, reference), held⟩ →
      ∃ (published : _ → Publication) (C C' : ℕ → Commitment)
        (randomness : (iop' 0).safeguard.EncodingRandomness × Salts),
      ∀ i, let ((D, D'), _) := published i
        (D = C (number i).weights ∧ D' = C' (number i).safeguard) ∧
        StaggeredPass iop i (x i) hash (keys i) (published i)
          (leftEntries steps) ∧
        let C₀ := ((iop' 0).commit (iop' 0).safeguard reference
          randomness).evaluate hash
        ∀ a, (.inr i, a) ∈ steps → ∃ strings part,
          a = (published i, (C₀, strings), [part]) ∧
          ((T i).accepts D C₀ ⟨H.batchLayout i, emptyRequest, strings,
            part⟩).evaluate hash = true) ∧
      ∀ steps : StepCount, Z.IsZeroKnowledge index simulator
        (errorUpTo (steps : ℕ) (error steps)) := by
  with_reducible_and_instances exact @Bridge.linkedProversAreCompleteAndZeroKnowledge files last name bound number

/-! **Linked batch provers may disclose requests and safeguard bits later.** Let $l \in \mathbb N$. For $i \le l$, take a published protocol $P_i$ ("The published protocols" of STATEMENTS.html), the same-weights protocol $\Xi_i$ of its name ("The published same-weights protocols" of STATEMENTS.html), a proof bound $\mathsf b_i$ (`ProofBound`) with $\mathsf b_{i,\mathsf{link}}$ renewals, and numbers $d_i, d'_i \in \mathbb N$ for its commitments to weights and to the safeguard. Let them be in linked use (`ProtocolName.RunLinked`), with $m = \sum_i (\mathsf b_{i,\mathsf{link}} + 1)$ working copies. Let $\mathcal I$ run the indexers of the $P_i$ (`HolographicIOP.generateKeys`) in order (`allKeys`). Secrets are pairs $(x, g^\star)$ of joint secrets $x = (x_i)_{i \le l}$ of the $P_i$ and reference weights $g^\star$ of $\Xi_0$ (`LinkedProvers`). For a set $X$ of secrets, let $\mathcal J(X)$ be the set of specified linked provers ("The linked provers" of STATEMENTS.html).
There is a simulator $\mathcal S$ (`StatefulSimulator`), whose algorithm at a proving step of delayed disclosure (`StatefulProver.disclosingLater`) doesn't depend on the batch number, such that the following holds.
Take a set $X$ of secrets, $J \in \mathcal J(X)$ and $N$ with $2^{22} \le N \le 2^{30}$ (`StepCount`). Let $Z$ be the linked batch prover of $J$, $X$ and the $\mathsf b_i$ (`linkedProver`) for valid requests (`ExplicitProtocol.IsValid`), disclosing requests and safeguard bits later, for $N$ of its instances (`StatefulProver.disclosingBitsLater`). Write $()$ for an empty list or string. A batch or renewal step $y$ of batch prover $i \le l$ has a common component $c(y)$ and disclosable items $\iota(y)$ (`DisclosedStep.read`). Divide $(i, y)$ into $((i, c(y)), \iota(y))$, and a start or same-weights step $y'$ into $(y', ())$. Divide a proof $(\mathsf{pub}, ((C', \Psi), \vec\sigma))$, with a publication $\mathsf{pub}$, a commitment $C'$, a proof-string tuple $\Psi$ and a list $\vec\sigma$ of slot proofs (`Publication`), into $((\mathsf{pub}, C', \Psi), \vec\sigma)$.
Take a hash function $H$, the keys $K = (K_i)_i = \mathcal I^H$, any secrets of $Z$, and the list $L$ of instructions and answers in a possible execution of $Z$ (`StatefulProver.possibleRuns`). Let $L$ have a disclosure instruction $(a, (j, \beta))$ for a position $a$, a slot $j$ and safeguard bits $\beta$, answered with a list $L'$ of item components. For $i \le l$, let $\mathsf{Chk}_i$ be the decision (`decides`) of the check of $P_i$ without prompt and output (`HolographicIOP.checkWithoutMessages`). Then there are $i \le l$, a batch layout $p$ of $P_i$, a publication $\mathsf{pub}$ with commitment $C$ to weights, a commitment $C'$, a proof-string tuple $\Psi$ and an opening $o$ as follows. $L' = (((), o))$. The proving step of delayed disclosure at position $a$ and its answer have common components $(i, (p, ()))$ and $(\mathsf{pub}, C', \Psi)$. For the verifier key $\mathsf{vk}_p$ of $p$ in $K_i$,
$$\mathsf{Chk}_i^H(C, C', (j, \beta, o), (p, \mathsf{vk}_p, \Psi)) = 1.$$
$Z$ has zero knowledge (`StatefulProver.IsZeroKnowledge`) by $\mathcal S$ under $\mathcal I$, with the error $(m + 1) N / 2^{156}$ up to $2^{64}$ queries and any number of instructions (`errorUpTo`). -/
theorem linkedProversMayDiscloseLater
    (files : AuxiliaryFiles) {last : ℕ}
    (name : Fin (last + 1) → ProtocolName)
    (bound : Fin (last + 1) → ProofBound)
    (number : Fin (last + 1) → ForBoth ℕ) :
    ProtocolName.RunLinked name bound number →
    let P i := publishedProtocols files (name i)
    let T i := sameWeightsProtocols files (name i)
    let iop i := (P i).iop
    let iop' i := (T i).iop
    let IsValid i := (P i).IsValid
    let index := allKeys iop
    let provers := (linkedProvers files name number).on
    let copies := ∑ i, ((bound i).links + 1)
    let error (steps : ℕ) : ℝ≥0∞ := (copies + 1) * steps / 2 ^ 156
    let Step := (Fin (last + 1) ⊕ Σ i, DisclosedStep (iop i)) ⊕ Fin (last + 1)
    let Common := Publication × Commitment × SharedProof
    ∃ simulator : StatefulSimulator _ _
        (Step × ℕ ⊕ ℕ × ℕ × (ProofRequest ⊕ ℕ))
        (Option Common × List SlotProof),
      (∀ state step batch batch', let S := simulator.simulateProof state
        S (.inl (step, batch)) = S (.inl (step, batch'))) ∧
      ∀ secrets, ∀ H ∈ provers secrets, ∀ steps : StepCount,
      let read : Step → Divided Step (ℕ × ProofRequest)
        | .inl (.inr ⟨i, step⟩) =>
          (.inl (.inr ⟨i, step.read.common⟩), step.read.items)
        | step => (step, [])
      let split : Publication × StepAnswer → Divided Common SlotProof
        | (shown, common, own) => ((shown, common), own)
      let Z := (linkedProver iop iop' IsValid bound H
        secrets).disclosingBitsLater read split steps
      let provingStep : (Step × ℕ ⊕ ℕ × ℕ × (ProofRequest ⊕ ℕ)) ×
          Option Common × List SlotProof → Option (Step × Option Common)
        | (.inl (step, _), common, _) => some (step, common)
        | (.inr _, _) => none
      (∀ hash, let keys := index.evaluate hash
      ∀ x instructions, ((), instructions) ∈ Z.possibleRuns hash keys x →
      let proved := instructions.filterMap provingStep
      ∀ (position slot bits : ℕ) common own,
        (.inr (position, slot, .inr bits), common, own) ∈ instructions →
        ∃ i p shown C' strings opening, proved[position]? =
            some (.inl (.inr ⟨i, .prove p []⟩), some (shown, C', strings)) ∧
          own = [([], opening)] ∧
          ((iop i).checkWithoutMessages shown.weightsCommitment C'
            ⟨slot, bits, opening⟩
            ⟨p, (keys i).verifierKey p, strings⟩).Passes hash) ∧
      Z.IsZeroKnowledge index simulator (errorUpTo ⊤ (error steps)) := by
  with_reducible_and_instances exact @Bridge.linkedProversMayDiscloseLater files last name bound number

/-! **Linked batch provers under published reference weights.** Let $l \in \mathbb N$. For $i \le l$, take a published protocol $P_i$ ("The published protocols" of STATEMENTS.html), the same-weights protocol $\Xi_i$ of its name ("The published same-weights protocols" of STATEMENTS.html), a proof bound $\mathsf b_i$ (`ProofBound`) with $\mathsf b_{i,\mathsf{link}}$ renewals, and numbers $d_i, d'_i \in \mathbb N$ for its commitments to weights and to the safeguard. Let them be in linked use (`ProtocolName.RunLinked`), with $m = \sum_i (\mathsf b_{i,\mathsf{link}} + 1)$ working copies. Let $\mathcal I$ run the indexers of the $P_i$ (`HolographicIOP.generateKeys`) in order (`allKeys`). Secrets are pairs $(x, g^\star)$ of joint secrets $x = (x_i)_{i \le l}$ of the $P_i$ and reference weights $g^\star$ of $\Xi_0$ (`LinkedProvers`). For a set $X$ of secrets, let $\mathcal J(X)$ be the set of specified linked provers ("The linked provers" of STATEMENTS.html). Let $\varrho$ be published randomness (`PublishedRandomness`). For linked provers $J$ and a set $X$ of secrets, let $Z$ be the linked batch prover (`linkedProver`) for the $\mathsf b_i$ and valid requests (`ExplicitProtocol.IsValid`), and $Z'$ the one whose map on algorithms runs them with $\varrho$ (`PublishedRandomness.run`).
Write $\mathsf{Exec}$ for sets of possible executions (`StatefulProver.possibleRuns`). For all $J$, $X$, hash functions $H$, keys $K$ of the $P_i$ and $z \in X$,
$$\mathsf{Exec}_{Z'}(H, K, z) \subseteq \mathsf{Exec}_Z(H, K, z).$$
For all $J$, $X$ and $t, t' \in \mathbb N$, if $Z$ has the query bounds $t$ and $t'$ (`StatefulProver.QueryBound`), then $Z'$ has $t$ and $t' + 2^{45}$.
Let $\mathsf D_J$ be the algorithm of $J$ that draws the encoding prover and its tape. It counts as public and has to be fixed before the secrets, since the simulator may depend on it. For all sets $X_0$ of secrets, $J_0 \in \mathcal J(X_0)$ and reference weights $g^\star$ there is a simulator $\mathcal S$ (`StatefulSimulator`) such that, for all sets $Y$ of joint secrets, with $X = Y \times \{g^\star\}$ and $\mathcal J' = \{J \in \mathcal J(X) : \mathsf D_J = \mathsf D_{J_0}\}$,
$$\mathcal J(X) \ne \emptyset \implies \mathcal J' \ne \emptyset.$$
Also, for all $J \in \mathcal J'$ and bounds $N$ (`StepCount`), $Z'$ has zero knowledge (`StatefulProver.IsZeroKnowledge`) by $\mathcal S$ under $\mathcal I$, with the error $(m + 1) N / 2^{156}$ up to $2^{64}$ queries and $N$ steps (`errorUpTo`). -/
theorem linkedProversHideUnderPublishedReference
    (files : AuxiliaryFiles) {last : ℕ}
    (name : Fin (last + 1) → ProtocolName)
    (bound : Fin (last + 1) → ProofBound) (number : Fin (last + 1) → ForBoth ℕ)
    (coins : PublishedRandomness) :
    ProtocolName.RunLinked name bound number →
    let P i := publishedProtocols files (name i)
    let T i := sameWeightsProtocols files (name i)
    let iop i := (P i).iop
    let iop' i := (T i).iop
    let IsValid i := (P i).IsValid
    let index := allKeys iop
    let provers := (linkedProvers files name number).on
    let copies := ∑ i, ((bound i).links + 1)
    let error (steps : ℕ) : ℝ≥0∞ := (copies + 1) * steps / 2 ^ 156
    let Z H secrets run := linkedProver iop iop' IsValid bound H secrets run
    (∀ H secrets,
      (∀ hash keys x, (Z H secrets coins.run).possibleRuns hash keys x ⊆
        (Z H secrets id).possibleRuns hash keys x) ∧
      ∀ t t', (Z H secrets id).QueryBound t t' →
        (Z H secrets coins.run).QueryBound t (t' + 2 ^ 45)) ∧
    ∀ given, ∀ H₀ ∈ provers given, ∀ reference, ∃ simulator, ∀ own : Set _,
      let secrets := own ×ˢ ({reference} : Set _)
      let alike := {H ∈ provers secrets | H.committer ≍ H₀.committer}
      ((provers secrets).Nonempty → alike.Nonempty) ∧
      ∀ H ∈ alike, ∀ steps : StepCount,
        (Z H secrets coins.run).IsZeroKnowledge index simulator
          (errorUpTo (steps : ℕ) (error steps)) := by
  with_reducible_and_instances exact @Bridge.linkedProversHideUnderPublishedReference files last name bound number coins

/-! **For linked provers, provability is a condition only in restricted length variants.** Let $l \in \mathbb N$. For $i \le l$, take a published protocol $P_i$ ("The published protocols" of STATEMENTS.html) with $m_i$ declared lengths (`ProtocolName`), a proof bound and numbers for its two commitments, in linked use (`ProtocolName.RunLinked`). Secrets are pairs $((x_i)_{i \le l}, g^\star)$ of secrets $x_i$ of $P_i$ and reference weights $g^\star$ of the same-weights protocol for the name of $P_0$ ("The published same-weights protocols" of STATEMENTS.html). For a set $X$ of secrets, let $\mathcal J(X)$ be the set of specified linked provers ("The linked provers" of STATEMENTS.html), and for such provers $J$ let $\mathsf{Pvb}^J_i$ be their provability condition for $P_i$ (`LinkedProvers`). Let $\mathsf{Nar}_i$ be the predicate of narrow batches (`RestrictedProvers`) that "The restricted provers" of STATEMENTS.html gives for the name of $P_i$. Let $x$, $p$ and $u$ range over secrets and batch layouts of $P_i$ and lists of requests to prove, and let $h(p)$ be the position that $p$ gives in the list of indices (`HolographicIOP`).

- For all $X$, $J \in \mathcal J(X)$, $i$, $x$, $p$ and $u$, $\mathsf{Pvb}^J_i(x, p, u)$ holds if $P_i$ isn't restricted or $h(p) < m_i$.
- For all $j \le l$ and secrets $\hat x$ of $P_j$ there are secrets $z = ((x_i)_i, g^\star)$ with $x_j = \hat x$ and $J \in \mathcal J(\{z\})$ with $\mathsf{Nar}_i(x_i, p, u) \Rightarrow \mathsf{Pvb}^J_i(x_i, p, u)$ for all $i$, $p$ and $u$.
- There are secrets $z = ((x_i)_i, g^\star)$ and $J \in \mathcal J(\{z\})$ with $\mathsf{Pvb}^J_i(x_i, p, u)$ for all $i$, $p$ and $u$. -/
theorem linkedProversFindBatchesProvable
    (files : AuxiliaryFiles) {last : ℕ}
    (name : Fin (last + 1) → ProtocolName)
    (bound : Fin (last + 1) → ProofBound)
    (number : Fin (last + 1) → ForBoth ℕ) :
    ProtocolName.RunLinked name bound number →
    let iop i := (publishedProtocols files (name i)).iop
    let provers := (linkedProvers files name number).on
    (∀ secrets, ∀ H ∈ provers secrets, ∀ i x p requests,
      ¬ (name i).IsRestricted ∨
        (iop i).indexOf p < (name i).claim.lengthsAndBatchSizes.length →
      H.Provable i x p requests) ∧
    (∀ i own, ∃ x reference, x i = own ∧ ∃ H ∈ provers {(x, reference)},
      ∀ j p requests,
        (restrictedProvers files (name j)).Narrow (x j) p requests →
        H.Provable j (x j) p requests) ∧
    ∃ x, ∃ reference : (sameWeightsProtocols files (name 0)).iop.Safeguard,
      ∃ H ∈ provers {(x, reference)},
      ∀ i p requests, H.Provable i (x i) p requests := by
  with_reducible_and_instances exact @Bridge.linkedProversFindBatchesProvable files last name bound number

/-! **Restricted provers are complete and zero knowledge on provable batches.** Let $P$ be a restricted protocol (`ProtocolName`, "The published protocols" of STATEMENTS.html) with name $\nu$ and IOP $\Pi$. Let $(\mathcal R, \mathsf{Nar})$ be its specified restricted provers ("The restricted provers" of STATEMENTS.html, `RestrictedProvers`): a set of pairs $(\Phi, \mathsf{Pvb})$ of honest provers and a provability condition, and the predicate of narrow batches.
Let $w$, $g$, $x$, $p$ and $u$ range over the weights, safeguards, secrets and batch layouts of $\Pi$ and over lists of requests to prove. Then
$$\begin{array}{l} \exists (\Phi, \mathsf{Pvb}) \in \mathcal R\ \forall x, p, u : \\ \quad \mathsf{Nar}(x, p, u) \Rightarrow \mathsf{Pvb}(x, p, u), \\ \exists w\ \forall g, p, u :\ \mathsf{Nar}((w, g), p, u). \end{array}$$
The batches of $P$ conform to batch shapes (`ExplicitProtocol.FormsBatches`) for $V$ length variants, with length bounds $\ell_h$ for $h < V$ (`BatchShapes.longest`), as follows. Let $i(p)$ be the position that $p$ gives in the list of indices (`HolographicIOP`). For each $h < V$ there is $h' < V$ with
$$\begin{array}{l} \ell_{h'} = \ell_h \ \wedge\ \forall (\Phi, \mathsf{Pvb}) \in \mathcal R\ \forall x, p, u : \\ \quad i(p) = h' \Rightarrow \mathsf{Pvb}(x, p, u). \end{array}$$
Some name $\nu'$ that isn't restricted has the protocol claim of $\nu$. If this claim has $m$ declared lengths, the explicit verifiers ("The explicit verifiers (Lean)" of STATEMENTS.html) of $\nu$ and $\nu'$ agree on all inputs in which the number of the length variant is below $m$.
Let $\mathsf b$ be a proof bound (`ProofBound`), with $\mathsf b_{\mathsf{link}}$ renewals, that the proof bound of $P$ dominates. There is a simulator $\mathcal S$ (`StatefulSimulator`) such that the rest holds for all $(\Phi, \mathsf{Pvb}) \in \mathcal R$. Take the batch prover of $\Phi$ (`HolographicIOP.batchProver`) for $\mathsf b$ and valid requests (`ExplicitProtocol.IsValid`). Let $Z$ be this prover under the condition (`StatefulProver.restrictedTo`) that $\mathsf{Pvb}(x, p, u)$ holds at each batch step, for its secrets $x$, the batch layout $p$ and the list $u$ of all requests of the batch.
$Z$ has the query bounds $2^{66}$ and $2^{55}$ (`StatefulProver.QueryBound`). Let $\mathcal I$ be the indexer of $\Pi$ (`HolographicIOP.generateKeys`). For each hash function $H$, the keys $K = \mathcal I^H$ and all secrets $x$, the disclosed proofs pass (`HolographicIOP.DisclosedPass`) in every possible execution of $Z$ (`StatefulProver.possibleRuns`).
For the pairs $(N, e)$ of a number and an error in `HoldsWithBatchErrors` at $\mathsf b_{\mathsf{link}}$ renewals, $Z$ has zero knowledge (`StatefulProver.IsZeroKnowledge`) by $\mathcal S$ under $\mathcal I$, with the error $e$ up to $2^{64}$ queries and $N$ steps (`errorUpTo`). -/
theorem restrictedProversAreCompleteAndZeroKnowledge
    (files : AuxiliaryFiles) (name : ProtocolName) :
    name.IsRestricted →
    let P := publishedProtocols files name
    let restricted := (restrictedProvers files name).provers
    let Narrow := (restrictedProvers files name).Narrow
    ((∃ H ∈ restricted, ∀ x p requests,
        Narrow x p requests → H.Provable x p requests) ∧
      ∃ w, ∀ g p requests, Narrow (w, g) p requests) ∧
    (∃ shapes, P.FormsBatches shapes ∧ ∀ i < shapes.variants,
      ∃ j < shapes.variants, shapes.longest j = shapes.longest i ∧
        ∀ H ∈ restricted,
        ∀ x p requests, P.iop.indexOf p = j → H.Provable x p requests) ∧
    (∃ other : ProtocolName, ¬ other.IsRestricted ∧ other.claim = name.claim ∧
      ∀ i < name.claim.lengthsAndBatchSizes.length,
        explicitVerifier files other i = explicitVerifier files name i) ∧
    ∀ bound, name.claim.bound.Covers bound →
    ∃ simulator : StatefulSimulator _ _ (DisclosedStep P.iop) _,
      ∀ H ∈ restricted,
      let OnProvable x (_ : List (DisclosedStep P.iop)) step requests :=
        ∀ p disclosed, step = .prove p disclosed → H.Provable x p requests
      let Z := (P.iop.batchProver P.IsValid H.toProvers
        bound).restrictedTo OnProvable
      (Z.QueryBound (2 ^ 66) (2 ^ 55) ∧
        ∀ hash x published steps, let keys := P.iop.generateKeys.evaluate hash
          (published, steps) ∈ Z.possibleRuns hash keys x →
          P.iop.DisclosedPass x hash keys published steps) ∧
      let Hidden (steps : ℕ) error := Z.IsZeroKnowledge P.iop.generateKeys
        simulator (errorUpTo steps error)
      HoldsWithBatchErrors Hidden bound.links := by
  with_reducible_and_instances exact @Bridge.restrictedProversAreCompleteAndZeroKnowledge files name

end Statements.Surface
