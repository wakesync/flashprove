-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.LinkedBoxes
import Proofs.Earlier.Page.PublishedGamesJoint
import Proofs.Family.PublishedGamesJoint
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements

/-! **Batch provers on one commitment to weights are complete and zero knowledge.** Let $P_0,\dots,P_l$ be published protocols with IOPs $\Pi_i$ and chosen proof bounds $\mathsf b_i$ that run together (`Published.RunTogether`). Then they have the same commitment number for the weights (`ProtocolClaim`). Let $\mathcal J(X)$ be the specified joint provers (`PublishedProtocols`) for a set $X$ of joint secrets $x=(x_i)_{i\le l}$. For all $i$ and weights $w$ of $\Pi_i$,
$$\exists\,w_0,\dots,w_l:\ w_i=w\ \wedge\ \mathcal J\big(\{x:\forall j,\ x_j\text{ has weights }w_j\}\big)\ne\emptyset.$$
For one simulator $\mathcal S$, the rest holds for all $X$ and $J\in\mathcal J(X)$.
Let $\mathcal I$ run the indexers of the $\Pi_i$ (`HolographicProtocol.generateKeys`) in turn (`allIndexers`). Let $Z$ be the joint batch prover (`jointProver`) of $J$, $X$ and the $\mathsf b_i$, for valid requests (`ExplicitProtocol.IsValid`). For every $H$, every session $S$ with $Z$ on secrets $x$, and every $i$,
$$K=\mathcal I^H\ne\bot\ \wedge\ v\in\operatorname{supp}\mathsf{Real}^H(S,K)\implies C_i=C_0\ \wedge\ \mathsf{Pass}^H_{\Pi_i}(x_i,K_i,v_i).$$
Here batch prover $i$ publishes the commitment $C_i$ to weights, $v_i$ keeps of $v$ its publication and its own proving steps (`stepOf`), and $\mathsf{Pass}$ is `HolographicProtocol.DisclosedPass`.
Let $m=\sum_i(\mathsf b_{i,\mathsf{link}}+1)$, the most working copies of the weights that the bounds allow. For each $N$ as in `StepCount`, $Z$ has zero knowledge (`StatefulProver.IsZeroKnowledge`) by $\mathcal S$ under $\mathcal I$, for $N$ proving steps in all, with error $\zeta(t, t', k) = 9 (m + 1) N / 2^{160}$ up to $2^{64}$ queries (`upTo64`). -/
theorem jointProversAreCompleteAndZeroKnowledge
    (files : AuxiliaryFiles) {last : ℕ}
    (name : Fin (last + 1) → Published) (chosen) :
    Published.RunTogether name chosen →
    let protocol i := (publishedProtocols files).protocol (name i)
    let P i := (protocol i).iop
    (∀ i, (name i).claim.commitments.weights =
      (name 0).claim.commitments.weights) ∧
    (∀ i w, ∃ weights : ∀ j, (P j).Weights, weights i = w ∧
      ((publishedProtocols files).jointProvers name
        {x | ∀ j, (x j).weights = weights j}).Nonempty) ∧
    ∃ simulator, ∀ secrets,
    ∀ J ∈ (publishedProtocols files).jointProvers name secrets,
      let indexer i := (P i).generateKeys
      let index := allIndexers indexer
      let IsValid i := (protocol i).IsValid
      let Z := jointProver P IsValid chosen J secrets
      let own (i) : (Σ j, DisclosedStep (P j)) × StepAnswer →
          Option (DisclosedStep (P i) × StepAnswer)
        | (y, response) => do pure (← stepOf i y, response)
      (∀ hash, ∀ keys ∈ index.evaluate hash, ∀ t k (session : Z.Session t k),
      ∀ view ∈ ((session.real keys).run hash).support, ∀ i,
        (view.key i).commitment = (view.key 0).commitment ∧
        (P i).DisclosedPass (session.secrets.val i) hash
          (keys i).commitKeys (keys i).indexKey
          { key := view.key i, proofs := view.proofs.filterMap (own i) }) ∧
      let copies := ∑ i, ((chosen i).links + 1)
      ∀ steps : StepCount, Z.IsZeroKnowledge index simulator steps
        (upTo64 (9 * (copies + 1) * (steps : ℕ) / 2 ^ 160)) := by
  with_reducible_and_instances exact @Bridged.jointProversAreCompleteAndZeroKnowledge _ files last name chosen

/-! **Batch provers on one commitment to weights can start at any time in a session.** Let $P_0, \dots, P_l$ be published protocols with chosen proof bounds $\mathsf b_i$ that run together (`Published.RunTogether`). There is one simulator $\mathcal S$ such that the following holds for each set of joint secrets, all specified joint provers for it (`PublishedProtocols`), and their staggered batch prover $Z$ (`staggeredProver`) for valid requests (`ExplicitProtocol.IsValid`).
Let $\mathcal I$ run all indexers (`allIndexers`). Let $K = (K_i)_i = \mathcal I^H \ne \bot$ and $v \in \operatorname{supp} \mathsf{Real}^H(S, K)$ for any $H$ and session $S$ with $Z$ (`StatefulProver.Session.real`). There are publications $(C_i, \Psi_i)$ (`Publication`) for all $i \le l$, started or not, such that for all $i$:

- $C_i = C_0$.
- $\Psi_i$ has the commit keys of $K_i$, and passes its check (`HolographicProtocol.checkPublished`) under $C_i$ and its own commitment to the safeguard.
- In $v$, the proof for each instance with number $i$ has the publication $(C_i, \Psi_i)$. At a start step the step response (`StepAnswer`) is $(\Psi_i, ())$.
- In the view with $(C_i, \Psi_i)$ and the proving steps of $i$ in $v$ alone (`stepOf`), the disclosed proofs pass (`HolographicProtocol.DisclosedPass`) for $K_i$ and the secrets of $i$.
Let $m = \sum_i (\mathsf b_{i,\mathsf{link}} + 1)$, the number of working copies of the weights. For each bound $N$ (`StepCount`) on start steps and proving steps together, $Z$ has zero knowledge by $\mathcal S$ for $\mathcal I$ and $N$ proofs (`StatefulProver.IsZeroKnowledge`), with error $\zeta(t, t', k) = 9 (m + 1) N / 2^{160}$ up to $2^{64}$ queries (`upTo64`). -/
theorem staggeredProversAreCompleteAndZeroKnowledge
    (files : AuxiliaryFiles) {last : ℕ}
    (name : Fin (last + 1) → Published) (chosen) :
    Published.RunTogether name chosen →
    let P i := (publishedProtocols files).protocol (name i)
    let iop i := (P i).iop
    let IsValid i := (P i).IsValid
    let indexer i := (iop i).generateKeys
    ∃ simulator, ∀ secrets,
    ∀ J ∈ (publishedProtocols files).jointProvers name secrets,
      let Z := staggeredProver iop IsValid chosen J secrets
      let index := allIndexers indexer
      let own (i) : (Fin (last + 1) ⊕ Σ j, DisclosedStep (iop j)) ×
          Publication × StepAnswer →
          Option (DisclosedStep (iop i) × StepAnswer)
        | (y, _, response) => do pure (← stepOf i (← y.getRight?), response)
      (∀ hash, ∀ keys ∈ index.evaluate hash, ∀ t k (session : Z.Session t k),
      ∀ view ∈ ((session.real keys).run hash).support,
      ∃ published : _ → Publication, ∀ i, let (C, strings) := published i
        C = (published 0).commitment ∧
        (strings.weights.key, strings.safeguard.key) = (keys i).commitKeys ∧
        ((iop i).checkPublished (C, strings.safeguardCommitment)
          strings).evaluate hash = true ∧
        (∀ a, (.inl i, a) ∈ view.proofs → a = (published i, strings, [])) ∧
        (∀ step shown response,
          (.inr ⟨i, step⟩, shown, response) ∈ view.proofs →
            shown = published i) ∧
        (iop i).DisclosedPass (session.secrets.val i) hash
          (keys i).commitKeys (keys i).indexKey
          { key := published i, proofs := view.proofs.filterMap (own i) }) ∧
      let copies := ∑ i, ((chosen i).links + 1)
      ∀ steps : StepCount, Z.IsZeroKnowledge index simulator steps
        (upTo64 (9 * (copies + 1) * (steps : ℕ) / 2 ^ 160)) := by
  with_reducible_and_instances exact @Bridged.staggeredProversAreCompleteAndZeroKnowledge files last name chosen

/-! **Joint batch provers with delayed disclosure are zero knowledge.** Let $P_0, \dots, P_l$ be published protocols with chosen proof bounds $\mathsf b_i$ that run together (`Published.RunTogether`). There is a simulator $\mathcal S$, whose algorithm at a proving step doesn't depend on the batch number, such that we have this for each set $X$ of joint secrets and all specified joint provers for it (`PublishedProtocols`). Let $Z$ be their joint batch prover (`jointProver`) for $X$, the $\mathsf b_i$ and valid requests (`ExplicitProtocol.IsValid`).
Divide an instance $(i, y)$ into $\big((i, c(y)), \iota(y)\big)$ (`DisclosedStep.read`). Divide a step response (`StepAnswer`) into $\Psi$ and its pairs of client string and opening.
Let $m = \sum_i (\mathsf b_{i, \mathsf{link}} + 1)$, the most working copies of the weights that the bounds allow. Let $N$ be as in `StepCount`, and $Z'$ be $Z$ with delayed disclosure for $N$ proving steps (`StatefulProver.disclosingLater`). Then $Z'$ has zero knowledge (`StatefulProver.IsZeroKnowledge`) by $\mathcal S$ under the keys of all indexers (`allIndexers`), for every number of instructions, with error $\zeta(t, t', k) = 9 (m + 1) N / 2^{160}$ up to $2^{64}$ queries (`upTo64`). -/
theorem jointProversMayDiscloseLater
    (files : AuxiliaryFiles) {last : ℕ}
    (name : Fin (last + 1) → Published) (chosen) :
    Published.RunTogether name chosen →
    let P i := (publishedProtocols files).protocol (name i)
    let iop i := (P i).iop
    let IsValid i := (P i).IsValid
    let indexer i := (iop i).generateKeys
    let ProvingStep := Σ i, DisclosedStep (iop i)
    ∃ simulator : StatefulSimulator _ _
        (ProvingStep × ℕ ⊕ ℕ × ℕ × ProofRequest) _,
      (∀ state step number number', let S := simulator.simulateProof state
        S (.inl (step, number)) = S (.inl (step, number'))) ∧
      ∀ secrets,
      ∀ J ∈ (publishedProtocols files).jointProvers name secrets,
      let Z := jointProver iop IsValid chosen J secrets
      let read : ProvingStep → Divided ProvingStep (ℕ × ProofRequest)
        | ⟨i, step⟩ => (⟨i, step.read.common⟩, step.read.items)
      let copies := ∑ i, ((chosen i).links + 1)
      ∀ (steps : StepCount) instructions,
        (Z.disclosingLater read id steps).IsZeroKnowledge
          (allIndexers indexer) simulator instructions
          (upTo64 (9 * (copies + 1) * (steps : ℕ) / 2 ^ 160)) := by
  with_reducible_and_instances exact @Bridged.jointProversMayDiscloseLater files last name chosen

/-! **Batch provers on one commitment to weights may open slots.** Let $P_0, \dots, P_l$ be published protocols with chosen proof bounds that run together (`Published.RunTogether`), and let $\mathcal I$ run the indexers of their IOPs in turn (`allIndexers`). There is one simulator $\mathcal S$ such that the following holds, for all specified joint provers for a set of joint secrets (`PublishedProtocols`). Let $Z$ be the joint batch prover (`jointProver`) for valid requests (`ExplicitProtocol.IsValid`) with opened slots (`StatefulProver.openingSlots`), with proving steps extended as in `DisclosedStep.disclosing`.
Take any $H$, keys $(K_i)_i = \mathcal I^H \ne \bot$, session $S$ with $Z$ and view $v \in \operatorname{supp} \mathsf{Real}^H(S, (K_i)_i)$ of a real execution. Let batch prover $i$ publish the commitment $C_i$ to weights. For all $i \le l$, $C_i = C_0$ and the proving steps of $i$ in $v$ (`stepOf`) pass (`HolographicProtocol.OpenedPass`) for $K_i$ and its secrets.
Let $\mathsf b_{i,\mathsf{link}}$ be the chosen numbers of link proofs and $m = \sum_{i \le l} (\mathsf b_{i,\mathsf{link}} + 1)$. For each bound $N$ (`StepCount`), $Z$ has zero knowledge by $\mathcal S$ under $\mathcal I$ (`StatefulProver.IsZeroKnowledge`) within $N$ proving steps, with error $\zeta(t, t', k) = 9 (m + 1) N / 2^{160}$ up to $2^{64}$ queries (`upTo64`). -/
theorem jointProversMayOpenSlots
    (files : AuxiliaryFiles) {last : ℕ}
    (name : Fin (last + 1) → Published) (chosen : _ → ChosenProofBound)
    (together : Published.RunTogether name chosen) :
    let protocol i := (publishedProtocols files).protocol (name i)
    let P i := (protocol i).iop
    ∃ simulator, ∀ secrets,
    ∀ J ∈ (publishedProtocols files).jointProvers name secrets,
      let indexer i := (P i).generateKeys
      let index := allIndexers indexer
      let IsValid i := (protocol i).IsValid
      let ProvingStep := Σ i, DisclosedStep (P i)
      let disclosing : ProvingStep → List (ℕ × ProofRequest) → ProvingStep
        | ⟨i, step⟩, more => ⟨i, step.disclosing more⟩
      let Z :=
        (jointProver P IsValid chosen J secrets).openingSlots id disclosing
      let Response := StepAnswer × List Bytes
      let own (i) : (ProvingStep × List (ℕ × ℕ)) × Response →
          Option ((DisclosedStep (P i) × List (ℕ × ℕ)) × Response)
        | ((y, opened), response) => do pure ((← stepOf i y, opened), response)
      (∀ hash, ∀ keys ∈ index.evaluate hash, ∀ t k (session : Z.Session t k),
      ∀ view ∈ ((session.real keys).run hash).support, ∀ i,
        (view.key i).commitment = (view.key 0).commitment ∧
        (P i).OpenedPass (session.secrets.val i) hash (keys i) (view.key i)
          (view.proofs.filterMap (own i))) ∧
      let copies : ℕ := ∑ i, ((chosen i).links + 1)
      ∀ steps : StepCount, Z.IsZeroKnowledge index simulator steps
        (upTo64 (9 * (copies + 1) * (steps : ℕ) / 2 ^ 160)) := by
  with_reducible_and_instances exact @Bridged.jointProversMayOpenSlots files last name chosen together

/-! **Query bounds of batch provers.** For each published protocol, every batch prover $Z$ of specified provers (`HolographicProtocol.batchProver`) has the query bounds $2^{66}$ and $2^{55}$ (`StatefulProver.QueryBound`):
$$\mathsf q(Z.\mathsf{Start}(K, x)) \le 2^{66}, \qquad \mathsf q(Z.\mathsf{Prove}(K, \mathsf{st}, y, u)) \le 2^{55}.$$
Take published protocols and chosen proof bounds $\mathsf b_i$ that run together (`Published.RunTogether`). Their indexers make at most $2^{71}$ queries in all (`allIndexers`). Take specified joint provers for a set $X$ of joint secrets (`PublishedProtocols`). With $X$ and the $\mathsf b_i$, the query bounds are $2^{66}$ and $2^{55}$ for each of their joint batch provers (`jointProver`), and $0$ and $2^{56}$ for each staggered batch prover (`staggeredProver`). -/
theorem batchProversHaveQueryBounds
    (files : AuxiliaryFiles) :
    (∀ name, let P := (publishedProtocols files).protocol name
      ∀ x ∈ P.provers, ∀ IsValid chosen secrets,
        (P.iop.batchProver IsValid x.provers chosen secrets).QueryBound
          (2 ^ 66) (2 ^ 55)) ∧
    ∀ last (name : Fin (last + 1) → Published) chosen,
      Published.RunTogether name chosen →
      let P i := ((publishedProtocols files).protocol (name i)).iop
      let indexer i := (P i).generateKeys
      (allIndexers indexer).toRandomized.QueryBound (2 ^ 71) ∧
      ∀ secrets,
      ∀ J ∈ (publishedProtocols files).jointProvers name secrets, ∀ IsValid,
        (jointProver P IsValid chosen J secrets).QueryBound
          (2 ^ 66) (2 ^ 55) ∧
        (staggeredProver P IsValid chosen J secrets).QueryBound
          0 (2 ^ 56) := by
  with_reducible_and_instances exact @Bridged.batchProversHaveQueryBounds _ files

/-! **Batches and same-weights proofs on shared commitments are complete and zero knowledge.** Let $\Xi_i, \mathsf b_i, d_i, d'_i$ for $i \le l$ run together, with served protocols $P_i$ and $m$ working copies (`PublishedSameWeights.RunTogether`).
All indexers of the $P_i$ (`allIndexers`) form $\mathcal I$, with $\mathsf q(\mathcal I) \le 2^{60}$. Let $\mathcal J(X)$ be the specified linked provers ("The linked provers" of STATEMENTS.html) for a set $X$ of secrets $(x, g^\star)$, $x = (w_j, g_j)_j$. They draw shared randomness and random tapes (`HonestProvers.DrawWithoutQueries`), and run $\mathsf D$ and $\mathsf D_i$, without queries.
Let $X^\circ = \{z : \mathcal J(\{z\}) \ne \emptyset\}$. Each $(w, g)$ in the domain of $\Xi_0$ has an $x$ with $(x, g) \in X^\circ$. For all $i$, weights $w$ of $P_i$, $F \subseteq \{0, \dots, l\}$ on which $j \mapsto d'_j$ is injective, and safeguards $\hat g_j$ of $P_j$, $j \in F$,
$$\exists (x, g^\star) \in X^\circ : w_i = w \wedge \forall j \in F : g_j = \hat g_j.$$
For one simulator $\mathcal S$, the rest holds for all $X$, $J \in \mathcal J(X)$ and the linked batch prover $Z$ (`linkedProver`) for valid requests (`ExplicitProtocol.IsValid`).
$Z$ has the query bounds $0$ and $2^{56}$ (`StatefulProver.QueryBound`). For $H, K, S, v$ as in `staggeredProversAreCompleteAndZeroKnowledge`, there are $(C_i, \Psi_i)$ as there, with $C'_i$ in $\Psi_i$ and, in place of $C_i = C_0$,
$$d_i = d_j \Rightarrow C_i = C_j, \quad d'_i = d'_j \Rightarrow C'_i = C'_j.$$
There is one commitment $C^\star$ to the $g^\star$ of $S$ in the IOP of $\Xi_0$ (`HolographicProtocol.commitSafeguard`). Each same-weights step $i$ in $v$ has a proof $((C_i, \Psi_i), (\Psi, ((c, o))))$ with
$$\mathsf{Acc}_{\Xi_i}^H(C_i, C^\star, (p_i, r_\emptyset, \Psi[c], o)) = 1$$
(`ExplicitSameWeights.accepts`), for $p_i$ of $J$, the empty request $r_\emptyset$ and $\Psi$ with client string $c$.
For each $N$ (`StepCount`), $Z$ has zero knowledge by $\mathcal S$ for $\mathcal I$ and $N$ proofs (`StatefulProver.IsZeroKnowledge`), with error $\zeta(t, t', k) = (m + 1) N / 2^{156}$ up to $2^{64}$ queries (`upTo64`). -/
theorem linkedProversAreCompleteAndZeroKnowledge
    (files : AuxiliaryFiles) {last : ℕ}
    (name : Fin (last + 1) → PublishedSameWeights)
    (chosen : Fin (last + 1) → ChosenProofBound)
    (number : Fin (last + 1) → ForBoth ℕ) :
    PublishedSameWeights.RunTogether name chosen number →
    let copies := ∑ i, ((chosen i).links + 1)
    let P i := (publishedProtocols files).protocol (name i).claim.served
    let T i := sameWeightsProtocols files (name i)
    let iop i := (P i).iop
    let iop' i := (T i).iop
    let IsValid i := (P i).IsValid
    let indexer i := (iop i).generateKeys
    let index := allIndexers indexer
    let provers := (linkedProvers files name number).on
    (index.toRandomized.QueryBound (2 ^ 60) ∧
      ∀ secrets, ∀ H ∈ provers secrets, H.draw.QueryBound 0 ∧
        (∀ reference, (H.committer reference).QueryBound 0) ∧
        ∀ i, (H.provers i).DrawWithoutQueries ∧
          ∀ memory reference ρ,
            (H.onlineProver i memory reference ρ).QueryBound 0) ∧
    (∀ y ∈ (T 0).domain, ∃ x, (provers {(x, y.safeguard)}).Nonempty) ∧
    (let safeguardNumber j := (number j).safeguard
    ∀ i w (g : ∀ j, Option (iop j).Safeguard),
      Set.InjOn safeguardNumber {j | (g j).isSome} →
      ∃ x reference, (provers {(x, reference)}).Nonempty ∧
        (x i).weights = w ∧
        ∀ j, ∀ own ∈ g j, (x j).safeguard = own) ∧
    ∃ simulator, ∀ secrets, ∀ H ∈ provers secrets,
      let Z := linkedProver iop iop' IsValid chosen H secrets
      let ownStep (i : Fin (last + 1)) :
          ((Fin (last + 1) ⊕ Σ j, DisclosedStep (iop j)) ⊕ Fin (last + 1)) ×
            Publication × StepAnswer →
          Option (DisclosedStep (iop i) × StepAnswer)
        | (y, _, response) => do
          pure (← stepOf i (← (← y.getLeft?).getRight?), response)
      Z.QueryBound 0 (2 ^ 56) ∧
      (∀ hash, ∀ keys ∈ index.evaluate hash, ∀ t k (session : Z.Session t k),
      ∀ view ∈ ((session.real keys).run hash).support,
      ∀ x reference, session.secrets.val = (x, reference) →
      ∃ (published : _ → Publication) (C C' : ℕ → Commitment)
        (randomness : (iop' 0).safeguard.EncodingRandomness × Salts),
      ∀ i, let (own, strings) := published i
        (own, strings.safeguardCommitment) =
          (C (number i).weights, C' (number i).safeguard) ∧
        (strings.weights.key, strings.safeguard.key) = (keys i).commitKeys ∧
        ((iop i).checkPublished (own, strings.safeguardCommitment)
          strings).evaluate hash = true ∧
        (∀ a, (.inl (.inl i), a) ∈ view.proofs →
          a = (published i, strings, [])) ∧
        (∀ step shown response,
          (.inl (.inr ⟨i, step⟩), shown, response) ∈ view.proofs →
            shown = published i) ∧
        (iop i).DisclosedPass (x i) hash
          (keys i).commitKeys (keys i).indexKey
          { key := published i
            proofs := view.proofs.filterMap (ownStep i) } ∧
        let M := ((iop' 0).commitSafeguard reference randomness).evaluate hash
        ∀ a, (.inr i, a) ∈ view.proofs → ∃ strings slotString opening,
          a = (published i, strings, [(slotString, opening)]) ∧
          ((T i).accepts own M (H.batchLayout i, emptyRequest,
            { strings with slotString }, opening)).evaluate hash = true) ∧
      ∀ steps : StepCount, Z.IsZeroKnowledge index simulator steps
        (upTo64 ((copies + 1) * (steps : ℕ) / 2 ^ 156)) := by
  with_reducible_and_instances exact @Bridged.linkedProversAreCompleteAndZeroKnowledge files last name chosen number

/-! **Linked batch provers may disclose requests and safeguard bits later.** Let $\Xi_i, \mathsf b_i, d_i, d'_i$ for $i \le l$ run together, with served protocols $P_i$ and $m$ working copies (`PublishedSameWeights.RunTogether`). There is a simulator $\mathcal S$, whose algorithm at a proving step doesn't depend on the batch number, such that the rest holds for all sets of secrets, their specified linked provers ("The linked provers" of STATEMENTS.html) and all $N$ (`StepCount`).
Let $Z$ be the linked batch prover (`linkedProver`) for valid requests, disclosing requests and safeguard bits later, for $N$ of its instances (`StatefulProver.disclosingBitsLater`). Divide a step $(i, y)$ of a batch prover into $((i, c(y)), \iota(y))$ (`DisclosedStep.read`), a start or same-weights step $y$ into $(y, ())$, and a proof $(\mathsf{pub}, (\Psi, L))$ into $((\mathsf{pub}, \Psi), L)$.
Let $\mathcal I$ run all indexers of the $P_i$, $K = (K_i)_i = \mathcal I^H \ne \bot$ and $v \in \operatorname{supp} \mathsf{Real}^H(S, K)$ for any $H$ and session $S$ with $Z$. Let $v$ have a disclosure instruction $(a, (j, \beta))$ for bits, answered with $(\cdot, L)$. Then $L = (((), o))$, and the proving step at position $a$ and its answer have common components $(i, (p, ()))$ and $((C, \Psi'), \Psi)$ with
$$\mathsf{Chk}_i^H(C, C', (j, \beta, o), (p, \mathsf{ik}_p, \Psi)) = 1.$$
Here $C'$ is in $\Psi$, $\mathsf{ik}_p$ in $K_i$, and $\mathsf{Chk}_i$ decides the check of $P_i$ without prompt and output (`HolographicProtocol.checkWithoutMessages`).
$Z$ has zero knowledge by $\mathcal S$ for $\mathcal I$ and any number of instructions (`StatefulProver.IsZeroKnowledge`), with error $\zeta(t, t', k) = (m + 1) N / 2^{156}$ up to $2^{64}$ queries (`upTo64`). -/
theorem linkedProversMayDiscloseLater
    (files : AuxiliaryFiles) {last : ℕ}
    (name : Fin (last + 1) → PublishedSameWeights)
    (chosen : Fin (last + 1) → ChosenProofBound)
    (number : Fin (last + 1) → ForBoth ℕ) :
    PublishedSameWeights.RunTogether name chosen number →
    let copies := ∑ i, ((chosen i).links + 1)
    let P i := (publishedProtocols files).protocol (name i).claim.served
    let T i := sameWeightsProtocols files (name i)
    let iop i := (P i).iop
    let iop' i := (T i).iop
    let IsValid i := (P i).IsValid
    let indexer i := (iop i).generateKeys
    let index := allIndexers indexer
    ∃ simulator : StatefulSimulator _ _ (_ × ℕ ⊕ _) _,
      (∀ state step batch batch', let S := simulator.simulateProof state
        S (.inl (step, batch)) = S (.inl (step, batch'))) ∧
      ∀ secrets,
      ∀ H ∈ (linkedProvers files name number).on secrets,
      ∀ steps : StepCount,
      let Step := (Fin (last + 1) ⊕ Σ i, DisclosedStep (iop i)) ⊕ Fin (last + 1)
      let Common := Publication × ProofStrings
      let read : Step → Divided Step (ℕ × ProofRequest)
        | .inl (.inr ⟨i, step⟩) =>
          (.inl (.inr ⟨i, step.read.common⟩), step.read.items)
        | step => (step, [])
      let split : Publication × StepAnswer → Divided Common (Bytes × Bytes)
        | (shown, strings, own) => ((shown, strings), own)
      let Z := (linkedProver iop iop' IsValid chosen H
        secrets).disclosingBitsLater read split steps
      let provingStep : (Step × ℕ ⊕ ℕ × ℕ × (ProofRequest ⊕ ℕ)) ×
          Option Common × List (Bytes × Bytes) → Option (Step × Option Common)
        | (.inl (step, _), common, _) => some (step, common)
        | (.inr _, _) => none
      (∀ hash, ∀ keys ∈ index.evaluate hash, ∀ t k (session : Z.Session t k),
      ∀ view ∈ ((session.real keys).run hash).support,
      let proved := view.proofs.filterMap provingStep
      ∀ position slot bits common own,
        (.inr (position, slot, .inr bits), common, own) ∈ view.proofs →
        ∃ i p shown strings opening, proved[position]? =
            some (.inl (.inr ⟨i, some (p, [])⟩), some (shown, strings)) ∧
          own = [([], opening)] ∧
          (decides ((iop i).checkWithoutMessages shown.commitment
            strings.safeguardCommitment ⟨slot, bits, opening⟩
            (p, (keys i).indexKey p, strings))).evaluate hash) ∧
      ∀ instructions, Z.IsZeroKnowledge index simulator instructions
        (upTo64 ((copies + 1) * (steps : ℕ) / 2 ^ 156)) := by
  with_reducible_and_instances exact @Bridged.linkedProversMayDiscloseLater files last name chosen number

/-! **Linked batch provers under published reference weights.** Let $\Xi_i, \mathsf b_i, d_i, d'_i$ for $i \le l$ run together, with served protocols $P_i$ and $m$ working copies (`PublishedSameWeights.RunTogether`). Let $\varrho$ be published randomness. For linked provers $J$ and a set $X$ of secrets, let $Z$ be the linked batch prover (`linkedProver`) for valid requests, and $Z'$ the one whose map $f$ runs $A$ with $\varrho$ (`PublishedRandomness.run`).
For all $J$, $X$, $H$, $K$ and $z \in X$ (`StatefulProver.possibleRuns`),
$$\mathsf{Exec}_{Z'}(H, K, z) \subseteq \mathsf{Exec}_Z(H, K, z).$$
If $Z$ has the query bounds $a$ and $b$, then $Z'$ has $a$ and $b + 2^{45}$.
Let $\mathcal J(X)$ be the specified linked provers ("The linked provers" of STATEMENTS.html), and $\mathsf D_J$ the algorithm of $J$ that draws the encoding prover. For all $X_0$, $J_0 \in \mathcal J(X_0)$ and $g^\star$ there is a simulator $\mathcal S$ such that, for all sets $Y$ of joint secrets, $X = Y \times \{g^\star\}$ and $\mathcal J' = \{J \in \mathcal J(X) : \mathsf D_J = \mathsf D_{J_0}\}$,
$$\mathcal J(X) \ne \emptyset \implies \mathcal J' \ne \emptyset.$$
Also, for all $J \in \mathcal J'$ and $N$ (`StepCount`), $Z'$ has zero knowledge by $\mathcal S$ under all indexers of the $P_i$ (`allIndexers`) for $N$ proofs (`StatefulProver.IsZeroKnowledge`), with error $\zeta(t, t', k) = (m + 1) N / 2^{156}$ up to $2^{64}$ queries (`upTo64`). -/
theorem linkedProversHideUnderPublishedReference
    (files : AuxiliaryFiles) {last : ℕ}
    (name : Fin (last + 1) → PublishedSameWeights)
    (chosen : Fin (last + 1) → ChosenProofBound)
    (number : Fin (last + 1) → ForBoth ℕ)
    (coins : PublishedRandomness) :
    PublishedSameWeights.RunTogether name chosen number →
    let copies := ∑ i, ((chosen i).links + 1)
    let P i := (publishedProtocols files).protocol (name i).claim.served
    let T i := sameWeightsProtocols files (name i)
    let iop i := (P i).iop
    let iop' i := (T i).iop
    let IsValid i := (P i).IsValid
    let indexer i := (iop i).generateKeys
    let index := allIndexers indexer
    let provers := (linkedProvers files name number).on
    let Z H secrets run := linkedProver iop iop' IsValid chosen H secrets run
    (∀ H secrets,
      (∀ hash keys x, (Z H secrets coins.run).possibleRuns hash keys x ⊆
        (Z H secrets id).possibleRuns hash keys x) ∧
      ∀ a b, (Z H secrets id).QueryBound a b →
        (Z H secrets coins.run).QueryBound a (b + 2 ^ 45)) ∧
    ∀ given, ∀ H₀ ∈ provers given, ∀ reference, ∃ simulator, ∀ own : Set _,
      let secrets := own ×ˢ ({reference} : Set _)
      let alike := {H ∈ provers secrets | H.committer ≍ H₀.committer}
      ((provers secrets).Nonempty → alike.Nonempty) ∧
      ∀ H ∈ alike, ∀ steps : StepCount,
        (Z H secrets coins.run).IsZeroKnowledge index simulator steps
          (upTo64 ((copies + 1) * (steps : ℕ) / 2 ^ 156)) := by
  with_reducible_and_instances exact @Bridged.linkedProversHideUnderPublishedReference files last name chosen number coins

end Statements
