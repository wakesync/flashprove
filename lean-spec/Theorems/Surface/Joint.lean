-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Surface.Code.JointBoxes
import Statements.Surface.Enforcing
import Proofs.Bridge.Uses
import Proofs.Bridge.Joint

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements.Surface

/-! **Batch provers on one commitment to weights are complete and zero knowledge.** Let $l \in \mathbb N$, and let $P_i$ for $i \le l$ be published protocols ("The published protocols" of STATEMENTS.html) with IOPs $\Pi_i$ and proof bounds $\mathsf b_i$, with $\mathsf b_{i,\mathsf{link}}$ renewals (`ProofBound`), that run together (`ProtocolName.RunTogether`). Let $\mathcal I$ run the indexers of the $\Pi_i$ (`HolographicIOP.generateKeys`) in order (`allKeys`), and let $m = \sum_i (\mathsf b_{i,\mathsf{link}} + 1)$, the most working copies of the weights that the bounds allow.
Let $\mathcal J(X)$ be the specified joint provers ("The joint provers" of STATEMENTS.html) for a set $X$ of joint secrets $x=(x_i)_{i\le l}$, with $x_i$ secrets of $\Pi_i$. For all $i\le l$ and weights $w$ of $\Pi_i$, there are weights $w_j$ of $\Pi_j$ for $j\le l$ with
$$w_i=w\ \wedge\ \mathcal J\big(\{x:\forall j,\ x_j\text{ has weights }w_j\}\big)\ne\emptyset.$$
For one simulator $\mathcal S$ (`StatefulSimulator`), the rest holds for all $X$, $J\in\mathcal J(X)$ and the joint batch prover $Z$ (`jointProver`) of $J$, $X$ and the $\mathsf b_i$, for valid requests (`ExplicitProtocol.IsValid`).
Take a hash function $H$, the keys $K=(K_i)_i=\mathcal I^H$, secrets $x \in X$, and a possible execution $((\mathsf{pub}_i)_i, L) \in \mathsf{Exec}_Z(H, K, x)$ (`StatefulProver.possibleRuns`). Let $C_i$ be the commitment to weights in $\mathsf{pub}_i$, and $L_i$ the list of the proving steps of $i$ in $L$ (`stepOf`) with their responses. With $\mathsf{Pass}$ as in `HolographicIOP.DisclosedPass`, for every $i$,
$$C_i=C_0\ \wedge\ \mathsf{Pass}^H_{\Pi_i}(x_i,K_i,\mathsf{pub}_i,L_i).$$
For each $N$ with $2^{22} \le N \le 2^{30}$ (`StepCount`), $Z$ has zero knowledge (`StatefulProver.IsZeroKnowledge`) by $\mathcal S$ under $\mathcal I$, with the error $9 (m + 1) N / 2^{160}$ up to $2^{64}$ queries and $N$ steps (`errorUpTo`). -/
theorem jointProversAreCompleteAndZeroKnowledge
    (files : AuxiliaryFiles) {last : ℕ}
    (name : Fin (last + 1) → ProtocolName) (bound) :
    ProtocolName.RunTogether name bound →
    let P i := publishedProtocols files (name i)
    let iop i := (P i).iop
    let IsValid i := (P i).IsValid
    let index := allKeys iop
    let copies := ∑ i, ((bound i).links + 1)
    (∀ i w, ∃ weights : ∀ j, (iop j).Weights, weights i = w ∧
      ((jointProvers files name).on
        {x | ∀ j, (x j).weights = weights j}).Nonempty) ∧
    ∃ simulator, ∀ secrets, ∀ J ∈ (jointProvers files name).on secrets,
      let Z := jointProver iop IsValid bound J secrets
      let own (i) : (Σ j, DisclosedStep (iop j)) × StepAnswer →
          Option (DisclosedStep (iop i) × StepAnswer)
        | (y, response) => do pure (← stepOf i y, response)
      (∀ hash x published steps, let keys := index.evaluate hash
        (published, steps) ∈ Z.possibleRuns hash keys x → ∀ i,
        (published i).weightsCommitment = (published 0).weightsCommitment ∧
        (iop i).DisclosedPass (x.val i) hash (keys i) (published i)
          (steps.filterMap (own i))) ∧
      ∀ steps : StepCount, Z.IsZeroKnowledge index simulator
        (errorUpTo (steps : ℕ) (9 * (copies + 1) * (steps : ℕ) / 2 ^ 160)) := by
  with_reducible_and_instances exact @Bridge.jointProversAreCompleteAndZeroKnowledge files last name bound

/-! **Each member can be committed on a shared commitment.** Let $l \in \mathbb N$, and let $P_j$ for $j \le l$ be published protocols ("The published protocols" of STATEMENTS.html) that run together with some proof bounds (`ProtocolName.RunTogether`). Let $s_j$ be the model class of $P_j$ (`ExplicitProtocol`), and $v_j$ the number of the model variant that its class definition names (`KL.Dsl.Spec`), counted from $0$, or $\bot$. For weights $w$ of $P_j$ and a model $M$ (`KL.Eval.LanguageModel`), write $w \rhd_j M$ if $w$ represents $M$ in $P_j$ (`ExplicitProtocol.Represents`). For each $i \le l$ and each member $M \in s_i$ (`KL.Eval.IsMember`) there are weights $w_j$ of $P_j$ for $j \le l$ such that some joint provers are specified ("The joint provers" of STATEMENTS.html) for the set of all $(w_j, g_j)_{j \le l}$ with any safeguards $g_j$, and the following holds for all $j$.

- $v_j = v_i \Rightarrow w_j \rhd_j M$.
- If $M$ is in bf16 and $v_i \ne 1$, the variant for long token sequences, then $w_j \rhd_j M'$ for a model $M'$ that differs from $M$ at most in its context length and its softmax rule (`KL.Eval.Bf16.variant`).
- $\exists M' \in s_j : w_j \rhd_j M'$. -/
theorem publishedSharedWeightsRepresentMembers
    (files : AuxiliaryFiles) {last : ℕ}
    (name : Fin (last + 1) → ProtocolName) (bound) :
    ProtocolName.RunTogether name bound →
    let P i := publishedProtocols files (name i)
    let variant i := (P i).modelClass.definition.proves
    ∀ i M, KL.Eval.IsMember (P i).spec M →
    ∃ weights : ∀ j, (P j).iop.Weights,
      ((jointProvers files name).on
        {x | ∀ j, (x j).weights = weights j}).Nonempty ∧ ∀ j,
      (variant j = variant i → (P j).Represents (weights j) M) ∧
      (∀ N, M = .bf16 N → variant i ≠ some 1 → ∃ context softmax,
        (P j).Represents (weights j)
          (.bf16 (KL.Eval.Bf16.variant N context softmax))) ∧
      ∃ M', KL.Eval.IsMember (P j).spec M' ∧
        (P j).Represents (weights j) M' := by
  with_reducible_and_instances exact @Bridge.publishedSharedWeightsRepresentMembers files last name bound

/-! **Batch provers on one commitment to weights can start at any time.** Let $l \in \mathbb N$, and let $P_i$ for $i \le l$ be published protocols ("The published protocols" of STATEMENTS.html) with IOPs $\Pi_i$ and proof bounds $\mathsf b_i$, with $\mathsf b_{i,\mathsf{link}}$ renewals (`ProofBound`), that run together (`ProtocolName.RunTogether`). Let $\mathcal I$ run the indexers of the $\Pi_i$ (`HolographicIOP.generateKeys`) in order (`allKeys`), and let $m = \sum_i (\mathsf b_{i,\mathsf{link}} + 1)$, the most working copies of the weights that the bounds allow. There is one simulator $\mathcal S$ (`StatefulSimulator`) such that the following holds for each set $X$ of joint secrets, all specified joint provers for it ("The joint provers" of STATEMENTS.html), and their staggered batch prover $Z$ (`staggeredProver`) for $X$, the $\mathsf b_i$ and valid requests (`ExplicitProtocol.IsValid`).
Take a hash function $H$, the keys $K = (K_i)_i = \mathcal I^H$, secrets $(x_i)_i \in X$, and the list $L$ of instances and proofs in a possible execution of $Z$ (`StatefulProver.possibleRuns`). There are publications $\mathsf{pub}_i$ (`Publication`), with commitments $C_i$ to weights, for all $i \le l$, started or not, such that for all $i$:

- $C_i = C_0$.
- $\mathsf{pub}_i$ and $L$ pass for $i$ (`StaggeredPass`) with $x_i$, $K_i$ and $H$.

For each $N$ with $2^{22} \le N \le 2^{30}$ (`StepCount`), which counts start steps and proving steps, $Z$ has zero knowledge (`StatefulProver.IsZeroKnowledge`) by $\mathcal S$ under $\mathcal I$, with the error $9 (m + 1) N / 2^{160}$ up to $2^{64}$ queries and $N$ steps (`errorUpTo`). -/
theorem staggeredProversAreCompleteAndZeroKnowledge
    (files : AuxiliaryFiles) {last : ℕ}
    (name : Fin (last + 1) → ProtocolName) (bound) :
    ProtocolName.RunTogether name bound →
    let P i := publishedProtocols files (name i)
    let iop i := (P i).iop
    let IsValid i := (P i).IsValid
    let index := allKeys iop
    let copies := ∑ i, ((bound i).links + 1)
    ∃ simulator, ∀ secrets, ∀ J ∈ (jointProvers files name).on secrets,
      let Z := staggeredProver iop IsValid bound J secrets
      (∀ hash x steps, let keys := index.evaluate hash
        ((), steps) ∈ Z.possibleRuns hash keys x →
        ∃ published : _ → Publication, ∀ i,
        (published i).weightsCommitment = (published 0).weightsCommitment ∧
        StaggeredPass iop i (x.val i) hash (keys i) (published i) steps) ∧
      ∀ steps : StepCount, Z.IsZeroKnowledge index simulator
        (errorUpTo (steps : ℕ) (9 * (copies + 1) * (steps : ℕ) / 2 ^ 160)) := by
  with_reducible_and_instances exact @Bridge.staggeredProversAreCompleteAndZeroKnowledge files last name bound

/-! **Joint batch provers with delayed disclosure are zero knowledge.** Let $l \in \mathbb N$, and let $P_i$ for $i \le l$ be published protocols ("The published protocols" of STATEMENTS.html) with IOPs $\Pi_i$ and proof bounds $\mathsf b_i$, with $\mathsf b_{i,\mathsf{link}}$ renewals (`ProofBound`), that run together (`ProtocolName.RunTogether`). Let $\mathcal I$ run the indexers of the $\Pi_i$ (`HolographicIOP.generateKeys`) in order (`allKeys`), and let $m = \sum_i (\mathsf b_{i,\mathsf{link}} + 1)$, the most working copies of the weights that the bounds allow.
There is a simulator $\mathcal S$ (`StatefulSimulator`), whose algorithm at a proving step doesn't depend on the batch number (`StatefulProver.disclosingLater`), such that the following holds.
Take a set $X$ of joint secrets, specified joint provers for it ("The joint provers" of STATEMENTS.html), and their joint batch prover $Z$ (`jointProver`) for $X$, the $\mathsf b_i$ and valid requests (`ExplicitProtocol.IsValid`). Let $c(y)$ and $\iota(y)$ be the common component and the disclosable items of a proving step $y$ (`DisclosedStep.read`). Divide an instance $(i, y)$, a step of $P_i$, into $\big((i, c(y)), \iota(y)\big)$, and a step response (`Publication`) into its commitment with its proof-string tuple, and its slot proofs. For each $N$ with $2^{22} \le N \le 2^{30}$ (`StepCount`), $Z$ with delayed disclosure for $N$ proving steps has zero knowledge (`StatefulProver.IsZeroKnowledge`) by $\mathcal S$ under $\mathcal I$, with the error $9 (m + 1) N / 2^{160}$ up to $2^{64}$ queries and any number of instructions (`errorUpTo`). -/
theorem jointProversMayDiscloseLater
    (files : AuxiliaryFiles) {last : ℕ}
    (name : Fin (last + 1) → ProtocolName) (bound) :
    ProtocolName.RunTogether name bound →
    let P i := publishedProtocols files (name i)
    let iop i := (P i).iop
    let IsValid i := (P i).IsValid
    let index := allKeys iop
    let copies := ∑ i, ((bound i).links + 1)
    let Step := Σ i, DisclosedStep (iop i)
    ∃ simulator : StatefulSimulator _ _
        (Step × ℕ ⊕ ℕ × ℕ × ProofRequest) _,
      (∀ state step number number', let S := simulator.simulateProof state
        S (.inl (step, number)) = S (.inl (step, number'))) ∧
      ∀ secrets, ∀ J ∈ (jointProvers files name).on secrets,
      let Z := jointProver iop IsValid bound J secrets
      let read : Step → Divided Step (ℕ × ProofRequest)
        | ⟨i, step⟩ => (⟨i, step.read.common⟩, step.read.items)
      ∀ steps : StepCount,
        (Z.disclosingLater read id steps).IsZeroKnowledge index simulator
          (errorUpTo ⊤ (9 * (copies + 1) * (steps : ℕ) / 2 ^ 160)) := by
  with_reducible_and_instances exact @Bridge.jointProversMayDiscloseLater files last name bound

/-! **Batch provers on one commitment to weights may open slots.** Let $l \in \mathbb N$, and let $P_i$ for $i \le l$ be published protocols ("The published protocols" of STATEMENTS.html) with IOPs $\Pi_i$ and proof bounds $\mathsf b_i$, with $\mathsf b_{i,\mathsf{link}}$ renewals (`ProofBound`), that run together (`ProtocolName.RunTogether`). Let $\mathcal I$ run the indexers of the $\Pi_i$ (`HolographicIOP.generateKeys`) in order (`allKeys`), and let $m = \sum_i (\mathsf b_{i,\mathsf{link}} + 1)$, the most working copies of the weights that the bounds allow. There is one simulator $\mathcal S$ (`StatefulSimulator`) such that the following holds for each set $X$ of joint secrets and all specified joint provers for it ("The joint provers" of STATEMENTS.html). Let $Z$ be their joint batch prover (`jointProver`) for $X$, the $\mathsf b_i$ and valid requests (`ExplicitProtocol.IsValid`), with opened slots (`StatefulProver.openingSlots`), where a witness is its own list of requests and proving steps are extended as in `DisclosedStep.disclosing`.
Take a hash function $H$, the keys $K = (K_i)_i = \mathcal I^H$, secrets $x = (x_i)_i \in X$, and a possible execution $((\mathsf{pub}_i)_i, L)$ of $Z$ (`StatefulProver.possibleRuns`). Let $C_i$ be the commitment to weights in $\mathsf{pub}_i$. For all $i \le l$, $C_i = C_0$, and the proving steps of $i$ in $L$ (`stepOf`), with their opened slots and responses, pass (`HolographicIOP.OpenedPass`) under $H$ for $x_i$, $K_i$ and $\mathsf{pub}_i$.
For each $N$ with $2^{22} \le N \le 2^{30}$ (`StepCount`), $Z$ has zero knowledge (`StatefulProver.IsZeroKnowledge`) by $\mathcal S$ under $\mathcal I$, with the error $9 (m + 1) N / 2^{160}$ up to $2^{64}$ queries and $N$ steps (`errorUpTo`). -/
theorem jointProversMayOpenSlots
    (files : AuxiliaryFiles) {last : ℕ}
    (name : Fin (last + 1) → ProtocolName) (bound) :
    ProtocolName.RunTogether name bound →
    let P i := publishedProtocols files (name i)
    let iop i := (P i).iop
    let IsValid i := (P i).IsValid
    let index := allKeys iop
    let copies := ∑ i, ((bound i).links + 1)
    ∃ simulator, ∀ secrets, ∀ J ∈ (jointProvers files name).on secrets,
      let Step := Σ i, DisclosedStep (iop i)
      let disclosing : Step → List (ℕ × ProofRequest) → Step
        | ⟨i, step⟩, more => ⟨i, step.disclosing more⟩
      let Z :=
        (jointProver iop IsValid bound J secrets).openingSlots id disclosing
      let Response := StepAnswer × List Bytes
      let own (i) : (Step × List (ℕ × ℕ)) × Response →
          Option ((DisclosedStep (iop i) × List (ℕ × ℕ)) × Response)
        | ((y, opened), response) => do pure ((← stepOf i y, opened), response)
      (∀ hash x published steps, let keys := index.evaluate hash
        (published, steps) ∈ Z.possibleRuns hash keys x → ∀ i,
        (published i).weightsCommitment = (published 0).weightsCommitment ∧
        (iop i).OpenedPass (x.val i) hash (keys i) (published i)
          (steps.filterMap (own i))) ∧
      ∀ steps : StepCount, Z.IsZeroKnowledge index simulator
        (errorUpTo (steps : ℕ) (9 * (copies + 1) * (steps : ℕ) / 2 ^ 160)) := by
  with_reducible_and_instances exact @Bridge.jointProversMayOpenSlots files last name bound

/-! **Query bounds of batch provers.** For each published protocol ("The published protocols" of STATEMENTS.html), every batch prover (`HolographicIOP.batchProver`) of specified provers, for any condition on requests and any proof bound, has the query bounds $2^{66}$ and $2^{55}$ (`StatefulProver.QueryBound`).
Take published protocols with proof bounds that run together (`ProtocolName.RunTogether`). Their indexers (`HolographicIOP.generateKeys`), run in order (`allKeys`), make at most $2^{71}$ queries. Take specified joint provers for a set of joint secrets ("The joint provers" of STATEMENTS.html), and any conditions on requests. With this set and these proof bounds, the query bounds are $2^{66}$ and $2^{55}$ for their joint batch prover (`jointProver`), and $0$ and $2^{56}$ for their staggered batch prover (`staggeredProver`). -/
theorem batchProversHaveQueryBounds (files : AuxiliaryFiles) :
    (∀ name, let P := publishedProtocols files name
      ∀ H ∈ P.provers, ∀ IsValid bound,
        (P.iop.batchProver IsValid H bound).QueryBound (2 ^ 66) (2 ^ 55)) ∧
    ∀ last (name : Fin (last + 1) → ProtocolName) bound,
      ProtocolName.RunTogether name bound →
      let iop i := (publishedProtocols files (name i)).iop
      (allKeys iop).toRandomized.QueryBound (2 ^ 71) ∧
      ∀ secrets, ∀ J ∈ (jointProvers files name).on secrets, ∀ IsValid,
        (jointProver iop IsValid bound J secrets).QueryBound
          (2 ^ 66) (2 ^ 55) ∧
        (staggeredProver iop IsValid bound J secrets).QueryBound
          0 (2 ^ 56) := by
  with_reducible_and_instances exact @Bridge.batchProversHaveQueryBounds files

/-! **Only renewal steps change the state of a prover.** Let $Z$ be a prover with a state (`StatefulProver`), with proving algorithm $Z.\mathsf{Prove}$, and let $\operatorname{supp}$ give the set of possible results of an algorithm. $Z$ _keeps its state_ outside a set $Y$ of instances if for all hash functions $H$, keys $K$, states $\mathsf{st}, \mathsf{st}'$, witnesses $u$, proofs $\pi$ and instances $y \notin Y$
$$(\pi, \mathsf{st}') \in \operatorname{supp} Z.\mathsf{Prove}^H(K, \mathsf{st}, y, u) \implies \mathsf{st}' = \mathsf{st}.$$
For an algorithm $A$, let $\overline A$ be $A$ without its results (`StatefulProver.precomputing`).
Every compiled prover of an IOP (`HolographicIOP.Provers.compile`), as a prover with a state (`BatchArgument.Prover.stateful`), keeps its state outside the set $Y$ of its renewal step alone (`ProvingStep`), for every proof bound, and meets the equation of the next row in place of the batch prover. If it has the query bound $t \in \mathbb{N}$ (`BatchArgument.Prover.QueryBound`), it has the query bounds $2 t$ and $t$ as a prover with a state (`StatefulProver.QueryBound`).
Every batch prover $Z$ (`HolographicIOP.batchProver`) keeps its state outside the set $Y$ of its renewal step alone (`DisclosedStep`). For all keys $K$, states $\mathsf{st}$, batch layouts $p$, witnesses $u$ and lists $D, D'$ of disclosed requests with their slots,
$$\overline{Z.\mathsf{Prove}(K, \mathsf{st}, (p, D), u)} = \overline{Z.\mathsf{Prove}(K, \mathsf{st}, (p, D'), u)}.$$
The same holds for every joint batch prover (`jointProver`), with the renewal steps of all its batch provers as $Y$, and for the batch steps of each. -/
theorem onlyRenewalStepsChangeProverStates :
    let Keeps {Keys Published Instance Proof : Type}
        (Z : StatefulProver Keys Published Instance Proof)
        (outside : Set Instance) : Prop :=
      ∀ hash keys state, ∀ x ∉ outside, ∀ u proof next, (proof, next) ∈
        ((Z.prove keys state x u).run hash).support → next = state
    (∀ (P : HolographicIOP) (H : P.Provers) (R : Relation)
        model constraints request bound,
      let prover : (P.compile (R := R) model constraints request).Prover :=
        H.compile
      let Z := prover.stateful bound
      Keeps Z {.renew} ∧ (∀ keys state p disclosed disclosed' u,
        discard (Z.prove keys state (.prove p disclosed) u) =
          discard (Z.prove keys state (.prove p disclosed') u)) ∧
      ∀ t, prover.QueryBound t → Z.QueryBound (2 * t) t) ∧
    (∀ (P : HolographicIOP) IsValid H bound,
      let Z := P.batchProver IsValid H bound
      Keeps Z {.renew} ∧ ∀ keys state p disclosed disclosed' u,
        discard (Z.prove keys state (.prove p disclosed) u) =
          discard (Z.prove keys state (.prove p disclosed') u)) ∧
    ∀ n (P : Fin n → HolographicIOP) IsValid bound J secrets,
      let Z := jointProver P IsValid bound J secrets
      Keeps Z {x | let ⟨_, step⟩ := x; step = .renew} ∧
      ∀ keys state i p disclosed disclosed' u,
        discard (Z.prove keys state ⟨i, .prove p disclosed⟩ u) =
          discard (Z.prove keys state ⟨i, .prove p disclosed'⟩ u) := by
  with_reducible_and_instances exact @Bridge.onlyRenewalStepsChangeProverStates

/-! **Joint and linked uses exist.** Let $\nu$ be the name of a published protocol (`ProtocolName`). Unless $\nu$ is restricted, it is one of names $\nu_0, \dots, \nu_l$, for some $l \in \mathbb N$, that run together (`ProtocolName.RunTogether`) with proof bounds (`ProofBound`) of at least one batch each. In any case, $\nu$ alone is in linked use (`ProtocolName.RunLinked`), with some numbers for its commitments and a proof bound of at least one batch and one renewal. -/
theorem jointAndLinkedUsesExist (name : ProtocolName) :
    (¬ name.IsRestricted → ∃ last names bound,
      ProtocolName.RunTogether (last := last) names bound ∧
      name ∈ Set.range names ∧ ∀ i, 0 < (bound i).batches) ∧
    ∃ bound number, ProtocolName.RunLinked ![name] ![bound] number ∧
      0 < bound.batches ∧ 0 < bound.links := by
  with_reducible_and_instances exact @Bridge.jointAndLinkedUsesExist name

end Statements.Surface
