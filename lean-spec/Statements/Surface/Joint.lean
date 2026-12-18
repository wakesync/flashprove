-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Surface.Batches
import Statements.Surface.Published
import Statements.Surface.Running

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements.Surface

/-! **The keys of several IOPs.** The indexers of IOPs $\Pi_0, \dots, \Pi_{n-1}$ (`HolographicIOP.generateKeys`) run in order (`allIndexers`) and return the keys of all. None of them refuses, so the empty keys, which stand for a refusal, are never returned. -/
def allKeys {n : ℕ} (P : Fin n → HolographicIOP) :
    DeterministicAlgorithm (∀ i, (P i).Keys) := do
  let indexer i := some <$> (P i).generateKeys
  let empty i : (P i).Keys :=
    { modelKey := {}, constraintsKey := {}
      proverKey _ := {}, verifierKey _ := {} }
  pure ((← allIndexers indexer).getD empty)

/-! **Joint provers.** Let $n \in \mathbb N$. _Joint provers_ for IOPs $\Pi_i$ with $i < n$ (`HolographicIOP`) consist of honest provers for each $\Pi_i$ (`HolographicIOP.Provers`), a randomized algorithm (`RandomizedAlgorithm`) that draws _shared randomness_ $\omega$, and for each $\omega$ and $i$ a map $f_{\omega, i}$. It takes a random tape and salts (`Salts`) for the commitments of $\Pi_i$ to another such pair. -/
structure JointProvers {n : ℕ} (P : Fin n → HolographicIOP) where
  provers : ∀ i, (P i).Provers
  Shared : Type
  draw : RandomizedAlgorithm Shared
  use : Shared → ∀ i, (provers i).Tape × Salts → (provers i).Tape × Salts

/-! **The steps of one prover.** Let $n \in \mathbb N$ provers be numbered, let $i, j < n$, and let $y$ be a step of the kind of prover $j$. The numbered step $(j, y)$ is a _step of_ $i$, namely $y$, if $j = i$. Otherwise the value is $\bot$. -/
def stepOf {n : ℕ} {Step : Fin n → Type} (i : Fin n) :
    (Σ j, Step j) → Option (Step i)
  | ⟨j, step⟩ => if same : j = i then some (same ▸ step) else none

/-! **Joint batch provers.** Let $n \in \mathbb N$, and let IOPs $\Pi_i$ for $i < n$ (`HolographicIOP`) be given, each with a condition for valid requests and a proof bound (`ProofBound`). Let $J$ be joint provers (`JointProvers`), with maps $f_{\omega, i}$ for shared randomness $\omega$. Let $X$ be a set of joint secrets $x = (x_i)_i$, with $x_i$ secrets of $\Pi_i$, and $Z_i$ the batch prover (`HolographicIOP.batchProver`) of $\Pi_i$ and its honest provers in $J$. The _joint batch prover_ is a prover with a state (`StatefulProver`) with secrets $x \in X$, keys $(K_i)_i$ and instances $(i, y)$, where $K_i$ are keys of $\Pi_i$ (`HolographicIOP.generateKeys`) and $y$ is an instance of $Z_i$.

- It draws the shared randomness $\omega$, starts each $Z_i$ on $x_i$ with the map $f_{\omega, i}$ in order (`HolographicIOP.Provers.start`, `inOrder`), and publishes all publications (`Publication`), each of which begins with its commitment to weights.
- At $(i, y)$ with witness $u$, $Z_i$ proves $(y, u)$ under $K_i$. Only the state of $Z_i$ changes.
- It admits $((i, y), u)$ if $Z_i$ admits $(y, u)$ for $x_i$ after the earlier steps of $i$ (`stepOf`). -/
abbrev Publication.weightsCommitment : Publication → Commitment
  | ((C, _), _) => C
def jointProver {n : ℕ} (P : Fin n → HolographicIOP)
    (IsValid : ∀ i, (P i).Secrets → ProofRequest → Prop)
    (bound : Fin n → ProofBound) (J : JointProvers P)
    (secrets : Set (∀ i, (P i).Secrets)) :
    StatefulProver (∀ i, (P i).Keys) (Fin n → Publication)
      (Σ i, DisclosedStep (P i)) StepAnswer :=
  let Z i := (P i).batchProver (IsValid i) (J.provers i) (bound i)
  { Secrets := secrets
    Witness := List ProofRequest
    State := ∀ i, (J.provers i).Memory
    start _ x := do
      let shared ← J.draw
      let start i := (J.provers i).start (x.val i) (J.use shared i)
      let started ← inOrder start
      let published i := let (published, _) := started i; published
      let memory i := let (_, memory) := started i; memory
      pure (published, memory)
    prove
      | keys, states, ⟨i, step⟩, requests => do
        let (answer, state) ← (Z i).prove (keys i) (states i) step requests
        pure (answer, Function.update states i state)
    Admits
      | x, earlier, ⟨i, step⟩ =>
        (Z i).Admits (x.val i) (earlier.filterMap (stepOf i)) step }

/-! **The staggered batch prover.** The data of a joint batch prover (`jointProver`) give the following prover with a state (`StatefulProver`), the _staggered batch prover_, with the same secrets and keys.

- An instance is either a _start step_, which is the number of a batch prover, or a proving step with such a number, as for the joint batch prover. A witness is a list of requests. A proof consists of the publication of this batch prover and a step response (`Publication`).
- At its own start, it draws the shared randomness and publishes nothing. It starts a batch prover when an instance first names it, with the shared randomness (`HolographicIOP.Provers.start`), and keeps the result.
- The step response to a start step has the commitment to the safeguard and the proof-string tuple of the publication, and no slot proofs. A proving step is answered by its batch prover (`HolographicIOP.batchProver`), from the memory after its last proving step, or after its start if there is none.
- A start step is always admitted. A proving step has to be admitted by the joint batch prover, after the earlier proving steps. -/
def staggeredProver {n : ℕ} (P : Fin n → HolographicIOP)
    (IsValid : ∀ i, (P i).Secrets → ProofRequest → Prop)
    (bound : Fin n → ProofBound) (J : JointProvers P)
    (secrets : Set (∀ i, (P i).Secrets)) :
    StatefulProver (∀ i, (P i).Keys) Unit
      (Fin n ⊕ Σ i, DisclosedStep (P i)) (Publication × StepAnswer) :=
  let Z i := (P i).batchProver (IsValid i) (J.provers i) (bound i)
  { Secrets := secrets
    Witness := List ProofRequest
    State := (∀ i, (P i).Secrets) × J.Shared ×
      (∀ i, Option (Publication × (J.provers i).Memory)) ×
      (∀ i, Option (J.provers i).Memory)
    start _ x := do
      let nothing {α : Fin n → Type} (i) : Option (α i) := none
      pure ((), x, ← J.draw, nothing, nothing)
    prove
      | keys, (x, shared, first, latest), step, requests =>
        let started i :=
          (first i).elim ((J.provers i).start (x i) (J.use shared i)) pure
        match step with
        | .inl i => do
          let made ← started i
          let (published, _) := made
          let ((_, C'), strings) := published
          pure ((published, (C', strings), []),
            x, shared, Function.update first i made, latest)
        | .inr ⟨i, step⟩ => do
          let made ← started i
          let (published, initial) := made
          let (answer, memory) ←
            (Z i).prove (keys i) ((latest i).getD initial) step requests
          pure ((published, answer), x, shared, Function.update first i made,
            Function.update latest i (some memory))
    Admits x earlier step requests := ∀ own ∈ step.getRight?,
      (jointProver P IsValid bound J secrets).Admits x
        (earlier.filterMap Sum.getRight?) own requests }

/-! **The publication and proofs of one staggered prover pass.** Let $n \in \mathbb N$, let $\Pi_j$ for $j < n$ be IOPs (`HolographicIOP`), and $i < n$. Take secrets $x$ and keys $K$ (`HolographicIOP.generateKeys`) of $\Pi_i$, a hash function $H$, a publication $\mathsf{pub} = ((C, C'), \Psi)$ (`Publication`), and a list $L$ of instances and proofs as for a staggered batch prover (`staggeredProver`). Then $\mathsf{pub}$ and $L$ _pass for_ $i$ if the following holds.

- $\Psi$ has the commit keys of $K$, and passes its check (`HolographicIOP.checkPublished`) under $H$, $C$ and $C'$.
- In $L$, the proof for each start step and proving step with number $i$ has the publication $\mathsf{pub}$. At a start step the step response has $C'$, $\Psi$ and no slot proofs.
- For $\mathsf{pub}$ and the proving steps of $i$ in $L$ (`stepOf`) with their step responses, the disclosed proofs pass (`HolographicIOP.DisclosedPass`) under $H$ for $x$ and $K$. -/
def StaggeredPass {n : ℕ} (P : Fin n → HolographicIOP) (i : Fin n)
    (secrets : (P i).Secrets) (hash : Hash) (keys : (P i).Keys)
    (published : Publication)
    (steps : List ((Fin n ⊕ Σ j, DisclosedStep (P j)) ×
      Publication × StepAnswer)) : Prop :=
  let ((C, C'), strings) := published
  let own : (Fin n ⊕ Σ j, DisclosedStep (P j)) × Publication × StepAnswer →
      Option (DisclosedStep (P i) × StepAnswer)
    | (y, _, response) => do pure (← stepOf i (← y.getRight?), response)
  (strings.weights.key = keys.modelKey ∧
    strings.safeguard.key = keys.constraintsKey) ∧
  ((P i).checkPublished C C' strings).evaluate hash = true ∧
  (∀ a, (.inl i, a) ∈ steps → a = (published, (C', strings), [])) ∧
  (∀ step shown response,
    (.inr ⟨i, step⟩, shown, response) ∈ steps → shown = published) ∧
  (P i).DisclosedPass secrets hash keys published (steps.filterMap own)

/-! **Protocols that run together.** Let $l \in \mathbb N$, and let $\nu_0, \dots, \nu_l$ be names of published protocols (`ProtocolName`), each $\nu_i$ with a proof bound $\mathsf b_i$ (`ProofBound`). They _run together_ if the following holds.

- The $\nu_i$ are exactly the names that aren't restricted and share the weights with $\nu_0$.
- They come in the order in which the names are listed, each once.
- Each $\mathsf b_i$ has $26$ renewals, and the proof bound of $\nu_i$ dominates it. -/
def ProtocolName.RunTogether {last : ℕ}
    (name : Fin (last + 1) → ProtocolName)
    (bound : Fin (last + 1) → ProofBound) : Prop :=
  (∀ other, other ∈ Set.range name ↔ ¬ other.IsRestricted ∧
    other.Shares (name 0) .weights) ∧
  StrictMono (ProtocolName.ctorIdx ∘ name) ∧
  ∀ i, (bound i).links = 26 ∧ (name i).claim.bound.Covers (bound i)

/-! **Provers for sets of secrets.** Take a set of secrets and a collection of provers. _Provers for sets of secrets_ are given by a map from subsets of the secrets to sets of provers. -/
structure ProversBySecrets (Secrets : Type) (Provers : Type 1) where
  on : Set Secrets → Set Provers

/-! **The common component and the disclosable items of a proving step.** A proving step $y$ of a batch prover (`DisclosedStep`) is the renewal step $\mathsf{renew}$, or $(p, D)$ with a batch layout $p$ and a list $D$ of slots with disclosed requests. It has the common component $c(y)$ and the disclosable items $\iota(y)$ (`Divided`), where $()$ is the empty list:
$$(c, \iota)(\mathsf{renew}) = (\mathsf{renew}, ()), \qquad (c, \iota)(p, D) = ((p, ()), D).$$ -/
def DisclosedStep.read {P} :
    DisclosedStep P → Divided (DisclosedStep P) (ℕ × ProofRequest)
  | .renew => (.renew, [])
  | .prove p disclosed => (.prove p [], disclosed)

end Statements.Surface
