-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Parts are from Alessandro Chiesa, Giacomo Fenzi and Guy Weissenberg (CREDITS.md). Cf. VCV-io (Copyright (c) 2024, 2025 Devon Tuma; Apache-2.0) for a part.
import Statements.Argument
import Statements.Watching
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ENNReal Classical
namespace Statements

/-! **Relations on committed secrets.** In the older notion, a _relation_ $R$ has sets of _indices_, _instances_, _witnesses_ and _public parameters_. It consists of a condition on an index $i$, an instance $x$ and a witness $u$, written $(i, x, u) \in R$, and a map from indices to public parameters. -/
structure RelationOnWeights where
  (Index Instance Witness PublicParameters : Type)
  Holds : Index → Instance → Witness → Prop
  publicParameters : Index → PublicParameters

/-! **Arguments for relations on committed secrets.** Let sets of _verifier keys_ and of proofs be given. An _argument_ for a relation (`RelationOnWeights`) has a set of _prover keys_ and the following randomized oracle algorithms (`RandomizedAlgorithm`).

- The committer makes the keys.
- The prover makes proofs.
- The verifier decides. The types show what each of the three is given. -/
structure IndexedArgument (R : RelationOnWeights) (Key Proof : Type) where
  ProverKey : Type
  commit : R.Index → RandomizedAlgorithm (Key × ProverKey)
  prove : ProverKey → R.Instance → R.Witness →
    RandomizedAlgorithm Proof
  verify : Key → R.Instance → Proof → RandomizedAlgorithm Bool

/-! **Completeness of an argument.** An argument for $R$ (`IndexedArgument`) is _complete_ with error $\alpha$ if the following holds for all $(i, x, u) \in R$. Let the committer run on $i$, then the prover on $x$ and $u$, and then the verifier. It rejects with probability at most $\alpha$ (`Prob`). -/
def IndexedArgument.Complete {R Key Proof}
    (A : IndexedArgument R Key Proof) (α : ℝ≥0∞) : Prop :=
  ∀ i x u, R.Holds i x u →
    Prob (do
        let (key, proverKey) ← A.commit i
        A.verify key x (← A.prove proverKey x u))
      {accepted | accepted = false} ≤ α

/-! **Extractors of index and witness.** An _extractor_ for $R$ consists of two functions. The first maps a verifier key and a query log (`Trace`) to an index or nothing. The second maps a verifier key, a query log, an instance, a proof and a second query log to a witness. -/
structure IndexExtractor (R : RelationOnWeights) (Key Proof : Type) where
  index : Key → Trace → Option R.Index
  witness : Key → Trace → R.Instance → Proof → Trace → R.Witness

/-! **Index binding.** We call an argument for $R$ (`IndexedArgument`) _index binding_, for an extractor $\mathcal E$ (`IndexExtractor`) and an error $\varepsilon$, under this condition.
Take a cheating committer with a budget of $n$ hash queries, whose output is a verifier key and a state. Take a cheating prover, which starts from the state, has a budget of $n'$ hash queries, and ends with an instance $x$ and a proof.
First comes the committer, with query log $Q$, next the prover, with query log $Q'$, and last the verifier's decision. $\mathcal E$ reads an index or nothing off the key and $Q$, and a witness $u$ off the key, $Q$, $x$, the proof and $Q'$.
With probability at most $\varepsilon(n, n')$, the verifier accepts, and $\mathcal E$ gives no index $i$ with $(i, x, u) \in R$. -/
def IndexedArgument.Binding {R Key Proof}
    (A : IndexedArgument R Key Proof)
    (extractor : IndexExtractor R Key Proof)
    (ε : ℕ → ℕ → ℝ≥0∞) : Prop :=
  ∀ (n n' : ℕ) (State : Type)
    (committer : RandomizedAlgorithm (Key × State))
    (prover : State → RandomizedAlgorithm (R.Instance × Proof)),
    committer.QueryBound n → (∀ state, (prover state).QueryBound n') →
    Prob (do
        let ((key, state), Q) ← committer.withTrace
        let ((x, proof), Q') ← (prover state).withTrace
        let accepted ← A.verify key x proof
        pure (accepted, extractor.index key Q, x,
          extractor.witness key Q x proof Q'))
      {(accepted, extracted, x, u) |
        accepted = true ∧ ¬ ∃ i ∈ extracted, R.Holds i x u}
      ≤ ε n n'

/-! **Simulators for index privacy.** A _simulator_ for $R$ keeps a state. It produces a verifier key from the public parameters and the largest number of proofs, answers hash queries, and computes each proof from its instance. -/
structure IndexSimulator (R : RelationOnWeights) (Key Proof : Type) where
  State : Type
  start : R.PublicParameters → ℕ → PMF (Key × State)
  answerQuery : State → BitString → PMF (Digest × State)
  simulateProof : State → R.Instance → PMF (Proof × State)

/-! **Index privacy.** An argument for $R$ (`IndexedArgument`) is _index private_ by a simulator $\mathcal S$ (`IndexSimulator`) with error $\zeta$ if the following holds.
Let $i$ be an index, and let an environment pick only pairs $(x, u)$ with $(i, x, u) \in R$. Let a malicious verifier (`InstanceVerifier`) be given the verifier key, make at most $n$ hash queries, and be given at most $k$ proofs.
In the real experiment, the committer runs on $i$. The interaction with the verifier (`InstanceVerifier.steps`) then uses uniform draws, the hash function and the prover.
In the simulated experiment, $\mathcal S$ takes the place of the committer, the hash function and the prover. It is given the public parameters of $i$, the number $k$ and the instances.
The statistical distance (`statisticalDistance`) of what the verifier sees in one experiment from what it sees in the other doesn't exceed $\zeta(n, k)$, and $\mathcal S$ never gives two different answers to the same query (`Trace.Consistent`). -/
def IndexedArgument.Private {R Key Proof}
    (A : IndexedArgument R Key Proof)
    (simulator : IndexSimulator R Key Proof)
    (ζ : ℕ → ℕ → ℝ≥0∞) : Prop :=
  ∀ (i : R.Index) (environment : InstanceView Key R.Instance Proof →
      Option (R.Instance × R.Witness)),
    (∀ view x u, environment view = some (x, u) → R.Holds i x u) →
  ∀ (n k : ℕ) (verifier : Key → InstanceVerifier R.Instance Proof),
    (∀ key, (verifier key).QueryBound n) →
    let real := Prob do
      let (key, proverKey) ← A.commit i
      (verifier key).steps (.sample · .done)
        (fun _ input => .query input fun a => .done (a, ()))
        (fun _ x u => do pure (← A.prove proverKey x u, ()))
        environment k { key } ()
    let simulated := PMF.toOuterMeasure do
      let (key, state) ← simulator.start (R.publicParameters i) k
      (verifier key).steps (fun _ => PMF.uniformOfFintype _)
        simulator.answerQuery
        (fun state x _ => simulator.simulateProof state x)
        environment k { key } state
    statisticalDistance real simulated ≤ ζ n k ∧
      simulated {view | ¬ view.trace.Consistent} = 0

/-! **Zero-knowledge commit-and-prove arguments.** An argument (`IndexedArgument`) is a _zero-knowledge commit-and-prove argument_ with an extractor $\mathcal E$, a simulator $\mathcal S$ and errors $\alpha$, $\varepsilon$, $\zeta$ if it is

- complete with error $\alpha$ (`IndexedArgument.Complete`),
- index binding with $\mathcal E$ and error $\varepsilon$ (`IndexedArgument.Binding`), and
- index private by $\mathcal S$ with error $\zeta$ (`IndexedArgument.Private`).

The notion is from further work of the authors of ePrint 2026/391 (personal communication; CREDITS.md). -/
def IsCommitAndProve {R Key Proof} (A : IndexedArgument R Key Proof)
    (extractor : IndexExtractor R Key Proof)
    (simulator : IndexSimulator R Key Proof)
    (α : ℝ≥0∞) (ε ζ : ℕ → ℕ → ℝ≥0∞) : Prop :=
  A.Complete α ∧ A.Binding extractor ε ∧ A.Private simulator ζ

end Statements
