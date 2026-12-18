-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.DescriptionBoxes
import Statements.Running
import Proofs.Extra.CanHold
import Proofs.Extra.LiftDrawn
import Proofs.Extra.LiftHeld
import Proofs.Extra.SeedsTop
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements

/-! **Secret seeds preserve possible executions and zero knowledge.** Let $Z$ be a family of provers with a state (`StatefulProver`), one for each value of the parameters, and let $F$ be one seed format for all of them (`SeedFormat`). For each prover, take a set of idle instances. Let $Z'$ be the family of these provers with secret seeds, for $F$ and these sets (`StatefulProver.withSecretSeeds`).
Under every seed schedule, each possible execution of $Z'$ is a possible execution of $Z$ at the same hash function, keys and secrets (`StatefulProver.possibleRuns`).
Let $a, b, c \in \mathbb{N}$ and $t \in \mathbb{N} \cup \{\infty\}$, and assume the following.

- $Z$ has zero knowledge with error $\zeta$ (`StatefulProver.ZeroKnowledge`), under indexers that make at most $c$ hash queries.
- Each prover of $Z$ has the query bounds $a$ and $b$ (`StatefulProver.QueryBound`), and the activity bound $t$ for its set of idle instances (`StatefulProver.WorksAtMost`).

Then $Z'$ has zero knowledge for the same indexers, simulators and numbers of proofs. With $m = \min(k, t)$, its error at $n$ hash queries and $k$ proofs is
$$\zeta(n, k) + \frac{(q + r)\, r + 65}{2^{256}}, \qquad q = n + c + (a + 2) + m (b + 2), \qquad r = 1024 + 16 m.$$ -/
theorem secretSeedsPreserveGuarantees {Parameters : Type}
    {Keys Published Instance Proof : Parameters → Type}
    (Z : ∀ pp, StatefulProver
      (Keys pp) (Published pp) (Instance pp) (Proof pp))
    (F : SeedFormat) (idle : ∀ pp, Set (Instance pp)) :
    let Z' pp := (Z pp).withSecretSeeds F (idle pp)
    (∀ pp hash keys secrets K, (Z' pp).possibleRuns hash keys (secrets, K) ⊆
      (Z pp).possibleRuns hash keys secrets) ∧
    ∀ index simulator N ζ (a b c : ℕ) (t : ℕ∞),
      StatefulProver.ZeroKnowledge index Z simulator N ζ →
      (∀ pp, (Z pp).QueryBound a b ∧ (Z pp).WorksAtMost (idle pp) t ∧
        (index pp).toRandomized.QueryBound c) →
      StatefulProver.ZeroKnowledge index Z' simulator N fun n k =>
        let m := (min ↑k t).toNat
        let q := n + c + (a + 2) + m * (b + 2)
        let r := 1024 + 16 * m
        ζ n k + ((q + r) * r + 65 : ℕ) / 2 ^ 256 := by
  with_reducible_and_instances exact @Proved.secretSeedsPreserveGuarantees Parameters Keys Published Instance Proof Z F idle

/-! **Mixing preserves possible executions and zero knowledge.** For each value of the parameters, take a number $m$ and provers with a state $Z_0, \dots, Z_m$, and let $Z'$ be their mixed prover (`StatefulProver.mixed`).
Each possible execution of $Z'$ is a possible execution of some $Z_i$, at the same hash function and keys, and at the secrets for $Z_i$ (`StatefulProver.possibleRuns`). If all $Z_i$ have the query bounds $a$ and $b$, then so does $Z'$ (`StatefulProver.QueryBound`).
For each value of the parameters, take an indexer, a simulator and a number of proofs, none of which depends on $i$. Regard all $Z_i$ as one family, whose parameters include $i$. If this family has zero knowledge with error $\zeta$ (`StatefulProver.ZeroKnowledge`), then so does the family of the provers $Z'$. -/
theorem mixingPreservesGuarantees {Parameters : Type}
    {Keys Published Instance Proof : Parameters → Type}
    (m : Parameters → ℕ) (Z : ∀ pp, Fin (m pp + 1) → StatefulProver
      (Keys pp) (Published pp) (Instance pp) (Proof pp)) :
    let Z' pp := StatefulProver.mixed (Z pp)
    (∀ pp, (∀ hash keys (secrets : ∀ i, (Z pp i).Secrets),
        (Z' pp).possibleRuns hash keys secrets ⊆
        ⋃ i, (Z pp i).possibleRuns hash keys (secrets i)) ∧
      ∀ a b, (∀ i, (Z pp i).QueryBound a b) → (Z' pp).QueryBound a b) ∧
    ∀ (index : ∀ pp, DeterministicAlgorithm (Option (Keys pp)))
        (simulator : ∀ pp, StatefulSimulator
          (Keys pp) (Published pp) (Instance pp) (Proof pp))
        (N : Parameters → ℕ) ζ,
      StatefulProver.ZeroKnowledge
        (Parameters := Σ pp, Fin (m pp + 1)) 
        (Keys := fun ⟨pp, _⟩ => Keys pp)
          (Published := fun ⟨pp, _⟩ => Published pp)
        (Instance := fun ⟨pp, _⟩ => Instance pp)
          (Proof := fun ⟨pp, _⟩ => Proof pp)
        (fun ⟨pp, _⟩ => index pp) (fun ⟨pp, i⟩ => Z pp i)
        (fun ⟨pp, _⟩ => simulator pp) (fun ⟨pp, _⟩ => N pp) ζ →
      StatefulProver.ZeroKnowledge index Z' simulator N ζ := by
  with_reducible_and_instances exact @Proved.mixingPreservesGuarantees Parameters Keys Published Instance Proof m Z

/-! **Aborting and precomputing preserve possible executions and zero knowledge, and executions can be replayed.** There is a map $\mathcal S \mapsto \mathcal S'$ on simulators (`StatefulSimulator`) such that the following holds. Let $Z$ be a family of provers with a state, with a number $N$ for each value of the parameters, and let $a, b \in \mathbb{N}$. Let $Z'$ be the family of their aborting provers, for $N$ and $b$ (`StatefulProver.aborting`), or of their precomputing provers, for $N$ (`StatefulProver.precomputing`).
Deleting the pairs $(\bot, \bot)$ from a possible execution of $Z'$ gives a possible execution of $Z$ at the same hash function, keys and secrets (`StatefulProver.possibleRuns`). If a prover of $Z$ has the query bounds $a$ and $b$, then so does the corresponding prover of $Z'$ (`StatefulProver.QueryBound`).
Let $Z$ have zero knowledge by simulators $\mathcal S$ for $N$ proofs with error $\zeta$ (`StatefulProver.ZeroKnowledge`), and let $M$ be an upper bound of all numbers $N$. Then $Z'$ has zero knowledge by the simulators $\mathcal S'$, for the same indexers and any number of proofs. Its error at $n$ hash queries and $k$ proofs, where $\bot$ counts as a proof, is $\zeta(n, \min(k, M))$.
Take an execution of any randomized oracle algorithm under a hash function, with its result and the numbers drawn (`RandomizedAlgorithm.withDraws`). With these numbers as coins, followed by zeros, the algorithm gives the same result under this hash function (`RandomizedAlgorithm.withCoins`). -/
theorem abortingAndPrecomputingPreserveGuarantees :
    (∃ lift : ∀ {Keys Published Instance Proof : Type},
        StatefulSimulator Keys Published Instance Proof →
        StatefulSimulator Keys Published (Option Instance) (Option Proof),
      ∀ (Parameters : Type)
        (Keys Published Instance Proof : Parameters → Type)
        (Z : ∀ pp, StatefulProver
          (Keys pp) (Published pp) (Instance pp) (Proof pp))
        (N : Parameters → ℕ) (a b : ℕ),
      let Follows (Z' : ∀ pp, StatefulProver (Keys pp) (Published pp)
            (Option (Instance pp)) (Option (Proof pp)))
          (own : ∀ pp, (Z' pp).Secrets → (Z pp).Secrets) : Prop :=
        (∀ pp, (∀ hash keys secrets published steps,
            (published, steps) ∈ (Z' pp).possibleRuns hash keys secrets →
            ∃ disclosed, (published, disclosed) ∈
                (Z pp).possibleRuns hash keys (own pp secrets) ∧
              steps.filter (· ≠ (none, none)) =
                disclosed.map (Prod.map some some)) ∧
          ((Z pp).QueryBound a b → (Z' pp).QueryBound a b)) ∧
        ∀ index simulator ζ M steps, (∀ pp, N pp ≤ M) →
          StatefulProver.ZeroKnowledge index Z simulator N ζ →
          StatefulProver.ZeroKnowledge index Z'
            (fun pp => lift (simulator pp)) steps fun n k => ζ n (min k M)
      Follows (fun pp => (Z pp).aborting (N pp) b) (fun _ => id) ∧
        Follows (fun pp => (Z pp).precomputing (N pp)) fun _ => id) ∧
    ∀ (α : Type) (A : RandomizedAlgorithm α) hash result numbers,
      (result, numbers) ∈ (A.withDraws.run hash).support →
      (A.withCoins (numbers.getD · 0)).evaluate hash = result := by
  with_reducible_and_instances exact @Proved.abortingAndPrecomputingPreserveGuarantees

/-! **Specified provers make few queries, and only renewal steps change their state.** Take a prover with a state and a set of its instances, the _renewal instances_. The prover has the _precomputation property_ for this set if it has the query bounds $2^{66}$ and $2^{55}$ (`StatefulProver.QueryBound`), and proving an instance other than a renewal instance never changes its state. Parameters below are for FlashProve's validity checker and translator, and include a prover description that passes.
Every specified provider on tensors (`SeparatedParameters.providers`, `PreprocessingArgument.Provider.stateful`) has the precomputation property, with no renewal instances.
Every specified batch prover (`BatchProverParameters.batchProvers`) has the precomputation property, with the renewal step as the only renewal instance (`DisclosedStep`).
Take a batch prover for any translated protocol (`KeyedIOP.batchProver`), with any condition in place of its own for admitting proving steps. If it has the two query bounds, it has the precomputation property, with the same renewal instance. Its algorithm for a batch step, without its results (`StatefulProver.precomputing`), doesn't depend on the disclosed requests.
For co-committed batch provers (`SharedParameters`), the indexer makes at most $2^{71}$ hash queries. The joint batch prover of specified joint provers (`SharedParameters.batchProver`, `SharedParameters.provers`) has the precomputation property, with the renewal steps of all its batch provers as renewal instances. Its algorithm for a batch step, without its results, doesn't depend on the disclosed requests. -/
theorem specifiedProversCanPrecompute :
    let K := validityChecker.core
    let T := translator.core
    let CanPrecompute {Keys Published Instance Proof : Type}
        (Z : StatefulProver Keys Published Instance Proof)
        (renewals : Set Instance) : Prop :=
      Z.QueryBound (2 ^ 66) (2 ^ 55) ∧
      ∀ hash keys state, ∀ x ∉ renewals, ∀ u proof next, (proof, next) ∈
        ((Z.prove keys state x u).run hash).support → next = state
    (∀ (pp : SeparatedProverParameters K T) secrets,
      ∀ provider ∈ pp.toSeparatedParameters.providers pp.proverDescription
          secrets,
        CanPrecompute provider.stateful ∅) ∧
    (∀ (pp : BatchProverParameters K T) secrets, ∀ Z ∈ pp.batchProvers secrets,
      CanPrecompute Z {none}) ∧
    (∀ D (I : KeyedIOP D) IsValid H bound secrets Admits,
      let Z := { I.batchProver IsValid H bound secrets with Admits }
      (Z.QueryBound (2 ^ 66) (2 ^ 55) → CanPrecompute Z {none}) ∧
      ∀ keys state p disclosed disclosed' u,
        discard (Z.prove keys state (some (p, disclosed)) u) =
          discard (Z.prove keys state (some (p, disclosed')) u)) ∧
    ∀ z : SharedParameters K T, z.index.toRandomized.QueryBound (2 ^ 71) ∧
      ∀ secrets, ∀ J ∈ z.provers secrets,
        let Z := z.batchProver J secrets
        CanPrecompute Z {x | let ⟨_, step⟩ := x; step = none} ∧
        ∀ keys state i p disclosed disclosed' u,
          discard (Z.prove keys state ⟨i, some (p, disclosed)⟩ u) =
            discard (Z.prove keys state ⟨i, some (p, disclosed')⟩ u) := by
  with_reducible_and_instances exact @Proved.specifiedProversCanPrecompute _

end Statements
