-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Surface.Running
import Proofs.Bridge.RunningTheorems

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements.Surface

/-! **Provers with the same simulator are indistinguishable.** Let $(Z_i)_{i \in J}$ be a family of provers with a state (`StatefulProver`) over an index set $J$, $\mathcal I$ an indexer and $\zeta : \mathbb N^3 \to [0, \infty]$. Let all $Z_i$ have zero knowledge by one simulator (`StatefulSimulator`) under $\mathcal I$ with error $\zeta$ (`StatefulProver.IsZeroKnowledge`). Then they are indistinguishable under $\mathcal I$ with error $2 \zeta$ (`AreIndistinguishable`). -/
theorem sameSimulatorGivesIndistinguishability
    {Keys Published Instance Proof ι : Type}
    (Z : ι → StatefulProver Keys Published Instance Proof)
    (index simulator) (ζ : (t t' k : ℕ) → ℝ≥0∞) :
    let δ t t' k := 2 * ζ t t' k
    (∀ i, (Z i).IsZeroKnowledge index simulator ζ) →
      AreIndistinguishable Z index δ := by
  with_reducible_and_instances exact Bridge.sameSimulatorGivesIndistinguishability Z index simulator ζ

/-! **Leakage bound: instances with few possible values reveal little about the secrets.** Let $l \in \mathbb N$, and let $Z_0, \dots, Z_l$ be provers with a state (`StatefulProver`). Let each have zero knowledge with error $\zeta : \mathbb N^3 \to [0, \infty]$, under the same indexer $\mathcal I$ and by the same simulator (`StatefulSimulator`, `StatefulProver.IsZeroKnowledge`).
Let $t, t', k, m \in \mathbb N$ with $m > 0$. Take a malicious verifier with bounds $(t, t', k)$ (`StatefulProver.realGame`) that picks secrets of each $Z_i$, sends an instance and a witness for each $Z_i$, gets an instance with a proof, and outputs an element of $\{0, \dots, l\}$.
For $i \le l$, let $p_i$ be the probability (`Prob`) that the real experiment with $\mathcal I$ and the prover $Z^{(i, m)}$ (`StatefulProver.hiddenAmong`) outputs $i$. Then
$$\frac{1}{l + 1} \sum_{i = 0}^{l} p_i \le \frac{m^k}{l + 1} + \zeta(t, t', k).$$ -/
theorem fewInstancesLeakLittle {Keys Published Instance Proof : Type} {l : ℕ}
    (Z : Fin (l + 1) → StatefulProver Keys Published Instance Proof)
    (index simulator) (ζ : (t t' k : ℕ) → ℝ≥0∞)
    (hidden : ∀ i, (Z i).IsZeroKnowledge index simulator ζ)
    (t t' k m : ℕ) (positive : 0 < m)
    (adversary : MaliciousVerifier Keys (∀ i, (Z i).Secrets) Published
      ((Fin (l + 1) → Instance) × ∀ i, (Z i).Witness) (Instance × Proof)
      (Fin (l + 1)) t t' k) :
    let game i := (StatefulProver.hiddenAmong Z m i).realGame index adversary
    (∑ i, Prob (game i) {some i}) / (l + 1) ≤
      m ^ k / (l + 1) + ζ t t' k := by
  with_reducible_and_instances exact Bridge.fewInstancesLeakLittle Z index simulator ζ hidden t t' k m positive adversary

/-! **Secret seeds preserve possible executions and zero knowledge.** Let $Z$ be a prover with a state (`StatefulProver`), $F$ a seed format (`SeedFormat`) and $I$ a set of idle instances. Let $Z'$ be $Z$ with secret seeds for $F$ and $I$ (`StatefulProver.withSecretSeeds`).

Let $\mathsf{Exec}$ denote the sets of possible executions (`StatefulProver.possibleRuns`). For all hash functions $H$, keys $K$, secrets $x$ of $Z$ and seed schedules $\Theta$ (`SeedSchedule`),
$$\mathsf{Exec}_{Z'}(H, K, (x, \Theta)) \subseteq \mathsf{Exec}_Z(H, K, x).$$
Let $a, b, c \in \mathbb{N}$, $\ell \in \mathbb{N} \cup \{\infty\}$, $\mathcal S$ a simulator (`StatefulSimulator`) and $\zeta : \mathbb{N}^3 \to [0, \infty]$ an error. Let $Z$ have

- zero knowledge by $\mathcal S$ with error $\zeta$ (`StatefulProver.IsZeroKnowledge`), under an indexer that makes at most $c$ queries (`RandomizedAlgorithm.QueryBound`);
- the query bounds $a$ and $b$ (`StatefulProver.QueryBound`), and the activity bound $\ell$ for $I$ (`StatefulProver.WorksAtMost`).

For $t, t', k \in \mathbb{N}$, set
$$\begin{gathered} m = \min(k, \ell), \quad q = t + t' + c + (a + 2) + m (b + 2), \\ d = 1024 + 16 m. \end{gathered}$$
Then $Z'$ has zero knowledge by $\mathcal S$ under this indexer with the error
$$\zeta'(t, t', k) = \zeta(t, t', k) + \frac{(q + d)\, d + 65}{2^{256}}.$$ -/
theorem secretSeedsPreserveZeroKnowledge {Keys Published Instance Proof : Type}
    (Z : StatefulProver Keys Published Instance Proof)
    (F : SeedFormat) (idle : Set Instance) :
    let Z' := Z.withSecretSeeds F idle
    (∀ hash keys secrets schedule,
      Z'.possibleRuns hash keys (secrets, schedule) ⊆
        Z.possibleRuns hash keys secrets) ∧
    ∀ index simulator (ζ : (t t' k : ℕ) → ℝ≥0∞) (a b c : ℕ) (active : ℕ∞),
      let ζ' (t t' k : ℕ) : ℝ≥0∞ :=
        let m := (min ↑k active).toNat
        let q := t + t' + c + (a + 2) + m * (b + 2)
        let d := 1024 + 16 * m
        ζ t t' k + ((q + d) * d + 65 : ℕ) / 2 ^ 256
      Z.IsZeroKnowledge index simulator ζ →
      index.toRandomized.QueryBound c →
      Z.QueryBound a b → Z.WorksAtMost idle active →
      Z'.IsZeroKnowledge index simulator ζ' := by
  with_reducible_and_instances exact Bridge.secretSeedsPreserveZeroKnowledge Z F idle

/-! **Mixing preserves possible executions, bounds and zero knowledge.** Let $m \in \mathbb{N}$, let $Z_0, \dots, Z_m$ be provers with a state (`StatefulProver`), and let $Z'$ be their mixed prover (`StatefulProver.mixed`).

Let $\mathsf{Exec}$ denote the sets of possible executions (`StatefulProver.possibleRuns`). For all hash functions $H$, keys $K$ and secrets $x_i$ of $Z_i$, $0 \le i \le m$,
$$\mathsf{Exec}_{Z'}(H, K, (x_0, \dots, x_m)) \subseteq \bigcup_{i = 0}^{m} \mathsf{Exec}_{Z_i}(H, K, x_i).$$
Let $a, b, \ell \in \mathbb{N}$ and let $I$ be a set of idle instances. If all $Z_i$ have the query bounds $a$ and $b$ (`StatefulProver.QueryBound`), then so does $Z'$. If all have the activity bound $\ell$ for $I$ (`StatefulProver.WorksAtMost`), then so does $Z'$.
If all $Z_i$ have zero knowledge by one simulator (`StatefulSimulator`), under one indexer and with one error (`StatefulProver.IsZeroKnowledge`), then so does $Z'$. -/
theorem mixingPreservesZeroKnowledge
    {Keys Published Instance Proof : Type} {m : ℕ}
    (Z : Fin (m + 1) → StatefulProver Keys Published Instance Proof) :
    let Z' := StatefulProver.mixed Z
    (∀ hash keys (secrets : ∀ i, (Z i).Secrets),
      Z'.possibleRuns hash keys secrets ⊆
        ⋃ i, (Z i).possibleRuns hash keys (secrets i)) ∧
    (∀ a b, (∀ i, (Z i).QueryBound a b) → Z'.QueryBound a b) ∧
    (∀ idle (active : ℕ), (∀ i, (Z i).WorksAtMost idle active) →
      Z'.WorksAtMost idle active) ∧
    ∀ index simulator ζ,
      (∀ i, (Z i).IsZeroKnowledge index simulator ζ) →
      Z'.IsZeroKnowledge index simulator ζ := by
  with_reducible_and_instances exact Bridge.mixingPreservesZeroKnowledge Z

/-! **Aborting and precomputing preserve possible executions and zero knowledge, and executions can be replayed.** There is a map $\mathcal S \mapsto \mathcal S'$ on simulators (`StatefulSimulator`) such that the following holds. Let $Z$ be a prover with a state (`StatefulProver`) and $N, a, b \in \mathbb{N}$. Let $Z'$ be its aborting prover for $N$ and $b$ (`StatefulProver.aborting`), or its precomputing prover for $N$ (`StatefulProver.precomputing`).
Let $\mathsf{Exec}$ denote the sets of possible executions (`StatefulProver.possibleRuns`). For a list $L$ of pairs of instance and proof, let $L^-$ be $L$ without its pairs $(\bot, \bot)$. For all hash functions $H$, keys $K$, secrets $x$, published values $\mathsf{pub}$ and lists $L$,
$$\begin{aligned} &(\mathsf{pub}, L) \in \mathsf{Exec}_{Z'}(H, K, x) \\ &\qquad \implies (\mathsf{pub}, L^-) \in \mathsf{Exec}_Z(H, K, x). \end{aligned}$$
If $Z$ has the query bounds $a$ and $b$, then so does $Z'$ (`StatefulProver.QueryBound`).
Let $Z$ have zero knowledge by a simulator $\mathcal S$ under an indexer with error $\zeta : \mathbb{N}^3 \to [0, \infty]$ (`StatefulProver.IsZeroKnowledge`). Then $Z'$ has zero knowledge by $\mathcal S'$ under the same indexer with the error $\zeta'(t, t', k) = \zeta(t, t', \min(k, N))$ for $t, t', k \in \mathbb{N}$, where $k$ also counts instances $\bot$.
Let $A$ be a randomized oracle algorithm, $\hat A$ the same with recorded draws (`RandomizedAlgorithm.withDraws`) and $A[\cdots]$ the same with given coins (`RandomizedAlgorithm.withCoins`). Let $\operatorname{supp} \hat A^H$ be the set of possible results under a hash function $H$. For all $H$, results $z$ of $A$ and $j, c_0, \dots, c_{j-1} \in \mathbb{N}$,
$$\begin{aligned} &(z, (c_0, \dots, c_{j-1})) \in \operatorname{supp} \hat A^H \\ &\qquad \implies A[c_0, \dots, c_{j-1}, 0, 0, \dots]^H = z. \end{aligned}$$ -/
theorem abortingAndPrecomputingPreserveZeroKnowledge
    {Keys Published Instance Proof : Type} :
    (∃ lift : StatefulSimulator Keys Published Instance Proof →
        StatefulSimulator Keys Published (Option Instance) (Option Proof),
      ∀ (Z : StatefulProver Keys Published Instance Proof) (N a b : ℕ),
      let Follows (Z' : StatefulProver Keys Published
            (Option Instance) (Option Proof))
          (own : Z'.Secrets → Z.Secrets) : Prop :=
        (let shown (step : Option Instance × Option Proof) : Bool :=
          step ≠ (none, none)
        ∀ hash keys secrets published steps,
          (published, steps) ∈ Z'.possibleRuns hash keys secrets →
          ∃ disclosed,
            (published, disclosed) ∈ Z.possibleRuns hash keys (own secrets) ∧
            steps.filter shown = disclosed.map (Prod.map some some)) ∧
        (Z.QueryBound a b → Z'.QueryBound a b) ∧
        ∀ index simulator (ζ : (t t' k : ℕ) → ℝ≥0∞),
          let ζ' t t' k := ζ t t' (min k N)
          Z.IsZeroKnowledge index simulator ζ →
          Z'.IsZeroKnowledge index (lift simulator) ζ'
      Follows (Z.aborting N b) id ∧ Follows (Z.precomputing N) id) ∧
    ∀ (α : Type) (A : RandomizedAlgorithm α) hash result (numbers : List ℕ),
      let coins (i : ℕ) := numbers.getD i 0
      (result, numbers) ∈ (A.withDraws.run hash).support →
      (A.withCoins coins).evaluate hash = result := by
  with_reducible_and_instances exact @Bridge.abortingAndPrecomputingPreserveZeroKnowledge Keys Published Instance Proof

/-! **Refused instances get no proof and reveal only the refusal.** Let $\mathsf{Note}$ be a deterministic algorithm for refusal notes that makes at most $c \in \mathbb N$ queries (`RandomizedAlgorithm.QueryBound`). There is a map $\mathcal S \mapsto \mathcal S'$ on simulators (`StatefulSimulator`) such that the following holds. Let $Z$ be a prover with a state (`StatefulProver`), $N \in \mathbb{N}$, and $Z'$ the testing prover for $Z$, $N$ and $\mathsf{Note}$ (`StatefulProver.testing`), with admission predicate $\mathsf{Adm}_{Z'}$.
For all secrets $x$, lists $\vec y$ of earlier instances of $Z'$, instances $y$ of $Z$ and witnesses $u$,
$$\exists!\, d \in \{0, 1\} :\ \mathsf{Adm}_{Z'}(x, \vec y, (y, d), u).$$
Take a hash function $H$, keys $K$ and secrets $x$, and write $\mathsf{Exec}$ for the sets of possible executions (`StatefulProver.possibleRuns`). Let $(\mathsf{pub}, L) \in \mathsf{Exec}_{Z'}(H, K, x)$, a published value and a list of instances with answers. Let $L^+$ list the pairs $(y, z)$ for the entries $((y, d), z)$ of $L$, with proving decision $d$, where $z$ is a proof. In each entry, $z$ is a proof if and only if $d = 1$, and
$$(\mathsf{pub}, L^+) \in \mathsf{Exec}_Z(H, K, x), \qquad |L^+| \le N.$$
If $Z$ has the query bounds $a, b \in \mathbb N$, then $Z'$ has $a$ and $\max(b, c)$ (`StatefulProver.QueryBound`).
Let $Z$ have zero knowledge by a simulator $\mathcal S$ under an indexer with error $\zeta : \mathbb{N}^3 \to [0, \infty]$ (`StatefulProver.IsZeroKnowledge`). Then $Z'$ has zero knowledge by $\mathcal S'$ under the same indexer with the error $\zeta'(t, t', k) = \zeta(t, t' + c k, \min(k, N))$ for $t, t', k \in \mathbb{N}$. -/
theorem refusalsPreserveZeroKnowledge
    {Keys Published Instance Proof Note : Type}
    (note : Published → List (Instance × Proof) → Instance →
      DeterministicAlgorithm Note) (c : ℕ)
    (few : ∀ published proved x,
      (note published proved x).toRandomized.QueryBound c) :
    ∃ lift : StatefulSimulator Keys Published Instance Proof →
        StatefulSimulator Keys Published (Instance × Bool) (Proof ⊕ Note),
      ∀ (Z : StatefulProver Keys Published Instance Proof) (N : ℕ),
      let Z' := Z.testing N note
      (∀ secrets earlier x u,
        ∃! decision, Z'.Admits secrets earlier (x, decision) u) ∧
      (let withProof :
            (Instance × Bool) × (Proof ⊕ Note) → Option (Instance × Proof)
          | ((x, _), .inl proof) => some (x, proof)
          | (_, .inr _) => none
      ∀ hash keys secrets published steps,
        (published, steps) ∈ Z'.possibleRuns hash keys secrets →
        let proved := steps.filterMap withProof
        (∀ x decision answer, ((x, decision), answer) ∈ steps →
          answer.isLeft = decision) ∧
        (published, proved) ∈ Z.possibleRuns hash keys secrets ∧
        proved.length ≤ N) ∧
      (∀ a b, Z.QueryBound a b → Z'.QueryBound a (max b c)) ∧
      ∀ index simulator (ζ : (t t' k : ℕ) → ℝ≥0∞),
        let ζ' t t' k := ζ t (t' + c * k) (min k N)
        Z.IsZeroKnowledge index simulator ζ →
        Z'.IsZeroKnowledge index (lift simulator) ζ' := by
  with_reducible_and_instances exact Bridge.refusalsPreserveZeroKnowledge note c few

/-! **Delayed disclosure gives the proofs of the given prover, and needs no queries.** Let $Z$ be a prover with a state (`StatefulProver`) and $N \in \mathbb N$. Take any divisions (`Divided`) $y \mapsto (c(y), \iota(y))$ of instances $y$ into a common component and a list of disclosable items, and $\pi \mapsto (c'(\pi), \iota'(\pi))$ of proofs $\pi$ into a common component and a list of item components. Let $Z'$ be $Z$ with delayed disclosure for $N$ proving steps (`StatefulProver.disclosingLater`).
Query bounds of $Z$ are query bounds of $Z'$ (`StatefulProver.QueryBound`), and $Z'$ has the activity bound $N$ for the set of disclosure instructions (`StatefulProver.WorksAtMost`).
Let $\mathsf{Exec}$ denote the sets of possible executions (`StatefulProver.possibleRuns`). Take a hash function $H$, keys $K$, secrets $(x, f)$ of $Z'$, with secrets $x$ of $Z$ and the map $f$ from batch numbers to instances with witnesses, and $(\mathsf{pub}, L') \in \mathsf{Exec}_{Z'}(H, K, (x, f))$, a published value and a list of instructions with answers. Then there is a list $L = (y_i, \pi_i)_{i < m}$ of some number $m$ of pairs of instance and proof with $(\mathsf{pub}, L) \in \mathsf{Exec}_Z(H, K, x)$, such that the following holds. $L'$ has $m$ proving steps $(\gamma_i, h_i)$ of a common component and a batch number, in order, with answers $a_i$, and for all $i < m$, $\gamma_i = c(y_i)$ and $a_i = \big(c'(\pi_i), (\iota'(\pi_i)_j)_{j \ge |\iota(y_i)|}\big)$.
For each disclosure instruction $(i, e)$ in $L'$, of a position and a disclosable item, we have $i < m$ and $e \in \iota(y_i)$. Let $j$ be least with $\iota(y_i)_j = e$. The item components of its answer are $(\iota'(\pi_i)_j)$, or $()$ if $j \ge |\iota'(\pi_i)|$. -/
theorem delayedDisclosurePreservesProofs
    {Keys Published X Proof Common Item Common' Own : Type}
    (Z : StatefulProver Keys Published X Proof)
    (read : X → Divided Common Item) (split : Proof → Divided Common' Own)
    (steps : ℕ) :
    let Z' := Z.disclosingLater read split steps
    ((∀ a b, Z.QueryBound a b → Z'.QueryBound a b) ∧
      Z'.WorksAtMost (.range .inr) steps) ∧
    let provingStep : (Common × ℕ ⊕ ℕ × Item) × (Option Common' × List Own) →
        Option (Common × Option Common' × List Own)
      | (.inl (common, _), answer) => some (common, answer)
      | (.inr _, _) => none
    let undisclosed : X × Proof → Common × Option Common' × List Own
      | (x, proof) => ((read x).common, some (split proof).common,
        (split proof).items.drop (read x).items.length)
    ∀ hash keys secrets named published later,
      (published, later) ∈ Z'.possibleRuns hash keys (secrets, named) →
    ∃ early, (published, early) ∈ Z.possibleRuns hash keys secrets ∧
      later.filterMap provingStep = early.map undisclosed ∧
      ∀ i item common own, (.inr (i, item), common, own) ∈ later →
        ∃ x proof, early[i]? = some (x, proof) ∧
          item ∈ (read x).items ∧ own =
            (((read x).items.zip (split proof).items).lookup item).toList := by
  with_reducible_and_instances exact Bridge.delayedDisclosurePreservesProofs Z read split steps

end Statements.Surface
