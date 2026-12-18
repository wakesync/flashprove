-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.PublishedBoxes
import Proofs.Earlier.Page.PublishedGamesRunning
import Proofs.Family.PublishedGamesRunning
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements

/-! **Provers with the same simulator are indistinguishable.** Let $Z_0$ and $Z_1$ be provers with a state, $\mathcal I$ an indexer and $N \in \mathbb N$. Let both have zero knowledge by one simulator $\mathcal S$, for $\mathcal I$ and $N$ proofs, with error $\zeta$ (`StatefulProver.IsZeroKnowledge`). Then they are indistinguishable with error $2 \zeta$: as in `StatefulProver.IsIndistinguishableFrom`,
$$\Delta(\mathcal L_0, \mathcal L_1) \le 2\, \zeta(t, t', k).$$ -/
theorem sameSimulatorGivesIndistinguishability
    {Keys Published Instance Proof : Type}
    (Z Z' : StatefulProver Keys Published Instance Proof)
    (index simulator N) (ζ : (t t' k : ℕ) → ℝ≥0∞) :
    let δ t t' k := 2 * ζ t t' k
    Z.IsZeroKnowledge index simulator N ζ →
    Z'.IsZeroKnowledge index simulator N ζ →
      Z.IsIndistinguishableFrom Z' index N δ := by
  with_reducible_and_instances exact @Bridged.sameSimulatorGivesIndistinguishability Keys Published Instance Proof Z Z' index simulator N ζ

/-! **Secret seeds preserve possible executions and zero knowledge.** Let $Z$ be a prover with a state (`StatefulProver`), $F$ a seed format and $I$ a set of idle instances. Let $Z'$ be $Z$ with secret seeds for $F$ and $I$ (`StatefulProver.withSecretSeeds`).
For all $H$, keys $K$, secrets $x$ and seed schedules $\Theta$ (`StatefulProver.possibleRuns`),
$$\mathsf{Exec}_{Z'}(H, K, (x, \Theta)) \subseteq \mathsf{Exec}_Z(H, K, x).$$
Let $a, b, c, N \in \mathbb{N}$ and $\ell \in \mathbb{N} \cup \{\infty\}$. Let $Z$ have

- zero knowledge by $\mathcal S$ for $N$ proofs with error $\zeta$ (`StatefulProver.IsZeroKnowledge`), under an indexer with query bound $c$;
- the query bounds $a$ and $b$ (`StatefulProver.QueryBound`), and the activity bound $\ell$ for $I$ (`StatefulProver.WorksAtMost`).

Then $Z'$ has zero knowledge by $\mathcal S$ for $N$ proofs under this indexer: for $t$-query $\mathcal A$ and sessions with $Z'$ within $t'$ queries and $\min(k, N)$ proofs,
$$\Delta(\mathcal L_{\mathsf{Real}}, \mathcal L_{\mathsf{Ideal}}) \le \zeta(t, t', k) + \frac{(q + d)\, d + 65}{2^{256}},$$
$$m = \min(k, \ell), \quad q = t + t' + c + (a + 2) + m (b + 2), \quad d = 1024 + 16 m.$$ -/
theorem secretSeedsPreserveZeroKnowledge {Keys Published Instance Proof : Type}
    (Z : StatefulProver Keys Published Instance Proof)
    (F : SeedFormat) (idle : Set Instance) :
    let Z' := Z.withSecretSeeds F idle
    (∀ hash keys secrets schedule,
      Z'.possibleRuns hash keys (secrets, schedule) ⊆
        Z.possibleRuns hash keys secrets) ∧
    ∀ index simulator N (ζ : (t t' k : ℕ) → ℝ≥0∞) (a b c : ℕ)
        (active : ℕ∞),
      let ζ' (t t' k : ℕ) : ℝ≥0∞ :=
        let m := (min ↑k active).toNat
        let q := t + t' + c + (a + 2) + m * (b + 2)
        let d := 1024 + 16 * m
        ζ t t' k + ((q + d) * d + 65 : ℕ) / 2 ^ 256
      Z.IsZeroKnowledge index simulator N ζ →
      index.toRandomized.QueryBound c →
      Z.QueryBound a b → Z.WorksAtMost idle active →
      Z'.IsZeroKnowledge index simulator N ζ' := by
  with_reducible_and_instances exact @Bridged.secretSeedsPreserveZeroKnowledge Keys Published Instance Proof Z F idle

/-! **Mixing preserves possible executions, bounds and zero knowledge.** Let $Z'$ be the mixed prover of provers with a state $Z_0, \dots, Z_m$ (`StatefulProver.mixed`).
For all $H$, keys $K$ and secrets $x_i$ of $Z_i$ (`StatefulProver.possibleRuns`),
$$\mathsf{Exec}_{Z'}(H, K, (x_0, \dots, x_m)) \subseteq \bigcup_{i = 0}^{m} \mathsf{Exec}_{Z_i}(H, K, x_i).$$
If all $Z_i$ have the query bounds $a$ and $b$ (`StatefulProver.QueryBound`), then so does $Z'$. If all have the activity bound $\ell \in \mathbb{N}$ for one set $I$ (`StatefulProver.WorksAtMost`), then so does $Z'$.
Let all $Z_i$ have zero knowledge by $\mathcal S$ for $N$ proofs with error $\zeta$, under one indexer (`StatefulProver.IsZeroKnowledge`). Then so does $Z'$: for $t$-query $\mathcal A$ and sessions with $Z'$ within $t'$ queries and $\min(k, N)$ proofs,
$$\Delta(\mathcal L_{\mathsf{Real}}, \mathcal L_{\mathsf{Ideal}}) \le \zeta(t, t', k).$$ -/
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
    ∀ index simulator N ζ,
      (∀ i, (Z i).IsZeroKnowledge index simulator N ζ) →
      Z'.IsZeroKnowledge index simulator N ζ := by
  with_reducible_and_instances exact @Bridged.mixingPreservesZeroKnowledge Keys Published Instance Proof m Z

/-! **Aborting and precomputing preserve possible executions and zero knowledge, and executions can be replayed.** There is a map $\mathcal S \mapsto \mathcal S'$ on simulators (`StatefulSimulator`) such that the following holds. Let $Z$ be a prover with a state and $N, a, b \in \mathbb{N}$. Let $Z'$ be its aborting prover for $N$ and $b$ (`StatefulProver.aborting`), or its precomputing prover for $N$ (`StatefulProver.precomputing`).
Let $L^-$ be the list $L$ without its pairs $(\bot, \bot)$. For all $H$, keys $K$ and secrets $x$ (`StatefulProver.possibleRuns`),
$$(\mathsf{pub}, L) \in \mathsf{Exec}_{Z'}(H, K, x) \implies (\mathsf{pub}, L^-) \in \mathsf{Exec}_Z(H, K, x).$$
If $Z$ has the query bounds $a$ and $b$, then so does $Z'$ (`StatefulProver.QueryBound`).
Let $Z$ have zero knowledge by $\mathcal S$ for $N$ proofs with error $\zeta$ (`StatefulProver.IsZeroKnowledge`). Then $Z'$ has zero knowledge by $\mathcal S'$ under the same indexer, for every number $N'$ of proofs, where $\bot$ counts as a proof: for $t$-query $\mathcal A$ and sessions with $Z'$ within $t'$ queries and $\min(k, N')$ proofs,
$$\Delta(\mathcal L_{\mathsf{Real}}, \mathcal L_{\mathsf{Ideal}}) \le \zeta(t, t', \min(k, N)).$$
For every randomized oracle algorithm $A$ and every $H$ (`RandomizedAlgorithm.withDraws`, `RandomizedAlgorithm.withCoins`),
$$(z, (c_0, \dots, c_{j-1})) \in \operatorname{supp} \hat A^H \implies A[c_0, \dots, c_{j-1}, 0, 0, \dots]^H = z.$$ -/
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
        ∀ index simulator (ζ : (t t' k : ℕ) → ℝ≥0∞) N',
          let ζ' t t' k := ζ t t' (min k N)
          Z.IsZeroKnowledge index simulator N ζ →
          Z'.IsZeroKnowledge index (lift simulator) N' ζ'
      Follows (Z.aborting N b) id ∧ Follows (Z.precomputing N) id) ∧
    ∀ (α : Type) (A : RandomizedAlgorithm α) hash result (numbers : List ℕ),
      let coins (i : ℕ) := numbers.getD i 0
      (result, numbers) ∈ (A.withDraws.run hash).support →
      (A.withCoins coins).evaluate hash = result := by
  with_reducible_and_instances exact @Bridged.abortingAndPrecomputingPreserveZeroKnowledge Keys Published Instance Proof

/-! **Only renewal steps change the state of a prover.** A prover with a state $Z$ _keeps its state_ outside a set $Y$ of instances if for all $H$, $K$, $\mathsf{st}$, $u$ and $y \notin Y$
$$(\pi, \mathsf{st}') \in \operatorname{supp} Z.\mathsf{Prove}^H(K, \mathsf{st}, y, u) \implies \mathsf{st}' = \mathsf{st}.$$
Every argument prover of an IOP (`HolographicProtocol.argumentProver`, `BatchArgument.Prover.stateful`) keeps its state outside the renewal step, for every chosen proof bound, and meets the equation of the next row. If it has the query bound $b$ (`BatchArgument.Prover.QueryBound`), it has the query bounds $2 b$ and $b$ as a prover with a state (`StatefulProver.QueryBound`).
Every batch prover $Z$ (`HolographicProtocol.batchProver`) keeps its state outside the renewal step (`DisclosedStep`). Let $\overline A$ be $A$ without its results (`StatefulProver.precomputing`). For all $K$, $\mathsf{st}$, $p$, $u$ and lists $D, D'$ of disclosed requests,
$$\overline{Z.\mathsf{Prove}(K, \mathsf{st}, (p, D), u)} = \overline{Z.\mathsf{Prove}(K, \mathsf{st}, (p, D'), u)}.$$
The same holds for every joint batch prover (`jointProver`), with the renewal steps of all its batch provers as $Y$, and for the batch steps of each. -/
theorem onlyRenewalStepsChangeProverStates :
    let Keeps {Keys Published Instance Proof : Type}
        (Z : StatefulProver Keys Published Instance Proof)
        (outside : Set Instance) : Prop :=
      ∀ hash keys state, ∀ x ∉ outside, ∀ u proof next, (proof, next) ∈
        ((Z.prove keys state x u).run hash).support → next = state
    (∀ (P : HolographicProtocol) (R : IndexedRelation) (spec : R.Spec)
        model constraints request provers join bound,
      let prover :
          (P.compileBatches spec model constraints request).Prover :=
        P.argumentProver provers join
      let Z := prover.stateful bound
      Keeps Z {none} ∧ (∀ keys state p disclosed disclosed' u,
        discard (Z.prove keys state (some (p, disclosed)) u) =
          discard (Z.prove keys state (some (p, disclosed')) u)) ∧
      ∀ b, prover.QueryBound b → Z.QueryBound (2 * b) b) ∧
    (∀ (P : HolographicProtocol) IsValid provers bound secrets,
      let Z := P.batchProver IsValid provers bound secrets
      Keeps Z {none} ∧ ∀ keys state p disclosed disclosed' u,
        discard (Z.prove keys state (some (p, disclosed)) u) =
          discard (Z.prove keys state (some (p, disclosed')) u)) ∧
    ∀ n (P : Fin n → HolographicProtocol) IsValid bound J secrets,
      let Z := jointProver P IsValid bound J secrets
      Keeps Z {x | let ⟨_, step⟩ := x; step = none} ∧
      ∀ keys state i p disclosed disclosed' u,
        discard (Z.prove keys state ⟨i, some (p, disclosed)⟩ u) =
          discard (Z.prove keys state ⟨i, some (p, disclosed')⟩ u) := by
  with_reducible_and_instances exact @Bridged.onlyRenewalStepsChangeProverStates

/-! **Bound-enforcing batch provers are complete and zero knowledge.** Let $P$ be a published protocol with IOP $\Pi$ and indexer $\mathcal I$ (`HolographicProtocol.generateKeys`), and $\mathsf b$ a chosen proof bound that its proof bound dominates (`ProofBound.Covers`). There is a simulator $\mathcal S$, whose algorithm at a batch step $(p, h)$ doesn't depend on the batch number $h$, such that the following holds for all specified provers. Let $Z_N$ be their bound-enforcing batch prover (`HolographicProtocol.boundEnforcingProver`) for $\mathsf b$, correctly scored requests (`ExplicitProtocol.IsCorrectlyScored`), all secrets and $N$ proving steps.
Each $Z_N$ has the query bounds $2^{66}$ and $2^{55}$ (`StatefulProver.QueryBound`). For all $N$, $H$ and secrets $(x, u)$ (`StatefulProver.possibleRuns`, `HolographicProtocol.InstructionsPass`),
$$\begin{array}{l} K = \mathcal I^H \ne \bot \ \wedge\ (\mathsf{pub}, L) \in \mathsf{Exec}_{Z_N}(H, K, (x, u)) \\ \implies L \text{ passes for } \Pi, \mathsf b, x, H, K, \mathsf{pub}. \end{array}$$
For the pairs $(N, \zeta)$ of `HoldsWithBatchErrors` at $l = \mathsf b_{\mathsf{link}}$, $Z_N$ has zero knowledge (`StatefulProver.IsZeroKnowledge`) by $\mathcal S$ under $\mathcal I$, for every number $N'$ of instructions: for $t$-query $\mathcal A$ and sessions with $Z_N$ within $t'$ queries and $\min(k, N')$ instructions,
$$\Delta(\mathcal L_{\mathsf{Real}}, \mathcal L_{\mathsf{Ideal}}) \le \zeta(t, t', k).$$ -/
theorem publishedBoundEnforcingProversAreZeroKnowledge
    (files : AuxiliaryFiles) (name : Published) :
    let P := (publishedProtocols files).protocol name
    ∀ chosen, name.claim.bound.Covers chosen →
    ∃ simulator : StatefulSimulator _ _ (BatchInstruction P.iop) _,
      (∀ state p number number', let S := simulator.simulateProof state
        S (.inl (some (p, number))) = S (.inl (some (p, number')))) ∧
      ∀ x ∈ P.provers,
      let Z := P.iop.boundEnforcingProver P.IsCorrectlyScored x.provers chosen
        .univ
      (∀ steps, (Z steps).QueryBound (2 ^ 66) (2 ^ 55) ∧
        ∀ hash, ∀ keys ∈ P.iop.generateKeys.evaluate hash,
        ∀ own batches published instructions, (published, instructions) ∈
            (Z steps).possibleRuns hash keys (own, batches) →
          P.iop.InstructionsPass chosen own.val hash keys published
            instructions) ∧
      let Hidden steps ζ := ∀ instructions, (Z steps).IsZeroKnowledge
        P.iop.generateKeys simulator instructions ζ
      HoldsWithBatchErrors Hidden chosen.links := by
  with_reducible_and_instances exact @Bridged.publishedBoundEnforcingProversAreZeroKnowledge files name

/-! **Delayed disclosure gives the proofs of the given prover.** Let $Z$ be a prover with a state. Take any divisions (`Divided`) $y \mapsto (c(y), \iota(y))$ of instances into a common component and disclosable items, and $\pi \mapsto (c'(\pi), o(\pi))$ of proofs into a common component and item components. Let $Z'$ be $Z$ with delayed disclosure for $N$ proving steps (`StatefulProver.disclosingLater`).
Query bounds of $Z$ are query bounds of $Z'$ (`StatefulProver.QueryBound`).
Take $H$, keys $K$, a session $S'$ with $Z'$ within $t'$ queries, and $v' \in \operatorname{supp} \mathsf{Real}^H(S', K)$ (`StatefulProver.Session.real`). Then there are a session $S$ with $Z$ within $t'$ queries and $N$ proofs, at the same secrets of $Z$, and $v \in \operatorname{supp} \mathsf{Real}^H(S, K)$ with pairs $(y_i, \pi_i)_{i < m}$, such that the following holds.

- $\mathsf{pub}_{v'} = \mathsf{pub}_v$.
- $v'$ has $m$ proving steps $(\gamma_i, h_i)$, in order, with answers $a_i$, and for all $i < m$, $\gamma_i = c(y_i)$ and $a_i = \big(c'(\pi_i), (o(\pi_i)_j)_{j \ge |\iota(y_i)|}\big)$.
- For each disclosure instruction $(i, e)$ in $v'$, we have $i < m$ and $e \in \iota(y_i)$. Let $j$ be least with $\iota(y_i)_j = e$. The item components of its answer are $(o(\pi_i)_j)$, or $()$ if $j \ge |o(\pi_i)|$. -/
theorem delayedDisclosurePreservesProofs
    {Keys Published X Proof Common Item Common' Own : Type}
    (Z : StatefulProver Keys Published X Proof)
    (read : X → Divided Common Item) (split : Proof → Divided Common' Own)
    (steps : ℕ) :
    let Z' := Z.disclosingLater read split steps
    (∀ a b, Z.QueryBound a b → Z'.QueryBound a b) ∧
    let provingStep : (Common × ℕ ⊕ ℕ × Item) × (Option Common' × List Own) →
        Option (Common × Option Common' × List Own)
      | (.inl (common, _), answer) => some (common, answer)
      | (.inr _, _) => none
    let undisclosed : X × Proof → Common × Option Common' × List Own
      | (x, proof) => ((read x).common, some (split proof).common,
        (split proof).items.drop (read x).items.length)
    ∀ hash keys t' k (session : Z'.Session t' k),
    ∀ view ∈ ((session.real keys).run hash).support,
    ∃ early : Z.Session t' steps,
      (let (secrets, _) := session.secrets; early.secrets = secrets) ∧
    ∃ all ∈ ((early.real keys).run hash).support, view.key = all.key ∧
      view.proofs.filterMap provingStep = all.proofs.map undisclosed ∧
      ∀ i item answer, (.inr (i, item), answer) ∈ view.proofs →
        ∃ x proof, all.proofs[i]? = some (x, proof) ∧
          item ∈ (read x).items ∧ let (_, own) := answer; own =
            (((read x).items.zip (split proof).items).lookup item).toList := by
  with_reducible_and_instances exact @Bridged.delayedDisclosurePreservesProofs Keys Published X Proof Common Item Common' Own Z read split steps

/-! **Refused instances get no proof and reveal only the refusal.** Let $\mathsf{Note}$ be an algorithm for refusal notes with query bound $c$. There is a map $\mathcal S \mapsto \mathcal S'$ on simulators (`StatefulSimulator`) such that the following holds. Let $Z$ be a prover with a state, $N \in \mathbb{N}$, and $Z'$ the testing prover (`StatefulProver.testing`).
For all secrets $x$, earlier instances $\bar y$ of $Z'$, instances $y$ of $Z$ and witnesses $u$,
$$\exists!\, d \in \{0, 1\} :\ \mathsf{Adm}_{Z'}(x, \bar y, (y, d), u).$$
Let $(\mathsf{pub}, L) \in \mathsf{Exec}_{Z'}(H, K, x)$ (`StatefulProver.possibleRuns`), and let $L^+$ list the pairs $(y, z)$ for the entries $((y, d), z)$ of $L$ where $z$ is a proof. In each entry, $z$ is a proof if and only if $d = 1$, and
$$(\mathsf{pub}, L^+) \in \mathsf{Exec}_Z(H, K, x), \qquad |L^+| \le N.$$
If $Z$ has the query bounds $a$ and $b$, then $Z'$ has $a$ and $\max(b, c)$ (`StatefulProver.QueryBound`).
Let $Z$ have zero knowledge by $\mathcal S$ for $N$ proofs with error $\zeta$ (`StatefulProver.IsZeroKnowledge`). Then $Z'$ has zero knowledge by $\mathcal S'$ under the same indexer, for every number $N'$ of instances: for $t$-query $\mathcal A$ and sessions with $Z'$ within $t'$ queries and $\min(k, N')$ instances,
$$\Delta(\mathcal L_{\mathsf{Real}}, \mathcal L_{\mathsf{Ideal}}) \le \zeta(t, t' + c k, \min(k, N)).$$ -/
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
      ∀ index simulator (ζ : (t t' k : ℕ) → ℝ≥0∞) N',
        let ζ' t t' k := ζ t (t' + c * k) (min k N)
        Z.IsZeroKnowledge index simulator N ζ →
        Z'.IsZeroKnowledge index (lift simulator) N' ζ' := by
  with_reducible_and_instances exact @Bridged.refusalsPreserveZeroKnowledge Keys Published Instance Proof Note note c few

/-! **Missing proofs are rejected, and requests that are admitted alone are admitted together.** Take any IOP and any $H$. A proof whose batch string is empty doesn't pass the full request check (`HolographicProtocol.checkAll`) and is rejected by the verifier of a request (`HolographicProtocol.verifyRequest`), whatever the other inputs are.
Let $P$ be a protocol whose batches conform to batch shapes (`ExplicitProtocol.FormsBatches`), and $Z$ a batch prover for its IOP (`HolographicProtocol.batchProver`), with chosen proof bound $\mathsf b$ and any condition for valid requests. Take secrets $x$, earlier proving steps $\bar y$ after which $\mathsf b$ admits a batch step (`ChosenProofBound.Admits`), a batch layout $p$, and $D = ((i_j, r_j))_{j < l}$ with distinct slots $i_j$. Then
$$\begin{array}{l} \big(\forall j < l\ \exists u :\ \mathsf{Adm}_Z(x, \bar y, (p, ((i_j, r_j))), u)\big) \\ \implies \exists u :\ \mathsf{Adm}_Z(x, \bar y, (p, D), u). \end{array}$$ -/
theorem missingProofsAreRejected :
    (∀ (P : HolographicProtocol) hash r,
      (∀ C C' (proof : P.Proof) opening, proof.strings.batch = [] →
        (decides (P.checkAll C C' r proof opening)).evaluate hash = false) ∧
      ∀ p key cm cm' (proof : RequestProof), proof.batch = [] →
        (P.verifyRequest p key cm cm' r proof).evaluate hash = false) ∧
    ∀ claim (P : ExplicitProtocol claim) shapes, P.FormsBatches shapes →
    ∀ IsValid provers bound secrets x earlier p
        (kept : List (ℕ × ProofRequest)),
      let Z := P.iop.batchProver IsValid provers bound secrets
      let (slots, _) := kept.unzip
      bound.Admits earlier (some (p, kept)) → slots.Nodup →
      (∀ item ∈ kept, ∃ batch, Z.Admits x earlier (some (p, [item])) batch) →
      ∃ batch, Z.Admits x earlier (some (p, kept)) batch := by
  with_reducible_and_instances exact @Bridged.missingProofsAreRejected

/-! **Leakage bound: instances with few possible values reveal little about the secrets.** Let $l, N \in \mathbb N$, and let $Z_0, \dots, Z_l$ be provers with a state (`StatefulProver`). Let each have zero knowledge for $N$ proofs with error $\zeta : \mathbb N^3 \to [0, \infty]$, for the same indexer $\mathcal I$, which returns keys $K$ or $\bot$, and simulator $\mathcal S$ (`StatefulProver.IsZeroKnowledge`).
Let $t, t', k, m \in \mathbb N$. Let an adversary $\mathcal A$ be given $K$, make at most $t$ queries (`Bounded`), and return for each $i \le l$ a session $S_i$ with $Z_i$, within $t'$ queries and $\min(k, N)$ proofs (`StatefulProver.Session`). Let all $S_i$ have the same verifier map $\tilde{\mathcal V}$ and the same number of proofs. For a view $v$ (`InstanceView`), let $y_i(v)$ be the next instance of $S_i$ on $v$, or $\bot$ for none, and let
$$\forall v :\quad \#\{y_i(v) : i \le l\} \le m.$$
Let $f$ be any function from keys, a verifier map and a view to $\{0, \dots, l\}$. The algorithms run as follows, with a hash function $H$.

1. An index $i \in \{0, \dots, l\}$ is drawn uniformly.
2. The indexer makes keys $K$. If it refuses, the adversary loses.
3. Given $K$, $\mathcal A$ returns the sessions $S_0, \dots, S_l$ (`afterIndexer`).
4. The real execution of $S_i$ with $K$ (`StatefulProver.Session.real`) returns a view $v$.

The adversary _wins_ if $f(K, \tilde{\mathcal V}, v) = i$. For a random oracle $H$ (`Prob`) it wins with probability at most
$$\frac{m^k}{l + 1} + \zeta(t, t', k).$$ -/
theorem fewInstancesLeakLittle {Keys Published Instance Proof : Type} {l : ℕ}
    (Z : Fin (l + 1) → StatefulProver Keys Published Instance Proof)
    (index simulator N) (ζ : (t t' k : ℕ) → ℝ≥0∞)
    (hidden : ∀ i, (Z i).IsZeroKnowledge index simulator N ζ)
    (t t' k m : ℕ) (adversary : Keys → Bounded t
      {x : ∀ i, (Z i).Session t' (min k N) //
        (∀ i, (x i).verifier = (x 0).verifier ∧
          (x i).proofs = (x 0).proofs) ∧
        ∀ view, {y | ∃ i, (x i).nextInstance view = y}.ncard ≤ m})
    (guess : Keys → (Published → InstanceVerifier Instance Proof) →
      InstanceView Published Instance Proof → Fin (l + 1)) :
    let game (i : Fin (l + 1)) : RandomizedAlgorithm Prop := do
      let some (keys, x) ← afterIndexer index adversary | pure False
      let view ← (x.val i).real keys
      pure (guess keys (x.val i).verifier view = i)
    (∑ i, Prob (game i) {won | won}) / (l + 1) ≤
      m ^ k / (l + 1) + ζ t t' k := by
  with_reducible_and_instances exact @Bridged.fewInstancesLeakLittle Keys Published Instance Proof l Z index simulator N ζ hidden t t' k m adversary guess

end Statements
