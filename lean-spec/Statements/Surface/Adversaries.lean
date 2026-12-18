-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Parts are from Alessandro Chiesa, Giacomo Fenzi and Guy Weissenberg (CREDITS.md). Cf. VCV-io (Copyright (c) 2024, 2025 Devon Tuma; Apache-2.0) for a part.
import Statements.Surface.Common

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements.Surface

/-! **Probability of winning.** A _game_ is a randomized oracle algorithm (`RandomizedAlgorithm`) whose result is a proposition. Its probability of winning is the probability (`Prob`) that this proposition is true. Inside a game, a deterministic algorithm runs as a randomized one without draws (`DeterministicAlgorithm.toRandomized`). -/
def Pr (game : RandomizedAlgorithm Prop) : ℝ≥0∞ := Prob game {won | won}
instance : MonadLift DeterministicAlgorithm RandomizedAlgorithm where
  monadLift := DeterministicAlgorithm.toRandomized

/-! **Two-stage adversaries.** Let $t \in \mathbb N$ and let $H$ be the hash function. A _two-stage adversary_ is a pair $\mathcal A = (\mathcal A_1, \mathcal A_2)$ with a set of states $\mathsf{st}$. On an input $x$, the first stage $\mathcal A_1^H(x)$ is a $t$-query algorithm (`Bounded`) that returns an output and a state $\mathsf{st}$. The second stage $\mathcal A_2(\mathsf{st})$ runs later. Each game says what $x$ and the output are, and which kind of algorithm $\mathcal A_2(\mathsf{st})$ is. In the games on model binding, constraint binding and knowledge soundness the stages are the _cheating committer_ $\tilde{\mathcal C}$ and the _cheating prover_ $\tilde{\mathcal P}$, with query bounds $t_{\mathcal C}$ and $t_{\mathcal P}$. -/
structure StatefulAdversary (Input Output : Type) (t : ℕ)
    (SecondStage : Type) where
  State : Type
  firstStage : Input → Bounded t (Output × State)
  secondStage : State → SecondStage

/-! **An algorithm after the indexer.** Let $H$ be the hash function, $t \in \mathbb N$, $\mathcal I$ an indexer (`BatchArgument`), which returns keys $K$, and $A(K)$ a $t$-query algorithm (`Bounded`) for each $K$. The algorithm $(\mathcal I; A)^H$ runs $K \gets \mathcal I^H$, then $x \gets A^H(K)$, and returns $(K, x)$. Indexers never refuse. -/
def afterIndexer {Keys Output : Type} {t}
    (index : DeterministicAlgorithm Keys)
    (adversary : Keys → Bounded t Output) :
    RandomizedAlgorithm (Keys × Output) := do
  let keys ← index
  pure (keys, ← (adversary keys).val)

/-! **Adaptive adversaries.** Let sets of messages $m$, of replies and of outputs $b$ be given. An _adaptive adversary_ is a well-founded tree of moves:

- $\mathsf{done}(b)$, a leaf;
- $\mathsf{query}(z)$ for a bit string $z$ (`BitString`), with a subtree for each answer (`Digest`);
- $\mathsf{draw}(j)$ for $j \in \mathbb N$, with a subtree for each element of $\{0, \dots, j\}$;
- $\mathsf{send}(m)$, with a subtree for each reply. -/
inductive AdaptiveAdversary (Message Reply Output : Type) : Type
  | done (output : Output)
  | query (input : BitString)
      (next : Digest → AdaptiveAdversary Message Reply Output)
  | sample (bound : ℕ)
      (next : Fin (bound + 1) → AdaptiveAdversary Message Reply Output)
  | send (message : Message)
      (next : Reply → AdaptiveAdversary Message Reply Output)

/-! **Adaptive adversaries with bounds.** Let $t, k \in \mathbb N$. An _adaptive $(t, k)$-algorithm_ is an adaptive adversary (`AdaptiveAdversary`) that makes at most $t$ queries and sends at most $k$ messages on every path. Unless a set of outputs is named, it has one element. -/
def AdaptiveAdversary.Bound {Message Reply Output : Type} :
    AdaptiveAdversary Message Reply Output → (t k : ℕ) → Prop
  | .done _, _, _ => True
  | .query _ next, t, k => 0 < t ∧ ∀ x, (next x).Bound (t - 1) k
  | .sample _ next, t, k => ∀ x, (next x).Bound t k
  | .send _ next, t, k => 0 < k ∧ ∀ x, (next x).Bound t (k - 1)
abbrev BoundedAdaptive (t k : ℕ) (Message Reply : Type)
    (Output : Type := Unit) : Type :=
  {A : AdaptiveAdversary Message Reply Output // A.Bound t k}

/-! **An adaptive adversary against a verifier.** Let $A$ be an adaptive adversary (`AdaptiveAdversary`), whose messages $m$ are called _submissions_ here, $H$ a hash function, and $F$ a deterministic oracle algorithm (`DeterministicAlgorithm`) that replies to $m$ with $F^H(m)$. The execution $L \gets A^{H, F}$ has uniform draws, answers queries by $H$ and submissions by $F^H$, and returns the list $L$ of pairs $(m, F^H(m))$ for the submissions of $A$, in order. -/
def AdaptiveAdversary.submissions {Message Reply Output : Type}
    (verifier : Message → DeterministicAlgorithm Reply) :
    AdaptiveAdversary Message Reply Output →
      RandomizedAlgorithm (List (Message × Reply))
  | .done _ => pure []
  | .query input next => do
    let answer ← RandomizedAlgorithm.query input .done
    (next answer).submissions verifier
  | .sample bound next => do
    let draw ← RandomizedAlgorithm.sample bound .done
    (next draw).submissions verifier
  | .send message next => do
    let reply ← verifier message
    pure ((message, reply) :: (← (next reply).submissions verifier))

/-! **An adaptive adversary against a prover or a simulator.** Take sets of states $\mathsf{st}$, instances $y$, witnesses $u$ and proofs $\pi$, and the hash function $H$. Let three maps be given: a predicate $\mathsf{Adm}(\vec y, y, u)$ for lists $\vec y$ of instances, a function $\mathsf{prog}(\mathsf{st}, z) \in \{0, 1\}^{256} \cup \{\bot\}$ for bit strings $z$, and a randomized oracle algorithm $(\pi, \mathsf{st}') \gets \mathsf{Prove}^H(\mathsf{st}, y, u)$ (`RandomizedAlgorithm`) with a new state $\mathsf{st}'$. Let $A$ be an adaptive adversary (`AdaptiveAdversary`) that sends pairs $(y, u)$ and gets proofs as replies. The _interaction_ from $(A, \vec y, \mathsf{st})$ depends on the move at the root of $A$.

- At $\mathsf{done}(b)$, it returns the output $b$.
- At $\mathsf{query}(z)$, the answer is $\mathsf{prog}(\mathsf{st}, z)$ if this isn't $\bot$, and $H(z)$ otherwise.
- At $\mathsf{draw}(j)$, the answer is uniform in $\{0, \dots, j\}$.
- At $\mathsf{send}(y, u)$, it returns $\bot$ unless $\mathsf{Adm}(\vec y, y, u)$ holds. Otherwise the reply is $\pi$ from $\mathsf{Prove}^H(\mathsf{st}, y, u)$, the state becomes $\mathsf{st}'$, and $y$ is appended to $\vec y$.

Unless it has returned, it goes on in the subtree for the answer or reply. -/
def AdaptiveAdversary.interact {Instance Witness Proof Output State : Type}
    (Admits : (earlier : List Instance) → Instance → Witness → Prop)
    (programmed : State → BitString → Option Digest)
    (prove : State → Instance → Witness →
      RandomizedAlgorithm (Proof × State)) :
    AdaptiveAdversary (Instance × Witness) Proof Output →
      (earlier : List Instance) → State → RandomizedAlgorithm (Option Output)
  | .done output, _, _ => pure (some output)
  | .query input next, earlier, state => do
    let answer ← (programmed state input).elim (.query input .done) pure
    (next answer).interact Admits programmed prove earlier state
  | .sample bound next, earlier, state => do
    let draw ← RandomizedAlgorithm.sample bound .done
    (next draw).interact Admits programmed prove earlier state
  | .send (x, u) next, earlier, state => do
    if Admits earlier x u then
      let (proof, state) ← prove state x u
      (next proof).interact Admits programmed prove (earlier ++ [x]) state
    else pure none

/-! **Provers with a state.** Let sets of keys $K$, of _published values_ $\mathsf{pub}$, of instances $y$ and of proofs $\pi$ be given. A _prover with a state_ $Z$ has secrets $x$, witnesses $u$, states $\mathsf{st}, \mathsf{st}'$ and two randomized oracle algorithms (`RandomizedAlgorithm`) $Z.\mathsf{Start}$ and $Z.\mathsf{Prove}$, with access to the hash function $H$:
$$\begin{aligned}
(\mathsf{pub}, \mathsf{st}) &\gets Z.\mathsf{Start}^H(K, x), \\
(\pi, \mathsf{st}') &\gets Z.\mathsf{Prove}^H(K, \mathsf{st}, y, u).
\end{aligned}$$
For a list $\vec y$ of earlier instances, a predicate $\mathsf{Adm}(x, \vec y, y, u)$ says that $(y, u)$ is _admitted_ after them. -/
structure StatefulProver (Keys Published Instance Proof : Type) where
  (Secrets Witness State : Type)
  start : Keys → Secrets → RandomizedAlgorithm (Published × State)
  prove : Keys → State → Instance → Witness →
    RandomizedAlgorithm (Proof × State)
  Admits : Secrets → (earlier : List Instance) → Instance → Witness → Prop

/-! **Possible executions of a prover with a state.** Let $Z$ be a prover with a state (`StatefulProver`) with predicate $\mathsf{Adm}$, $H$ a hash function, $K$ keys, $x$ secrets and $\mathsf{pub}$ a published value. Write $\operatorname{supp}$ for the set of results of positive probability. For lists $L$ of pairs of instance and proof and states $\mathsf{st}$, the relation "$Z$ _reaches_ $(L, \mathsf{st})$" is the least one with both of the following.

- If $(\mathsf{pub}, \mathsf{st}) \in \operatorname{supp} Z.\mathsf{Start}^H(K, x)$, then $Z$ reaches $((), \mathsf{st})$, with the empty list $()$.
- Let $Z$ reach $(L, \mathsf{st})$, let $\vec y$ be the instances in $L$, and let an instance $y$ and a witness $u$ have $\mathsf{Adm}(x, \vec y, y, u)$. If $(\pi, \mathsf{st}') \in \operatorname{supp} Z.\mathsf{Prove}^H(K, \mathsf{st}, y, u)$, then $Z$ reaches $(L \,\|\, (y, \pi), \mathsf{st}')$.

The _possible executions_ form the set $\mathsf{Exec}_Z(H, K, x)$ of pairs $(\mathsf{pub}, L)$ such that $Z$ reaches $(L, \mathsf{st})$ for some $\mathsf{st}$. -/
inductive StatefulProver.Reaches {Keys Published Instance Proof}
    (Z : StatefulProver Keys Published Instance Proof) (hash : Hash)
    (keys : Keys) (secrets : Z.Secrets) (published : Published) :
    List (Instance × Proof) → Z.State → Prop
  | start (state)
      (started : (published, state) ∈
        ((Z.start keys secrets).run hash).support) :
      Z.Reaches hash keys secrets published [] state
  | step (earlier state x u proof next)
      (before : Z.Reaches hash keys secrets published earlier state)
      (admitted : Z.Admits secrets (earlier.map Prod.fst) x u)
      (proved : (proof, next) ∈ ((Z.prove keys state x u).run hash).support) :
      Z.Reaches hash keys secrets published (earlier ++ [(x, proof)]) next
def StatefulProver.possibleRuns {Keys Published Instance Proof}
    (Z : StatefulProver Keys Published Instance Proof) (hash : Hash)
    (keys : Keys) (secrets : Z.Secrets) :
    Set (Published × List (Instance × Proof)) :=
  {(published, steps) |
    ∃ state, Z.Reaches hash keys secrets published steps state}

/-! **Malicious verifiers and the real experiment.** Let $t, t', k \in \mathbb N$, and let sets of keys $K$, secrets $x$, published values $\mathsf{pub}$, messages, proofs and outputs be given. A _malicious verifier_ with bounds $(t, t', k)$ is a two-stage adversary $(\mathcal A_1, \mathcal A_2)$ (`StatefulAdversary`). Here $\mathcal A_1(K)$ is a $t$-query algorithm that returns secrets $x$ and a state $\mathsf{st}$, and each $\mathcal A_2(\mathsf{st}, \mathsf{pub})$ is an adaptive $(t', k)$-algorithm (`BoundedAdaptive`) that sends messages, gets proofs as replies, and ends with an output.

Take an indexer $\mathcal I$ that returns keys, a prover with a state $Z$ (`StatefulProver`) with predicate $\mathsf{Adm}$, and a malicious verifier whose messages are pairs of instance and witness of $Z$. The _real experiment_, with the hash function $H$, is as follows.

1. Run $(K, (x, \mathsf{st})) \gets (\mathcal I; \mathcal A_1)^H$ (`afterIndexer`).
2. Run $(\mathsf{pub}, \mathsf{st}_Z) \gets Z.\mathsf{Start}^H(K, x)$, with the state $\mathsf{st}_Z$ of $Z$.
3. Output the result of the interaction (`AdaptiveAdversary.interact`) from $(\mathcal A_2(\mathsf{st}, \mathsf{pub}), (), \mathsf{st}_Z)$, with the empty list $()$, the predicate $\mathsf{Adm}(x, \cdot)$, no programmed answer, and $Z.\mathsf{Prove}^H(K, \cdot)$. -/
abbrev MaliciousVerifier (Keys Secrets Published Message Proof Output : Type)
    (t t' k : ℕ) : Type 1 :=
  StatefulAdversary Keys Secrets t
    (Published → BoundedAdaptive t' k Message Proof Output)
def StatefulProver.realGame {Keys Published Instance Proof Output : Type}
    (Z : StatefulProver Keys Published Instance Proof)
    (index : DeterministicAlgorithm Keys) {t t' k}
    (adversary : MaliciousVerifier Keys Z.Secrets Published
      (Instance × Z.Witness) Proof Output t t' k) :
    RandomizedAlgorithm (Option Output) := do
  let (keys, secrets, state) ← afterIndexer index adversary.firstStage
  let (published, own) ← Z.start keys secrets
  let unprogrammed (_ : Z.State) (_ : BitString) := none
  (adversary.secondStage state published).val.interact (Z.Admits secrets)
    unprogrammed (Z.prove keys) [] own

/-! **Zero knowledge.** Take an indexer $\mathcal I$ that returns keys $K$, a prover with a state $Z$ (`StatefulProver`) with predicate $\mathsf{Adm}$, and a simulator $\mathcal S$ (`StatefulSimulator`) with programmed answers $\mathsf{prog}$. The prover $Z$ has _zero knowledge_ by $\mathcal S$ with error $\zeta : \mathbb N^3 \to [0, \infty]$ if the following holds for all $t, t', k \in \mathbb N$ and malicious verifiers $(\mathcal A_1, \mathcal A_2)$ with bounds $(t, t', k)$ (`StatefulProver.realGame`) that send pairs of instance and witness of $Z$ and output a bit.
The _ideal experiment_, with the hash function $H$, is as follows.

1. Run $(K, (x, \mathsf{st})) \gets (\mathcal I; \mathcal A_1)^H$ (`afterIndexer`), which gives secrets $x$ of $Z$ and a state $\mathsf{st}$.
2. Run $(\mathsf{pub}, \mathsf{st}_{\mathcal S}) \gets \mathcal S.\mathsf{Start}^H(K)$, which gives a published value and a state of $\mathcal S$.
3. Output the result of the interaction (`AdaptiveAdversary.interact`) from $(\mathcal A_2(\mathsf{st}, \mathsf{pub}), (), \mathsf{st}_{\mathcal S})$, with the empty list $()$, the predicate $\mathsf{Adm}(x, \cdot)$, the answers $\mathsf{prog}$, and $\mathcal S.\mathsf{Prove}^H$, which is given the instance and not the witness.

Let $\mathcal L_{\mathsf{Real}}, \mathcal L_{\mathsf{Ideal}}$ be the laws of the outputs in $\{0, 1, \bot\}$ of the real and the ideal experiment, over $H$ and all draws (`Prob`). In statistical distance $\Delta$ (`statisticalDistance`),
$$\Delta(\mathcal L_{\mathsf{Real}}, \mathcal L_{\mathsf{Ideal}}) \le \zeta(t, t', k).$$ -/
def StatefulProver.IsZeroKnowledge {Keys Published Instance Proof : Type}
    (Z : StatefulProver Keys Published Instance Proof)
    (index : DeterministicAlgorithm Keys)
    (S : StatefulSimulator Keys Published Instance Proof)
    (ζ : (t t' k : ℕ) → ℝ≥0∞) : Prop :=
  ∀ (t t' k : ℕ) (adversary : MaliciousVerifier Keys Z.Secrets Published
      (Instance × Z.Witness) Proof Bool t t' k),
    let idealGame := do
      let (keys, secrets, state) ← afterIndexer index adversary.firstStage
      let (published, own) ← S.start keys
      let simulate (own : S.State) x (_ : Z.Witness) := S.simulateProof own x
      (adversary.secondStage state published).val.interact (Z.Admits secrets)
        S.programmed simulate [] own
    statisticalDistance (Prob (Z.realGame index adversary)) (Prob idealGame) ≤
      ζ t t' k

/-! **Commitment schemes.** Let sets of _commit keys_ $\mathsf{ck}$, of commitments $C, D$ and of proofs be given. A _commitment scheme_ for a set of secrets $x$ has a set of _openings_ $o$ and three deterministic oracle algorithms (`DeterministicAlgorithm`), with access to the hash function $H$ and results in $\{0, 1\}$:
$$\mathsf{Open}^H(\mathsf{ck}, C, x, o), \quad \mathsf{CV}^H(\mathsf{ck}, C, \pi_{\mathsf c}), \quad \mathsf{LV}^H(\mathsf{ck}, C, D, \lambda).$$
The first decides whether $x$ and $o$ open $C$. The _commit verifier_ $\mathsf{CV}$ decides on a _commit proof_ $\pi_{\mathsf c}$ for $C$. The _link verifier_ $\mathsf{LV}$ decides on a _link proof_ $\lambda$, by which $C$ is _renewed_ to $D$. -/
structure CommitmentScheme (Secret Key Commitment Proof : Type) where
  Opening : Type
  opens : Key → Commitment → Secret → Opening → DeterministicAlgorithm Bool
  verify : Key → Commitment → Proof → DeterministicAlgorithm Bool
  links : Key → (first renewed : Commitment) → Proof →
    DeterministicAlgorithm Bool

/-! **A commitment scheme binds the committer to one secret.** Take a commitment scheme (`CommitmentScheme`) with opening check $\mathsf{Open}$, an indexer $\mathcal I$ whose keys $K$ contain a commit key $\mathsf{ck}$, and an _extractor_ $\mathcal E$, a function that maps a commitment and a trace (`Trace`) to a secret or $\bot$. The scheme _binds the committer to one secret_ with $\mathcal E$ and error $\varepsilon : \mathbb N^2 \to [0, \infty]$ if the following holds for all $t_{\mathcal C}, t_{\mathcal P} \in \mathbb N$ and adversaries $(\tilde{\mathcal C}, \tilde{\mathcal P})$ (`StatefulAdversary`) with these query bounds.
All algorithms query a hash function $H$.

1. $\mathcal I$ makes keys $K$.
2. The trace $\mathsf{tr}$ records the queries and answers of steps 1 and 2 (`afterIndexer`). In step 2, $\tilde{\mathcal C}$ starts from $K$, names a commitment $C$, and hands a state $\mathsf{st}$ on.
3. $\tilde{\mathcal P}$, given $\mathsf{st}$, returns a secret $x$ and an opening $o$.

The adversary _wins_ if $\mathsf{Open}^H(\mathsf{ck}, C, x, o) = 1$ and $\mathcal E(C, \mathsf{tr}) \ne x$. For a random oracle $H$ it wins with probability at most $\varepsilon(t_{\mathcal C}, t_{\mathcal P})$ (`Pr`). This states that the commitment scheme is binding, in the form of straightline extractability. -/
def CommitmentScheme.IsBinding
    {Secret Key Commitment Proof Keys : Type}
    (S : CommitmentScheme Secret Key Commitment Proof)
    (index : DeterministicAlgorithm Keys) (commitKey : Keys → Key)
    (extractor : Commitment → Trace → Option Secret)
    (ε : (tC tP : ℕ) → ℝ≥0∞) : Prop :=
  ∀ (tC tP : ℕ) (adversary :
      StatefulAdversary Keys Commitment tC
        (Bounded tP (Secret × S.Opening))),
    Pr (do
        let ((keys, C, state), tr) ←
          (afterIndexer index adversary.firstStage).withTrace
        let (secret, opening) ← (adversary.secondStage state).val
        let opens ← S.opens (commitKey keys) C secret opening
        pure (opens = true ∧ extractor C tr ≠ some secret))
      ≤ ε tC tP

/-! **Knowledge soundness with an unbounded extractor, for commit proofs.** As for a scheme that binds the committer to one secret (`CommitmentScheme.IsBinding`), take a commitment scheme with commit verifier $\mathsf{CV}$, an indexer $\mathcal I$ whose keys $K$ contain a commit key $\mathsf{ck}$, and an extractor $\mathcal E$ from a commitment and a trace to a secret or $\bot$. Let $X$ be a set of secrets. The commit proofs are _knowledge sound_ for $X$ with $\mathcal E$ and error $\varepsilon : \mathbb N^2 \to [0, \infty]$ if the following holds for all $t_{\mathcal C}, t_{\mathcal P} \in \mathbb N$ and adversaries $(\tilde{\mathcal C}, \tilde{\mathcal P})$ (`StatefulAdversary`) with these query bounds.
All algorithms query a hash function $H$.

1. $\mathcal I$ makes keys $K$.
2. The trace $\mathsf{tr}$ records the queries and answers of steps 1 and 2 (`afterIndexer`). In step 2, $\tilde{\mathcal C}$ starts from $K$, names a commitment $C$, and hands a state $\mathsf{st}$ on.
3. $\tilde{\mathcal P}$, given $\mathsf{st}$, returns a commit proof $\pi_{\mathsf c}$.

The adversary _wins_ if $\mathsf{CV}^H(\mathsf{ck}, C, \pi_{\mathsf c}) = 1$ and $\mathcal E(C, \mathsf{tr}) \notin X$, where $\bot \notin X$. For a random oracle $H$ it wins with probability at most $\varepsilon(t_{\mathcal C}, t_{\mathcal P})$ (`Pr`). -/
def CommitmentScheme.HasKnowledgeSoundProofs
    {Secret Key Commitment Proof Keys : Type}
    (S : CommitmentScheme Secret Key Commitment Proof)
    (index : DeterministicAlgorithm Keys) (commitKey : Keys → Key)
    (IsMember : Secret → Prop)
    (extractor : Commitment → Trace → Option Secret)
    (ε : (tC tP : ℕ) → ℝ≥0∞) : Prop :=
  ∀ (tC tP : ℕ) (adversary :
      StatefulAdversary Keys Commitment tC (Bounded tP Proof)),
    Pr (do
        let ((keys, C, state), tr) ←
          (afterIndexer index adversary.firstStage).withTrace
        let proof ← (adversary.secondStage state).val
        let accepted ← S.verify (commitKey keys) C proof
        pure (accepted = true ∧ ¬ ∃ secret ∈ extractor C tr, IsMember secret))
      ≤ ε tC tP

end Statements.Surface
