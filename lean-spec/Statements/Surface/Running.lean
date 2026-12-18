-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Surface.Adversaries
import Statements.Running
import Statements.Testing
import Statements.SlotsLater
import Statements.Slots

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements.Surface
variable {Keys Published Instance Proof : Type}

/-! **Query bounds of a prover with a state.** Write $\mathsf q(A) \le t$ if the algorithm $A$ makes at most $t \in \mathbb{N}$ queries (`RandomizedAlgorithm.QueryBound`). Let $Z$ be a prover with a state, with algorithms $Z.\mathsf{Start}$ and $Z.\mathsf{Prove}$ (`StatefulProver`), and $a, b \in \mathbb{N}$. $Z$ has the _query bounds_ $a$ and $b$ if for all keys $K$, secrets $x$, states $\mathsf{st}$, instances $y$ and witnesses $u$
$$\mathsf q(Z.\mathsf{Start}(K, x)) \le a, \qquad \mathsf q(Z.\mathsf{Prove}(K, \mathsf{st}, y, u)) \le b.$$ -/
def StatefulProver.QueryBound
    (Z : StatefulProver Keys Published Instance Proof) (a b : ℕ) : Prop :=
  (∀ keys secrets, (Z.start keys secrets).QueryBound a) ∧
    ∀ keys state x u, (Z.prove keys state x u).QueryBound b

/-! **Idle instances and activity bounds.** Let $Z$ be a prover with a state, with proving algorithm $Z.\mathsf{Prove}$ and predicate $\mathsf{Adm}_Z$ for admitted pairs (`StatefulProver`). Write $\mathsf q(A) \le 0$ if the algorithm $A$ makes no query. Let $I$ be a set of instances, the _idle instances_, and $\ell \in \mathbb{N} \cup \{\infty\}$. $Z$ _has the activity bound_ $\ell$ for $I$ if for all keys $K$, states $\mathsf{st}$, secrets $x$, $j \in \mathbb{N}$, instances $y_1, \dots, y_j, y$ and witnesses $u$
$$\begin{array}{l} y \in I \implies \mathsf q(Z.\mathsf{Prove}(K, \mathsf{st}, y, u)) \le 0, \\ y \notin I \wedge \mathsf{Adm}_Z(x, (y_1, \dots, y_j), y, u) \\ \qquad \implies \#\{i \in \{1, \dots, j\} : y_i \notin I\} < \ell. \end{array}$$ -/
def StatefulProver.WorksAtMost
    (Z : StatefulProver Keys Published Instance Proof)
    (idle : Set Instance) (active : ℕ∞) : Prop :=
  (∀ keys state, ∀ x ∈ idle, ∀ u, (Z.prove keys state x u).QueryBound 0) ∧
    ∀ secrets earlier, ∀ x ∉ idle, ∀ u, Z.Admits secrets earlier x u →
      earlier.countP (· ∉ idle) < active

/-! **Provers under a further condition.** Let $Z$ be a prover with a state, with predicate $\mathsf{Adm}$ (`StatefulProver`). Let $\mathsf{Alw}$ be a predicate on the same arguments: secrets $x$, a list $\vec y$ of earlier instances, an instance $y$ and a witness $u$. $Z$ _under the condition_ $\mathsf{Alw}$ acts as $Z$, and its predicate is
$$\mathsf{Adm}(x, \vec y, y, u) \wedge \mathsf{Alw}(x, \vec y, y, u).$$ -/
def StatefulProver.restrictedTo
    (Z : StatefulProver Keys Published Instance Proof)
    (Allows : Z.Secrets → (earlier : List Instance) → Instance → Z.Witness →
      Prop) : StatefulProver Keys Published Instance Proof :=
  { Z with
    Admits x earlier y u := Z.Admits x earlier y u ∧ Allows x earlier y u }

/-! **Indistinguishable provers.** Let $(Z_j)_{j \in J}$ be a family of provers with a state (`StatefulProver`) over an index set $J$, for the same keys, published values, instances and proofs, with predicates $\mathsf{Adm}_j$ for admitted pairs.

For $i \in J$, the prover $Z^{(i)}$ has secrets $(x_j)_j$ and witnesses $(u_j)_j$, with secrets $x_j$ and a witness $u_j$ of $Z_j$ for each $j \in J$. It acts as $Z_i$ on $x_i$ and $u_i$. It admits an instance $y$ with $(u_j)_j$ after a list $\vec y$ of instances if $\mathsf{Adm}_j(x_j, \vec y, y, u_j)$ holds for all $j$.
The provers are _indistinguishable_ under an indexer $\mathcal I$ with error $\delta : \mathbb N^3 \to [0, \infty]$ if the following holds for all $t, t', k \in \mathbb N$ and malicious verifiers with bounds $(t, t', k)$ that pick such secrets, send pairs $(y, (u_j)_j)$ and output a bit. Let $\mathcal L_i$ be the law (`Prob`) of the output of the real experiment with $\mathcal I$ and $Z^{(i)}$ (`StatefulProver.realGame`). For all $i, j \in J$, in statistical distance $\Delta$ (`statisticalDistance`),
$$\Delta(\mathcal L_i, \mathcal L_j) \le \delta(t, t', k).$$ -/
def StatefulProver.selected {ι : Type}
    (Z : ι → StatefulProver Keys Published Instance Proof) (i : ι) :
    StatefulProver Keys Published Instance Proof where
  Secrets := ∀ j, (Z j).Secrets
  Witness := ∀ j, (Z j).Witness
  State := (Z i).State
  start keys secrets := (Z i).start keys (secrets i)
  prove keys state x u := (Z i).prove keys state x (u i)
  Admits secrets earlier x u := ∀ j, (Z j).Admits (secrets j) earlier x (u j)
def AreIndistinguishable {ι : Type}
    (Z : ι → StatefulProver Keys Published Instance Proof)
    (index : DeterministicAlgorithm Keys) (δ : (t t' k : ℕ) → ℝ≥0∞) : Prop :=
  ∀ (t t' k : ℕ) (adversary : MaliciousVerifier Keys (∀ j, (Z j).Secrets)
      Published (Instance × ∀ j, (Z j).Witness) Proof Bool t t' k),
    let game i := (StatefulProver.selected Z i).realGame index adversary
    ∀ i j, statisticalDistance (Prob (game i)) (Prob (game j)) ≤ δ t t' k

/-! **One prover of a family, with few possible instances.** Let $(Z_j)_{j \in J}$ be a family of provers with a state (`StatefulProver`) over an index set $J$, for the same keys, published values, instances and proofs, with predicates $\mathsf{Adm}_j$ for admitted pairs. Let $m \in \mathbb N$ and $i \in J$. The prover $Z^{(i, m)}$ has secrets $(x_j)_j$, instances $(y_j)_j$ and witnesses $(u_j)_j$, with secrets $x_j$, an instance $y_j$ and a witness $u_j$ of $Z_j$ for each $j \in J$. It acts as $Z_i$ on $x_i$, $y_i$ and $u_i$, and returns $y_i$ with the proof. Let $\bar y$ list the components at $i$ of the earlier instances, and let $\#$ count a finite set and be $0$ on an infinite one. The prover admits $(y_j)_j$ with $(u_j)_j$ if
$$\#\{y_j : j \in J\} \le m \ \wedge\ \mathsf{Adm}_i(x_i, \bar y, y_i, u_i).$$
A step that isn't admitted counts as a loss of the adversary, and what it shows isn't bounded. -/
def StatefulProver.hiddenAmong {ι : Type}
    (Z : ι → StatefulProver Keys Published Instance Proof) (m : ℕ) (i : ι) :
    StatefulProver Keys Published (ι → Instance) (Instance × Proof) where
  Secrets := ∀ j, (Z j).Secrets
  Witness := ∀ j, (Z j).Witness
  State := (Z i).State
  start keys secrets := (Z i).start keys (secrets i)
  prove keys state x u := do
    let (proof, state) ← (Z i).prove keys state (x i) (u i)
    pure ((x i, proof), state)
  Admits secrets earlier x u := (Set.range x).ncard ≤ m ∧
    (Z i).Admits (secrets i) (earlier.map (· i)) (x i) (u i)

/-! **Provers with secret seeds.** Let $Z$ be a prover with a state, with algorithms $Z.\mathsf{Start}$ and $Z.\mathsf{Prove}$ (`StatefulProver`), $F$ a seed format (`SeedFormat`) and $I$ a set of idle instances (`StatefulProver.WorksAtMost`). The prover $Z$ _with secret seeds_ computes the random numbers of $Z$ from secret seeds. Its secrets are pairs $(x, \Theta)$ of secrets $x$ of $Z$ and a seed schedule $\Theta$ (`SeedSchedule`). It has the witnesses of $Z$, and admits at $(x, \Theta)$ what $Z$ admits at $x$. Its state is $(\Theta, \mathsf{st}, \mathsf{sd})$ with a state $\mathsf{st}$ of $Z$ and a seed state $\mathsf{sd}$, initially $\mathsf{sd}_0$, which includes the prover history (`SeedState`). The addition of secret seeds $\mathsf{Add}_{F, \Theta}$ (`SeedFormat.addSeeds`) and the execution $A_{F, \Theta}$ of an algorithm $A$ (`SeedFormat.run`) read and update $\mathsf{sd}$. Take a hash function $H$, keys $K$, an instance $y$ and a witness $u$. The published value $\mathsf{pub}$ and the proof $\pi$ are computed as follows.
$$\begin{array}{ll}
\mathsf{Start}: & \mathsf{sd} := \mathsf{sd}_0;\ \mathsf{Add}_{F, \Theta}^H; \\
& (\mathsf{pub}, \mathsf{st}) \gets Z.\mathsf{Start}(K, x)_{F, \Theta}^H \\
\mathsf{Prove}: & \text{append } (y, u) \text{ to the prover history;} \\
& \mathsf{Add}_{F, \Theta}^H \text{ if } y \notin I; \\
& (\pi, \mathsf{st}) \gets Z.\mathsf{Prove}(K, \mathsf{st}, y, u)_{F, \Theta}^H
\end{array}$$ -/
def StatefulProver.withSecretSeeds
    (Z : StatefulProver Keys Published Instance Proof)
    (F : SeedFormat) (idle : Set Instance) :
    StatefulProver Keys Published Instance Proof :=
  let ProvingStep := Instance × Z.Witness
  { Secrets := Z.Secrets × SeedSchedule ProvingStep
    Witness := Z.Witness
    State := SeedSchedule ProvingStep × Z.State × SeedState ProvingStep
    start
      | keys, (secrets, K) => do
        let ((published, state), s) ←
          (F.addSeeds K *> F.run K (Z.start keys secrets)).run {}
        pure (published, K, state, s)
    prove
      | keys, (K, state, s), x, u => do
        let A := F.run K (Z.prove keys state x u)
        let ((proof, state), s) ←
          (if x ∈ idle then A else F.addSeeds K *> A).run
            { s with steps := s.steps ++ [(x, u)] }
        pure (proof, K, state, s)
    Admits | (secrets, _) => Z.Admits secrets }

/-! **Mixed provers.** Let $m \in \mathbb{N}$, and let $Z_0, \dots, Z_m$ be provers with a state (`StatefulProver`), for the same keys, published values, instances and proofs. Their _mixed prover_ $Z'$ has secrets $(x_i)_i$ and witnesses $(u_i)_i$, with secrets $x_i$ and a witness $u_i$ of $Z_i$ for each $i \le m$. It draws $j \gets \{0, \dots, m\}$ uniformly at the start, and then acts as $Z_j$ on $x_j$ and $u_j$. Let $\mathsf{Adm}$ denote the predicates for admitted pairs. For an instance $y$ after a list $\vec y$ of instances,
$$\mathsf{Adm}_{Z'}((x_i)_i, \vec y, y, (u_i)_i) \iff \forall i :\ \mathsf{Adm}_{Z_i}(x_i, \vec y, y, u_i).$$ -/
def StatefulProver.mixed {m : ℕ}
    (Z : Fin (m + 1) → StatefulProver Keys Published Instance Proof) :
    StatefulProver Keys Published Instance Proof where
  Secrets := ∀ i, (Z i).Secrets
  Witness := ∀ i, (Z i).Witness
  State := Σ i, (Z i).State
  start keys secrets := do
    let i ← RandomizedAlgorithm.sample m .done
    let (published, state) ← (Z i).start keys (secrets i)
    pure (published, ⟨i, state⟩)
  prove
    | keys, ⟨i, state⟩, x, u => do
      let (proof, state) ← (Z i).prove keys state x (u i)
      pure (proof, ⟨i, state⟩)
  Admits secrets earlier x u :=
    ∀ i, (Z i).Admits (secrets i) earlier x (u i)

/-! **Aborting provers.** Let $Z$ be a prover with a state, with proving algorithm $Z.\mathsf{Prove}$ and predicate $\mathsf{Adm}_Z$ for admitted pairs (`StatefulProver`), and $N, b \in \mathbb{N}$. The _aborting prover_ $Z'$ runs an algorithm that it is given, which need not return a proof. It has the secrets, states and start of $Z$. Its instances and proofs are those of $Z$ and $\bot$.

A witness is a _proving attempt_ $\alpha$, which maps keys $K$ and a state $\mathsf{st}$ to a $b$-query algorithm (`Bounded`) whose results are $\bot$ or pairs of a proof and a state of $Z$. On any instance, with hash function $H$,
$$\begin{aligned} &Z'.\mathsf{Prove}^H : \quad z \gets \alpha(K, \mathsf{st})^H; \ \\ &\qquad \text{return } z \text{ if } z \ne \bot\text{, and } (\bot, \mathsf{st}) \text{ otherwise.} \end{aligned}$$

Let $\bar y$ be the list of earlier instances other than $\bot$, of length $|\bar y|$, and let $\equiv$ be equality of distributions, where $\bot$ stands for the distribution with all mass on $\bot$. Let $y$ range over instances and $u$ over witnesses of $Z$. At secrets $x$, the prover $Z'$ admits
$$\begin{array}{ll}
(\bot, \alpha) & \text{if } \forall K, \mathsf{st}, H :\ \alpha(K, \mathsf{st})^H \equiv \bot, \\
(y, \alpha) & \text{if } |\bar y| < N \wedge \exists u :\ \mathsf{Adm}_Z(x, \bar y, y, u) \\
& \quad \wedge\ \forall K, \mathsf{st}, H : \\ & \qquad \alpha(K, \mathsf{st})^H \equiv Z.\mathsf{Prove}^H(K, \mathsf{st}, y, u),
\end{array}$$
and nothing else. -/
def StatefulProver.aborting
    (Z : StatefulProver Keys Published Instance Proof) (N b : ℕ) :
    StatefulProver Keys Published (Option Instance) (Option Proof) :=
  { Z with
    Witness := Keys → Z.State → Bounded b (Option (Proof × Z.State))
    prove keys state _ attempt := do
      let some (proof, next) ← (attempt keys state).val | pure (none, state)
      pure (some proof, next)
    Admits secrets earlier disclosed attempt :=
      let law keys state hash := (attempt keys state).val.run hash
      match disclosed with
      | none => ∀ keys state hash, law keys state hash = PMF.pure none
      | some x => earlier.reduceOption.length < N ∧
        ∃ u, Z.Admits secrets earlier.reduceOption x u ∧
          ∀ keys state hash, law keys state hash =
            (some <$> Z.prove keys state x u).run hash }

/-! **Precomputing provers.** Let $Z$ be a prover with a state, with proving algorithm $Z.\mathsf{Prove}$ and predicate $\mathsf{Adm}_Z$ for admitted pairs (`StatefulProver`), and $N \in \mathbb{N}$. The _precomputing prover_ may make a proof ahead and deliver it later. It has the secrets of $Z$, and its witnesses are the precomputation commands $\mathsf{pre}(y, u)$, $\mathsf{del}(y, u, i)$ and $\mathsf{lose}(i)$ (`PrecomputeCommand`), for instances $y$ and witnesses $u$ of $Z$ and $i \in \mathbb{N}$. Its instances and proofs are those of $Z$ and $\bot$.

It starts as $Z$ does. Beside the state $\mathsf{st}$ of $Z$, it keeps the numbers drawn at the start (`RandomizedAlgorithm.withDraws`) and a list $\Lambda = (\Lambda_0, \Lambda_1, \dots)$ of _precomputed proofs_, empty at the start. Each is a pair of an algorithm with one fixed result and a list of numbers. Take keys $K$ and a hash function $H$. For a command with $y$ and $u$, let $A = Z.\mathsf{Prove}(K, \mathsf{st}, y, u)$. Let $\overline A$ be $A$ _without its results_: all results are replaced by this fixed value. Let $\hat A$ be $A$ with recorded draws, which returns a result $z$ and a list $\mathbf c$ of numbers.

$$\begin{array}{ll}
\mathsf{pre}(y, u): & (z, \mathbf c) \gets \hat A^H; \ \text{append } (\overline A, \mathbf c) \text{ to } \Lambda \\
\mathsf{lose}(i): & \text{remove } \Lambda_i \text{, if there is one}
\end{array}$$
Both answer $\bot$ and keep $\mathsf{st}$.

A precomputed proof _matches_ $y$ and $u$ if it is $(\overline A, \mathbf c)$ for some list $\mathbf c$. The answer to $\mathsf{del}(y, u, i)$ is the proof $\pi$ below, where $A[\cdots]$ is $A$ with given coins (`RandomizedAlgorithm.withCoins`).
$$\begin{array}{ll}
(\pi, \mathsf{st}) \gets A[\mathbf c, 0, 0, \dots]^H; & \text{if } \Lambda_i = (\overline A, \mathbf c) \\ \quad \text{remove } \Lambda_i & \quad \text{for a list } \mathbf c, \\
(\pi, \mathsf{st}) \gets A^H & \text{otherwise.}
\end{array}$$

Let $\bar y$ be the list of earlier instances other than $\bot$, of length $|\bar y|$. At secrets $x$, an instance $y'$ is admitted with
$$\begin{array}{ll}
\mathsf{del}(y, u, i) & \text{iff } y' = y \wedge |\bar y| < N \\ & \quad {}\wedge \mathsf{Adm}_Z(x, \bar y, y, u), \\
\mathsf{pre}(y, u),\ \mathsf{lose}(i) & \text{iff } y' = \bot.
\end{array}$$ -/
def StatefulProver.precomputing
    (Z : StatefulProver Keys Published Instance Proof) (N : ℕ) :
    StatefulProver Keys Published (Option Instance) (Option Proof) where
  Secrets := Z.Secrets
  Witness := PrecomputeCommand Instance Z.Witness
  State := Z.State × List ℕ × List (RandomizedAlgorithm Unit × List ℕ)
  start keys secrets := do
    let ((published, state), startDraws) ← (Z.start keys secrets).withDraws
    pure (published, state, startDraws, [])
  prove
    | keys, (state, startDraws, kept), _, .precompute x u => do
      let A := Z.prove keys state x u
      let (_, numbers) ← A.withDraws
      pure (none, state, startDraws, kept ++ [(discard A, numbers)])
    | _, (state, startDraws, kept), _, .lose i =>
      pure (none, state, startDraws, kept.eraseIdx i)
    | keys, (state, startDraws, kept), _, .deliver x u i => do
      let A := Z.prove keys state x u
      let fits : RandomizedAlgorithm Unit × List ℕ → Bool
        | (run, _) => run = discard A
      match kept[i]?.filter fits with
      | some (_, numbers) =>
        let (proof, state) ← A.withCoins (numbers.getD · 0)
        pure (some proof, state, startDraws, kept.eraseIdx i)
      | none =>
        let (proof, state) ← A
        pure (some proof, state, startDraws, kept)
  Admits secrets earlier disclosed
    | .deliver x u _ => disclosed = some x ∧ earlier.reduceOption.length < N ∧
        Z.Admits secrets earlier.reduceOption x u
    | _ => disclosed = none

/-! **Testing provers.** Let $Z$ be a prover with a state (`StatefulProver`), with proving algorithm $Z.\mathsf{Prove}$ and admission predicate $\mathsf{Adm}_Z$, and $N \in \mathbb{N}$. The _testing prover_ $Z'$ tests each instance and witness itself, and refuses what $Z$ doesn't admit. It has the secrets and witnesses of $Z$, starts as $Z$ does, and stores the list $L$ of proved pairs $(y, \pi)$ of instance and proof, empty at the start.

- An instance is a pair $(y, d)$ of an instance of $Z$ and a _proving decision_ $d \in \{0, 1\}$.
- The prover returns a proof or a _refusal note_ $\mathsf{Note}^H(\mathsf{pub}, L, y)$, for the hash function $H$ and the published value $\mathsf{pub}$. Here $\mathsf{Note}$ is a public deterministic oracle algorithm (`DeterministicAlgorithm`), which reads no secret, key or witness.
- At secrets $x$ and after a list $\vec y$ of instances of $Z$, an instance $y$ and a witness $u$ _pass the admission test_, written $\mathsf{Test}(x, \vec y, y, u)$, if $|\vec y| < N$ and $\mathsf{Adm}_Z(x, \vec y, y, u)$.

Take keys $K$, an instance $(y, d)$ and a witness $u$. Let $\mathsf{st}$ be the state of $Z$, $x$ the secrets and $\vec y$ the instances in $L$. If $\mathsf{Test}(x, \vec y, y, u)$ holds, then $(\pi, \mathsf{st}) \gets Z.\mathsf{Prove}^H(K, \mathsf{st}, y, u)$, $(y, \pi)$ is appended to $L$, and $\pi$ is returned. Otherwise the prover returns the refusal note and keeps its state. It doesn't read $d$.

At secrets $x$ and after instances $(y_i, d_i)_i$, $Z'$ admits $((y, d), u)$ iff
$$d = 1 \iff \mathsf{Test}\big(x, (y_i)_{d_i = 1}, y, u\big).$$ -/
def StatefulProver.testing {Note : Type}
    (Z : StatefulProver Keys Published Instance Proof) (N : ℕ)
    (note : Published → List (Instance × Proof) → Instance →
      DeterministicAlgorithm Note) :
    StatefulProver Keys Published (Instance × Bool) (Proof ⊕ Note) :=
  let Passes secrets (proved : List Instance) x u :=
    proved.length < N ∧ Z.Admits secrets proved x u
  let passed : Instance × Bool → Option Instance
    | (y, verdict) => if verdict then some y else none
  { Secrets := Z.Secrets
    Witness := Z.Witness
    State := Z.Secrets × Published × List (Instance × Proof) × Z.State
    start keys secrets := do
      let (published, state) ← Z.start keys secrets
      pure (published, secrets, published, [], state)
    prove
      | keys, (secrets, published, proved, state), (x, _), u =>
        if Passes secrets (proved.map Prod.fst) x u then do
          let (proof, state) ← Z.prove keys state x u
          pure (.inl proof, secrets, published, proved ++ [(x, proof)], state)
        else do
          pure (.inr (← note published proved x),
            secrets, published, proved, state)
    Admits
      | secrets, earlier, (x, verdict), u =>
        verdict ↔ Passes secrets (earlier.filterMap passed) x u }

/-! **Provers with delayed disclosure.** Let $Z$ be a prover with a state (`StatefulProver`), with proving algorithm $Z.\mathsf{Prove}$ and admission predicate $\mathsf{Adm}_Z$, and $N \in \mathbb{N}$. By divisions (`Divided`), read each instance $y$ as a _common component_ $c(y)$ and a list $\iota(y)$ of _disclosable items_, and each proof $\pi$ as a common component $c'(\pi)$ and a list $\iota'(\pi)$ of _item components_. At each index $j$, counted from $0$, $\iota'(\pi)_j$ _belongs_ to $\iota(y)_j$. The prover $Z$ _with delayed disclosure_ for $N$ proving steps withholds $\iota'(\pi)_j$ until $\iota(y)_j$ is disclosed.

Its secrets are secrets $x$ of $Z$ with an instance $y^h$ and a witness $u^h$ of $Z$ for each _batch number_ $h \in \mathbb{N}$. Its instances are _instructions_, and there is no further witness:

- a proving step, here a pair $(\gamma, h)$ of a common component $\gamma$ and a batch number $h$;
- a _disclosure instruction_ $(i, e)$ with a disclosable item $e$ and the position $i$ of a proving step, counted from $0$.

It starts as $Z$ does on $x$, with an empty log $\Lambda = (\Lambda_0, \Lambda_1, \dots)$.

At $(\gamma, h)$, with a hash function $H$, keys $K$, the state $\mathsf{st}$ of $Z$, $y = y^h$ and $l = |\iota(y)|$:
$$\begin{array}{l}
(\pi, \mathsf{st}) \gets Z.\mathsf{Prove}^H(K, \mathsf{st}, y, u^h) \\
\text{append the list } \big(\iota(y)_j, \iota'(\pi)_j\big)_{j < \min(l, |\iota'(\pi)|)} \text{ to } \Lambda \\
\text{return } \big(c'(\pi), (\iota'(\pi)_j)_{j \ge l}\big)
\end{array}$$

At $(i, e)$ the answer is $(\bot, (\omega))$ for the first pair $(e, \omega)$ in $\Lambda_i$, with $\omega$ an item component, or $(\bot, ())$ if there is none.

Let $(\gamma_0, h_0), \dots, (\gamma_{m-1}, h_{m-1})$ be the $m$ earlier proving steps. A proving step $(\gamma, h)$ is _admissible for_ $Z$ at position $i \le m$ if
$$\gamma = c(y^h) \ \wedge\ \mathsf{Adm}_Z\big(x, (y^{h_0}, \dots, y^{h_{i-1}}), y^h, u^h\big).$$

- $(\gamma, h)$ is admitted iff $m < N$ and it is admissible for $Z$ at position $m$.
- $(i, e)$ is admitted iff $i < m$, $(\gamma_i, h_i)$ is admissible for $Z$ at position $i$, and $e \in \iota(y^{h_i})$. -/
def StatefulProver.disclosingLater {Common Item Common' Own : Type}
    (Z : StatefulProver Keys Published Instance Proof)
    (read : Instance → Divided Common Item)
    (split : Proof → Divided Common' Own) (steps : ℕ) :
    StatefulProver Keys Published (Common × ℕ ⊕ ℕ × Item)
      (Option Common' × List Own) where
  Secrets := Z.Secrets × (ℕ → Instance × Z.Witness)
  Witness := Unit
  State := (ℕ → Instance × Z.Witness) × Z.State × List (List (Item × Own))
  start
    | keys, (secrets, named) => do
      let (published, state) ← Z.start keys secrets
      pure (published, named, state, [])
  prove
    | keys, (named, state, log), .inl (_, name), _ => do
      let (x, u) := named name
      let (proof, state) ← Z.prove keys state x u
      let (common, own) := split proof
      let items := (read x).items
      pure ((some common, own.drop items.length),
        named, state, log ++ [items.zip own])
    | _, (named, state, log), .inr (n, item), _ =>
      pure ((none, (log[n]?.bind (·.lookup item)).toList), named, state, log)
  Admits
    | (secrets, named), earlier, instruction, _ =>
      let done := earlier.filterMap Sum.getLeft?
      let instanceOf : Common × ℕ → Instance
        | (_, name) => let (x, _) := named name; x
      let Fair (before : List (Common × ℕ)) (step : Common × ℕ) :=
        let (common, name) := step
        let (x, u) := named name
        common = (read x).common ∧ Z.Admits secrets (before.map instanceOf) x u
      match instruction with
      | .inl step => done.length < steps ∧ Fair done step
      | .inr (n, item) => ∃ step ∈ done[n]?, Fair (done.take n) step ∧
          item ∈ (read (instanceOf step)).items

/-! **Delayed disclosure of safeguard bits.** Take a prover with delayed disclosure (`StatefulProver.disclosingLater`). Let the disclosable items $\iota(y)$ of an instance $y$ be $l \in \mathbb N$ requests to prove $r_i$ (`ProofRequest`) with their slots $j_i \in \mathbb N$, and the item components $\iota'(\pi)$ of a proof $\pi$ be $l' \in \mathbb N$ slot proofs (`HolographicIOP.checkSlot`), each a slot string $c_i$ and an opening $o_i$:
$$\begin{gathered} \iota(y) = \big((j_1, r_1), \dots, (j_l, r_l)\big), \\ \iota'(\pi) = \big((c_1, o_1), \dots, (c_{l'}, o_{l'})\big). \end{gathered}$$
Let $\beta_i$ be the safeguard bits of $r_i$. Write $()$ for the empty string. The prover _also discloses safeguard bits_ if $\iota$ and $\iota'$ are replaced by the maps
$$\begin{array}{l} y \mapsto \big((j_1, r_1), (j_1, \beta_1), \dots, (j_l, r_l), (j_l, \beta_l)\big), \\ \pi \mapsto \big((c_1, o_1), ((), o_1), \dots, (c_{l'}, o_{l'}), ((), o_{l'})\big). \end{array}$$ -/
def StatefulProver.disclosingBitsLater {Common Common' : Type}
    (Z : StatefulProver Keys Published Instance Proof)
    (read : Instance → Divided Common (ℕ × ProofRequest))
    (split : Proof → Divided Common' (Bytes × Bytes)) :=
  let items : ℕ × ProofRequest → List (ℕ × (ProofRequest ⊕ ℕ))
    | (slot, r) => [(slot, .inl r), (slot, .inr r.bits)]
  let parts : Bytes × Bytes → List (Bytes × Bytes)
    | (slotString, opening) => [(slotString, opening), ([], opening)]
  let read' x := ((read x).common, (read x).items.flatMap items)
  let split' π := ((split π).common, (split π).items.flatMap parts)
  Z.disclosingLater read' split'

/-! **Provers with opened slots.** Let $Z$ be a prover with a state (`StatefulProver`) whose proofs are divided (`Divided`) into a common component and pairs of byte strings. Let $u \mapsto (r^u_0, r^u_1, \dots)$ map its witnesses $u$ to lists of requests to prove (`ProofRequest`), and let $(y, D) \mapsto y + D$ extend a proving step $y$, an instance of $Z$, by a list $D$ of requests with their slots. The following prover, with the secrets, witnesses and start of $Z$, is $Z$ _with opened slots_. An instance is a pair $(y, O)$ of a proving step and a list $O = ((i_1, \beta_1), \dots, (i_q, \beta_q))$ of $q \in \mathbb{N}$ _opened slots_ $i_j$ with safeguard bits $\beta_j$. For a witness $u$, the _extended proving step_ is $\hat y = y + ((i_j, r^u_{i_j}))_j$, over those $j \le q$ where $r^u_{i_j}$ exists.
Let $Z$ respond to $\hat y$ with a common component $\gamma'$ and pairs $(c_j, o_j)_{j \ge 1}$ of a slot string $c_j$ and an opening $o_j$. The response is
$$\big( (\gamma', (c_j, o_j)_{j > q}),\ (o_j)_{j \le q} \big).$$
$(y, O)$ is admitted with $u$ after $e \in \mathbb{N}$ earlier instances $(y_1, O_1), \dots, (y_e, O_e)$ if $Z$ admits $\hat y$ with $u$ after $y_1, \dots, y_e$, and for all $j \le q$ the request $r^u_{i_j}$ exists and has the safeguard bits $\beta_j$. -/
def StatefulProver.openingSlots {ProvingStep Common : Type}
    (Z : StatefulProver Keys Published ProvingStep
      (Divided Common (Bytes × Bytes)))
    (requests : Z.Witness → List ProofRequest)
    (disclosing : ProvingStep → List (ℕ × ProofRequest) → ProvingStep) :
    StatefulProver Keys Published (ProvingStep × List (ℕ × ℕ))
      (Divided Common (Bytes × Bytes) × List Bytes) :=
  let wider step (opened : List (ℕ × ℕ)) u :=
    let inSlot : ℕ × ℕ → Option (ℕ × ProofRequest)
      | (i, _) => (requests u)[i]?.map (i, ·)
    disclosing step (opened.filterMap inSlot)
  { Z with
    prove
      | keys, state, (step, opened), u => do
        let ((strings, own), state) ←
          Z.prove keys state (wider step opened u) u
        pure (((strings, own.drop opened.length),
          (own.take opened.length).map Prod.snd), state)
    Admits
      | secrets, earlier, (step, opened), u =>
        Z.Admits secrets (earlier.map Prod.fst) (wider step opened u) u ∧
        ∀ i bits, (i, bits) ∈ opened →
          ∃ r ∈ (requests u)[i]?, r.bits = bits }

end Statements.Surface
