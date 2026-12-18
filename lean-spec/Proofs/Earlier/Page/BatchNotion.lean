-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Parts are from Alessandro Chiesa, Giacomo Fenzi and Guy Weissenberg (CREDITS.md).
import Statements.Batches
import Statements.Code.Earlier.OneArgument
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements

/-! **Preprocessing arguments: indexer and verifiers.** A _preprocessing argument_ for a model class $s$ of an indexed relation (`IndexedRelation`) consists of the following.

Keys come from the deterministic _indexer_ $\mathsf I^H$. Its output is a key set $K$ (`KeySet`) or $\bot$. The indexer is taken as honest, and its work can be repeated from public data. A _batch_ $\vec r = (r_0, \dots, r_{m-1})$ has a request or $\bot$ in each _slot_ $i < m$. Each key name $\kappa$ _supports_ a set $\mathcal R_\kappa$ of batches.
Commitment schemes (`CommitmentScheme`) $(\mathsf{Open}, \mathsf{CV})$ for models and $(\mathsf{Open}', \mathsf{CV}')$ for constraints, the same for all keys. A commitment $C$ can be _renewed_ to a commitment $D$ with a _link proof_ $\lambda$, on which the deterministic _link verifiers_ $\mathsf{LV}^H(\mathsf{ck}, C, D, \lambda)$ and $\mathsf{LV}'^H(\mathsf{ck}', C', D', \lambda')$ decide.
The _verifier_ $\mathsf V^H(\mathsf{vk}, C, C', r, \pi, \sigma) \in \{0, 1\}$, which is deterministic and is given a verifier key $\mathsf{vk}$. It decides on one request $r$, with the _shared proof_ $\pi$ of a batch and the _private part_ $\sigma$ of one client. It reads no commit proof and no link proof. -/
structure BatchArgument (R : IndexedRelation) where
  spec : R.Spec
  (KeyName CommitKey ProverKey VerifierKey : Type)
  index : DeterministicAlgorithm
    (Option (KeySet KeyName CommitKey ProverKey VerifierKey))
  Serves : KeyName → (batch : List (Option R.Request)) → Prop
  (Commitment CommitProof : Type)
  model : CommitmentScheme R.Model CommitKey Commitment CommitProof
  constraints :
    CommitmentScheme R.Constraints CommitKey Commitment CommitProof
  (linksModel linksConstraints : CommitKey → (first renewed : Commitment) →
    CommitProof → DeterministicAlgorithm Bool)
  (Proof Part : Type)
  verify : VerifierKey → (cm cm' : Commitment) → R.Request → Proof → Part →
    DeterministicAlgorithm Bool

/-! **Keys.** The _keys_ are the indexer's output. -/
abbrev BatchArgument.Keys {R} (A : BatchArgument R) : Type :=
  KeySet A.KeyName A.CommitKey A.ProverKey A.VerifierKey

/-! **Published commitments and their proofs.** The provider _publishes_ both commitments with their commit proofs, $\mathsf{pub} = ((C, \pi_{\mathsf c}), (C', \pi'_{\mathsf c}))$, and at a _renewal_ two new ones with link proofs, $\mathsf{ren} = ((D, \lambda), (D', \lambda'))$. -/
abbrev BatchArgument.Published {R} (A : BatchArgument R) : Type :=
  (A.Commitment × A.CommitProof) × A.Commitment × A.CommitProof

/-! **Providers.** A _provider_ has sets of _secrets_ $w$ and $g$, which represent models $M_w$ and constraints $B_g$. Its _domain_ $\mathcal D$ is a set of pairs $(w, g)$.
It keeps a secret state $\mathsf{st}$. It commits to a model ($\mathsf{Com}$), and then to constraints ($\mathsf{Com}'$), each under its commit key. It has openings of both commitments ($o$, $o'$), renews both ($\mathsf{Renew}$), and proves batches with a prover key ($\mathsf{Prove}$), which gives a shared proof $\pi$ and a private part $\sigma_i$ for each slot $i$. Its steps are randomized oracle algorithms (`RandomizedAlgorithm`). -/
structure BatchArgument.Provider {R} (A : BatchArgument R) where
  (Model Constraints : Type)
  model : Model → R.Model
  constraints : Constraints → R.Constraints
  Holds : Model → Constraints → Prop
  (ModelState State : Type)
  commitModel : A.CommitKey → Model →
    RandomizedAlgorithm ((A.Commitment × A.CommitProof) × ModelState)
  commitConstraints : A.CommitKey → ModelState → Constraints →
    RandomizedAlgorithm ((A.Commitment × A.CommitProof) × State)
  modelOpening : ModelState → A.model.Opening
  constraintsOpening : State → A.constraints.Opening
  renew : State → RandomizedAlgorithm (A.Published × State)
  prove : A.ProverKey → State → (batch : List (Option R.Request)) →
    RandomizedAlgorithm ((A.Proof × ((slot : ℕ) → A.Part)) × State)

/-! **Providers with few queries.** A provider has the _query bound_ $n$ if each of its four algorithms makes at most $n$ hash queries on any input. -/
def BatchArgument.Provider.QueryBound {R}
    {A : BatchArgument R} (provider : A.Provider) (n : ℕ) : Prop :=
  (∀ key w, (provider.commitModel key w).QueryBound n) ∧
  (∀ key state g,
    (provider.commitConstraints key state g).QueryBound n) ∧
  (∀ state, (provider.renew state).QueryBound n) ∧
  ∀ key state batch, (provider.prove key state batch).QueryBound n

/-! **Extractors.** An _extractor_ consists of two functions, the extractors, of a commitment and a query log: $\mathcal E(C, Q)$ is a model or $\bot$, and $\mathcal E'(C', Q)$ is constraints or $\bot$. It is straightline: it makes no queries, and isn't told the key name or the request of a later proof. -/
structure BatchArgument.Extractor {R} (A : BatchArgument R) where
  model : A.Commitment → Trace → Option R.Model
  constraints : A.Commitment → Trace → Option R.Constraints

/-! **Rarely fooled extractors.** Take a preprocessing argument with extractors $\mathcal E$, $\mathcal E'$ (`BatchArgument.Extractor`). Let $\mathsf{Chk}^H(K, C, C', f) \in \{0, 1\}$ be a deterministic check of _candidate forgeries_ $f$, and let $\mathsf{Wrong}(M^*, B^*, f)$ say that $f$ is _wrong_ for $M^*$ and $B^*$, each of which may be $\bot$. The extractors are _rarely fooled_ with error $\varepsilon$ if the following holds for all $n$, $n'$ and $\mathcal A$.
For each $K$, the committer $\mathcal A(K)$ is an $n$-query algorithm that returns $C$, $C'$ and a cheating prover $\mathcal A'$, an $n'$-query algorithm.
The indexer and the committer run first (`afterIndexer`), with query log $Q$ (`Trace`). If the indexer refuses, the event fails.
Over $H$ and all draws (`Prob`),
the check accepts a forgery of the cheating prover that counts as wrong for the values extracted from $Q$ with probability at most $\varepsilon(n + n')$. -/
def BatchArgument.Extractor.RarelyFooled {R}
    {A : BatchArgument R} (extractor : A.Extractor) (ε : ℕ → ℝ≥0∞)
    {Answer : Type}
    (check : A.Keys → (C C' : A.Commitment) → Answer →
      DeterministicAlgorithm Bool)
    (Wrong : Option R.Model → Option R.Constraints → Answer → Prop) : Prop :=
  ∀ (n n' : ℕ) (committer : A.Keys →
      Bounded n ((A.Commitment × A.Commitment) × Bounded n' Answer)),
    Prob (do
        let (some (keys, (C, C'), prover), Q) ←
          (afterIndexer A.index committer).withTrace | pure False
        let answer ← prover.val
        let passes ← (check keys C C' answer).toRandomized
        pure (passes = true ∧
          Wrong (extractor.model C Q) (extractor.constraints C' Q) answer))
      {won | won} ≤ ε (n + n')

/-! **Binding.** A preprocessing argument is _binding_ with extractors and error $\varepsilon$ if these are rarely fooled (`BatchArgument.Extractor.RarelyFooled`) in each of four lines.
Here $\mathsf{Mod}(s, \bot)$ and $\mathsf{Con}(s, \bot)$ are false.
$$\begin{array}{lll} f & \mathsf{Chk} & \mathsf{Wrong} \\ \hline \pi_{\mathsf c} & \mathsf{CV}^H(\mathsf{ck}, C, \pi_{\mathsf c}) & \neg\mathsf{Mod}(s, M^*) \\ \pi'_{\mathsf c} & \mathsf{CV}'^H(\mathsf{ck}', C', \pi'_{\mathsf c}) & \neg\mathsf{Con}(s, B^*) \end{array}$$
$$\begin{array}{lll} (M, o) & \mathsf{Open}^H(\mathsf{ck}, C, M, o) & M^* \ne M \\ (B, o') & \mathsf{Open}'^H(\mathsf{ck}', C', B, o') & B^* \ne B \end{array}$$ -/
def BatchArgument.Extractor.Binding {R} {A : BatchArgument R}
    (extractor : A.Extractor) (ε : ℕ → ℝ≥0∞) : Prop :=
  extractor.RarelyFooled ε
    (fun keys C _ => A.model.verify keys.modelKey C)
    (fun model _ _ => ¬ ∃ w ∈ model, R.IsModel A.spec w) ∧
  extractor.RarelyFooled ε
    (fun keys _ C' => A.constraints.verify keys.constraintsKey C')
    (fun _ constraints _ => ¬ ∃ g ∈ constraints, R.AreConstraints A.spec g) ∧
  extractor.RarelyFooled ε
    (fun keys C _ (w, opening) => A.model.opens keys.modelKey C w opening)
    (fun model _ (w, _) => model ≠ some w) ∧
  extractor.RarelyFooled ε
    (fun keys _ C' (g, opening) =>
      A.constraints.opens keys.constraintsKey C' g opening)
    (fun _ constraints (g, _) => constraints ≠ some g)

/-! **The check of a renewal.** For a renewal (`BatchArgument.Published`) of $C$ and $C'$,
$$\mathsf{Link}^H(K, C, C', \mathsf{ren}) = \mathsf{LV}^H(\mathsf{ck}, C, D, \lambda) \wedge \mathsf{LV}'^H(\mathsf{ck}', C', D', \lambda').$$ -/
def BatchArgument.links {R} (A : BatchArgument R) (keys : A.Keys)
    (C C' : A.Commitment) : A.Published → DeterministicAlgorithm Bool
  | ((D, link), D', link') => do
    pure ((← A.linksModel keys.modelKey C D link) &&
      (← A.linksConstraints keys.constraintsKey C' D' link'))

/-! **Soundness.** A preprocessing argument is _sound_ with extractors and error $\varepsilon$ if these are rarely fooled (`BatchArgument.Extractor.RarelyFooled`) by candidate forgeries $f = (\pi_{\mathsf c}, \pi'_{\mathsf c}, \mathsf{ren}, \kappa, r, \pi, \sigma)$, with
$$\begin{aligned}
\mathsf{Chk} &= \mathsf{CV}^H(\mathsf{ck}, C, \pi_{\mathsf c}) \wedge \mathsf{CV}'^H(\mathsf{ck}', C', \pi'_{\mathsf c}) \\
&\qquad \wedge \mathsf{Link}^H(K, C, C', \mathsf{ren}) \wedge \mathsf V^H(\mathsf{vk}_\kappa, D, D', r, \pi, \sigma), \\
\mathsf{Wrong} &= \neg\mathsf{Holds}(s, M^*, B^*, r).
\end{aligned}$$
Here $D, D'$ are the commitments in the renewal $\mathsf{ren}$ (`BatchArgument.links`). It may be $\bot$, and then $\mathsf{Link} = 1$ and $(D, D') = (C, C')$. $\mathsf{Holds}$ (`IndexedRelation.Holds`) is false if $M^* = \bot$ or $B^* = \bot$. -/
def BatchArgument.Extractor.Sound {R} {A : BatchArgument R}
    (extractor : A.Extractor) (ε : ℕ → ℝ≥0∞) : Prop :=
  extractor.RarelyFooled ε
    (fun keys C C' ((π, π'), (renewed : Option A.Published),
        (key : A.KeyName), request, proof, part) => do
      let ((D, _), D', _) := renewed.getD ((C, π), C', π')
      pure ((← A.model.verify keys.modelKey C π) &&
        (← A.constraints.verify keys.constraintsKey C' π') &&
        (← renewed.elim (pure true) (A.links keys C C')) &&
        (← A.verify (keys.verifierKey key) D D' request proof part)))
    fun model constraints (_, _, _, request, _) =>
      ¬ ∃ w ∈ model, ∃ g ∈ constraints, R.Holds A.spec w g request

/-! **A provider as a prover with a state.** Let $\beta$ be a chosen proof bound (`ChosenProofBound`). The secrets are the pairs $(w, g) \in \mathcal D$, and $\mathsf{Start}$ runs $\mathsf{Com}$ and then $\mathsf{Com}'$. An instance is a _proving step_, and the witness is a batch $\vec r$.

- A _renewal step_ $y = \mathsf{renew}$ runs $\mathsf{Renew}$ and returns $\mathsf{ren}$.
- A _batch step_ $y = (\kappa, L)$ has a list $L$ of _disclosed requests_ with their slots. It proves $\vec r$ under $\mathsf{pk}_\kappa$, and returns $\pi$ and the $\sigma_i$ for $(i, r) \in L$, in order.

$(y, \vec r)$ is admitted if $\beta$ admits $y$ (`ChosenProofBound.Admits`) and, at a batch step, $\vec r \in \mathcal R_\kappa$, each $r_i \ne \bot$ has $\mathsf{Val}(s, M_w, B_g, r_i)$, and each $(i, r) \in L$ has $i < m$ and $r_i = r$. -/
def BatchArgument.Provider.stateful {R}
    {A : BatchArgument R} (provider : A.Provider) (bound : ChosenProofBound) :
    StatefulProver A.Keys A.Published
      (Option (A.KeyName × List (ℕ × R.Request)))
      (A.Published ⊕ A.Proof × List A.Part) where
  Secrets := {x : provider.Model × provider.Constraints //
    let (w, g) := x; provider.Holds w g}
  Witness := List (Option R.Request)
  State := provider.State
  start := fun keys ⟨(w, g), _⟩ => do
    let (first, state) ← provider.commitModel keys.modelKey w
    let (second, state) ← provider.commitConstraints keys.constraintsKey state g
    pure ((first, second), state)
  prove keys state step batch := match step with
    | none => do
      let (renewed, state) ← provider.renew state
      pure (.inl renewed, state)
    | some (key, disclosed) => do
      let ((proof, part), state) ←
        provider.prove (keys.proverKey key) state batch
      pure (.inr (proof, disclosed.map fun (slot, _) => part slot), state)
  Admits := fun ⟨(w, g), _⟩ earlier step batch => bound.Admits earlier step ∧
    ∀ key disclosed, step = some (key, disclosed) → A.Serves key batch ∧
      (∀ r, some r ∈ batch →
        R.IsValid A.spec (provider.model w) (provider.constraints g) r) ∧
      ∀ slot r, (slot, r) ∈ disclosed → batch[slot]? = some (some r)

/-! **Completeness.** A provider (`BatchArgument.Provider`) is _complete_ for a chosen proof bound $\beta$ if, for all $H$ with $K = \mathsf I^H \ne \bot$ and all draws:
After $\mathsf{Com}$, $\mathsf{Com}'$ on $(w, g) \in \mathcal D$ under $K$, these are $1$:
$$\begin{array}{ll} \mathsf{Open}^H(\mathsf{ck}, C, M_w, o(\mathsf{st})), & \mathsf{CV}^H(\mathsf{ck}, C, \pi_{\mathsf c}), \\ \mathsf{Open}'^H(\mathsf{ck}', C', B_g, o'(\mathsf{st}')), & \mathsf{CV}'^H(\mathsf{ck}', C', \pi'_{\mathsf c}). \end{array}$$
Take a session $S$ with it for $\beta$ (`BatchArgument.Provider.stateful`), and $v \gets \mathsf{Real}^H(S, K)$ (`StatefulProver.Session.real`) with published $C, C'$. Each renewal step in $v$ returns a $\mathsf{ren}$ with $\mathsf{Link}^H(K, C, C', \mathsf{ren}) = 1$. Each batch step $(\kappa, L)$ returns $\pi$ and one part $\sigma$ for each $(i, r) \in L$, with $\mathsf V^H(\mathsf{vk}_\kappa, D, D', r, \pi, \sigma) = 1$. Here $D, D'$ are from the last earlier renewal, or $C, C'$ if there is none. -/
def BatchArgument.Provider.Complete {R} {A : BatchArgument R}
    (provider : A.Provider) (bound : ChosenProofBound) : Prop :=
  ∀ hash : Hash, ∀ keys ∈ A.index.evaluate hash,
    (∀ w g, provider.Holds w g →
      ∀ C π state, ((C, π), state) ∈
        ((provider.commitModel keys.modelKey w).run hash).support →
      ∀ C' π' state', ((C', π'), state') ∈
        ((provider.commitConstraints keys.constraintsKey state g).run
          hash).support →
      ∀ check ∈ [
          A.model.opens keys.modelKey C (provider.model w)
            (provider.modelOpening state),
          A.constraints.opens keys.constraintsKey C' (provider.constraints g)
            (provider.constraintsOpening state'),
          A.model.verify keys.modelKey C π,
            A.constraints.verify keys.constraintsKey C' π'],
        check.evaluate hash = true) ∧
    ∀ n k (session : (provider.stateful bound).Session n k),
      ∀ view ∈ ((session.real keys).run hash).support,
      ∀ earlier step answer, earlier ++ [(step, answer)] <+: view.proofs →
      let ((C, _), C', _) := view.key
      let ((D, _), D', _) := (earlier.filterMap fun (_, answer) =>
        answer.getLeft?).getLastD view.key
      match step, answer with
      | none, .inl renewed => (A.links keys C C' renewed).evaluate hash = true
      | some (key, disclosed), .inr (proof, parts) =>
        List.Forall₂ (fun (_, request) part => (A.verify (keys.verifierKey key)
          D D' request proof part).evaluate hash = true) disclosed parts
      | _, _ => False

end Statements
