-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Parts are from Alessandro Chiesa, Giacomo Fenzi and Guy Weissenberg (CREDITS.md). Cf. VCV-io (Copyright (c) 2024, 2025 Devon Tuma; Apache-2.0) for a part.
import Statements.Preprocessing
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ENNReal Classical
namespace Statements

/-! **Indexed relations.** An _indexed relation_ $R$ says what is proved. It has sets of _model classes_, which are the indices, of _models_ and _constraints_, which are committed, and of _requests_. For each model class it says which models and which constraints are _members_, and which requests are _valid_ for a model and constraints. -/
structure IndexedRelation where
  (Spec Model Constraints Request : Type)
  IsModel : Spec → Model → Prop
  AreConstraints : Spec → Constraints → Prop
  IsValid : Spec → Model → Constraints → Request → Prop

/-! **Satisfied requests.** A request _is satisfied_ for a model class, a model and constraints if the model and the constraints are members and the request is valid. -/
def IndexedRelation.Holds (R : IndexedRelation) (spec : R.Spec)
    (w : R.Model) (g : R.Constraints) (request : R.Request) : Prop :=
  R.IsModel spec w ∧ R.AreConstraints spec g ∧ R.IsValid spec w g request

/-! **Key sets.** A _key set_ consists of a commit key for the model and one for the constraints, and a _prover key_ and a _verifier key_ for each _key name_. -/
abbrev KeySet (Name Commit Prover Verifier : Type) : Type :=
  (Commit × Commit) × (Name → Prover × Verifier)
abbrev KeySet.modelKey {N C P V} : KeySet N C P V → C :=
  fun ((key, _), _) => key
abbrev KeySet.constraintsKey {N C P V} : KeySet N C P V → C :=
  fun ((_, key), _) => key
abbrev KeySet.proverKey {N C P V} : KeySet N C P V → N → P :=
  fun (_, keys) name => let (key, _) := keys name; key
abbrev KeySet.verifierKey {N C P V} : KeySet N C P V → N → V :=
  fun (_, keys) name => let (_, key) := keys name; key

/-! **Preprocessing arguments: indexer and verifiers.** A _preprocessing argument_ for one model class of an indexed relation (`IndexedRelation`) consists of the following.

Keys come from the _indexer_, which refuses or makes a key set (`KeySet`). It is taken as honest, and its work can be repeated from public data. Each key _supports_ some requests.
The model and the constraints each have a commitment scheme (`CommitmentScheme`), which is the same for all keys.
The _verifier_ decides on a request and its proof, given a verifier key and both commitments. It reads no commit proof. -/
structure PreprocessingArgument (R : IndexedRelation) where
  spec : R.Spec
  (KeyName CommitKey ProverKey VerifierKey : Type)
  index : DeterministicAlgorithm
    (Option (KeySet KeyName CommitKey ProverKey VerifierKey))
  Serves : KeyName → R.Request → Prop
  (Commitment CommitProof : Type)
  model : CommitmentScheme R.Model CommitKey Commitment CommitProof
  constraints :
    CommitmentScheme R.Constraints CommitKey Commitment CommitProof
  Proof : Type
  verify : VerifierKey → (cm cm' : Commitment) → R.Request → Proof →
    DeterministicAlgorithm Bool

/-! **Keys.** The _keys_ are the indexer's output. -/
abbrev PreprocessingArgument.Keys {R} (A : PreprocessingArgument R) :
    Type :=
  KeySet A.KeyName A.CommitKey A.ProverKey A.VerifierKey

/-! **Published commitments and commit proofs.** The provider _publishes_ both commitments with their commit proofs, the model's first. -/
abbrev PreprocessingArgument.Published {R}
    (A : PreprocessingArgument R) : Type :=
  (A.Commitment × A.CommitProof) × A.Commitment × A.CommitProof

/-! **Providers.** A _provider_ has its own representation of models and of constraints, its _secrets_. A set of pairs of secrets is its _domain_.
It keeps a secret state. It commits to a model, and then to constraints, each under its commit key. It has openings of both commitments, and proves requests with a prover key. Its steps are randomized oracle algorithms (`RandomizedAlgorithm`). -/
structure PreprocessingArgument.Provider {R}
    (A : PreprocessingArgument R) where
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
  prove : A.ProverKey → State → R.Request →
    RandomizedAlgorithm (A.Proof × State)

/-! **Providers with few queries.** A provider has the _query bound_ $n$ if each of its three algorithms makes at most $n$ hash queries on any input. -/
def PreprocessingArgument.Provider.QueryBound {R}
    {A : PreprocessingArgument R} (provider : A.Provider) (n : ℕ) : Prop :=
  (∀ key w, (provider.commitModel key w).QueryBound n) ∧
  (∀ key state g,
    (provider.commitConstraints key state g).QueryBound n) ∧
  ∀ key state r, (provider.prove key state r).QueryBound n

/-! **Algorithms with a query bound.** These are the randomized oracle algorithms that make at most $n$ hash queries. -/
abbrev Bounded (t : ℕ) (α : Type) : Type :=
  {algorithm : RandomizedAlgorithm α // algorithm.QueryBound t}

/-! **Parameter-choosing adversaries.** A _parameter-choosing adversary_ is for a family of arguments or provers, one for each value of the _public parameters_, which all parties know. It makes at most $n$ hash queries and picks the public parameters, and so the model class. It is then given the keys, makes at most $n'$ more queries, and makes a second choice. -/
abbrev ParameterAdversary {Parameters : Type} (Keys Choice : Parameters → Type)
    (n n' : ℕ) : Type :=
  Bounded n (Σ pp, Keys pp → Bounded n' (Choice pp))

/-! **The execution of a parameter-choosing adversary.** The indexer runs between the adversary's two steps. The result is both choices with the keys, or nothing if the indexer refuses, and the query log of all three steps (`Trace`). -/
def ParameterAdversary.run {Parameters : Type}
    {Keys Choice : Parameters → Type} {n n'}
    (chooser : ParameterAdversary Keys Choice n n')
    (index : ∀ pp, DeterministicAlgorithm (Option (Keys pp))) :
    RandomizedAlgorithm (Option (Σ pp, Keys pp × Choice pp) × Trace) :=
  RandomizedAlgorithm.withTrace do
    let ⟨pp, next⟩ ← chooser.val
    let some keys ← (index pp).toRandomized | pure none
    pure (some ⟨pp, keys, ← (next keys).val⟩)

/-! **Extractors.** An _extractor_ $\mathcal E$ consists of two functions, which map a commitment and a query log to a model or nothing, and to constraints or nothing. It is straightline: it makes no queries, and isn't told under which key, or for which request, a proof will come. -/
structure PreprocessingArgument.Extractor {R}
    (A : PreprocessingArgument R) where
  model : A.Commitment → Trace → Option R.Model
  constraints : A.Commitment → Trace → Option R.Constraints

/-! **Rarely fooled extractors.** Take a family of preprocessing arguments with extractors $\mathcal E$. Let a check of _candidate forgeries_ be given, which may read the keys and both commitments, and a condition that says which candidate forgeries are _wrong_ for what is extracted. The extractors are _rarely fooled_ with error $\varepsilon$ if the following holds.
Take a parameter-choosing adversary (`ParameterAdversary`) with $n_0$ and $n_1$ queries, whose second choice consists of commitments $C$, $C'$ and a cheating prover, which makes at most $n_2$ queries and returns a candidate forgery.
The adversary runs, with query log $Q$, then the prover, and then the check.
With probability at most $\varepsilon(n_0 + n_1 + n_2)$ (`Prob`), the check passes and the candidate forgery is wrong for what $\mathcal E$ extracts from $C$, $C'$ and $Q$. -/
def PreprocessingArgument.RarelyFooled {R} {Parameters : Type}
    {A : Parameters → PreprocessingArgument R}
    (extractor : ∀ pp, (A pp).Extractor) (ε : ℕ → ℝ≥0∞)
    {Answer : Parameters → Type}
    (check : ∀ pp, (A pp).Keys → (C C' : (A pp).Commitment) →
      Answer pp → DeterministicAlgorithm Bool)
    (Wrong : ∀ pp, Option R.Model → Option R.Constraints →
      Answer pp → Prop) : Prop :=
  ∀ (n₀ n₁ n₂ : ℕ) (chooser : ParameterAdversary (A · |>.Keys) (fun pp =>
      ((A pp).Commitment × (A pp).Commitment) × Bounded n₂ (Answer pp))
      n₀ n₁),
    Prob (do
        let (some ⟨pp, keys, (C, C'), prover⟩, Q) ←
          chooser.run (A · |>.index) | pure False
        let answer ← prover.val
        let passes ← (check pp keys C C' answer).toRandomized
        pure (passes = true ∧ Wrong pp ((extractor pp).model C Q)
          ((extractor pp).constraints C' Q) answer))
      {won | won} ≤ ε (n₀ + n₁ + n₂)

/-! **Binding.** A family of preprocessing arguments is _binding_ with extractors and error $\varepsilon$ if these are rarely fooled (`PreprocessingArgument.RarelyFooled`) in four ways.
A commit proof passes for the model's commitment, or for the constraints', and no member of the model class is extracted from it.
A model with an opening opens the model's commitment, or constraints with an opening open theirs, and this secret isn't what is extracted. -/
def PreprocessingArgument.Binding {R} {Parameters : Type}
    {A : Parameters → PreprocessingArgument R}
    (extractor : ∀ pp, (A pp).Extractor) (ε : ℕ → ℝ≥0∞) : Prop :=
  RarelyFooled extractor ε
    (fun pp keys C _ => (A pp).model.verify keys.modelKey C)
    (fun pp model _ _ => ¬ ∃ w ∈ model, R.IsModel (A pp).spec w) ∧
  RarelyFooled extractor ε
    (fun pp keys _ C' => (A pp).constraints.verify keys.constraintsKey C')
    (fun pp _ constraints _ =>
      ¬ ∃ g ∈ constraints, R.AreConstraints (A pp).spec g) ∧
  RarelyFooled extractor ε
    (fun pp keys C _ (w, opening) =>
      (A pp).model.opens keys.modelKey C w opening)
    (fun _ model _ (w, _) => model ≠ some w) ∧
  RarelyFooled extractor ε
    (fun pp keys _ C' (g, opening) =>
      (A pp).constraints.opens keys.constraintsKey C' g opening)
    (fun _ _ constraints (g, _) => constraints ≠ some g)

/-! **Soundness.** A family of preprocessing arguments is _sound_ with extractors and error $\varepsilon$ if these are rarely fooled (`PreprocessingArgument.RarelyFooled`) as follows.

- A candidate forgery consists of two commit proofs, a key name, a request and a proof.
- The check passes if both commit verifiers and the verifier accept.
- The candidate forgery is wrong unless a model and constraints are extracted for which the request is satisfied (`IndexedRelation.Holds`). -/
def PreprocessingArgument.Sound {R} {Parameters : Type}
    {A : Parameters → PreprocessingArgument R}
    (extractor : ∀ pp, (A pp).Extractor) (ε : ℕ → ℝ≥0∞) : Prop :=
  RarelyFooled extractor ε
    (fun pp keys C C' ((π, π'), (key : (A pp).KeyName), request, proof) => do
      pure ((← (A pp).model.verify keys.modelKey C π) &&
        (← (A pp).constraints.verify keys.constraintsKey C' π') &&
        (← (A pp).verify (keys.verifierKey key) C C' request proof)))
    fun pp model constraints (_, _, request, _) =>
      ¬ ∃ w ∈ model, ∃ g ∈ constraints, R.Holds (A pp).spec w g request

/-! **Provers with a state.** A _prover with a state_ starts from keys and secrets, and outputs a _published value_. It then proves one instance after another, each with a witness and under the keys. A condition says which instances and witnesses are _admitted_ for the secrets, after the earlier instances. -/
structure StatefulProver (Keys Published Instance Proof : Type) where
  (Secrets Witness State : Type)
  start : Keys → Secrets → RandomizedAlgorithm (Published × State)
  prove : Keys → State → Instance → Witness →
    RandomizedAlgorithm (Proof × State)
  Admits : Secrets → (earlier : List Instance) → Instance → Witness → Prop

/-! **A provider as a prover with a state.** It starts from secrets in its domain, by making both commitments. An instance is a key name and a request, and is admitted if the key supports the request and the request is valid. There is no further witness. -/
def PreprocessingArgument.Provider.stateful {R}
    {A : PreprocessingArgument R} (provider : A.Provider) :
    StatefulProver A.Keys A.Published (A.KeyName × R.Request) A.Proof where
  Secrets := {x : provider.Model × provider.Constraints //
    let (w, g) := x; provider.Holds w g}
  Witness := Unit
  State := provider.State
  start := fun keys ⟨(w, g), _⟩ => do
    let (first, state) ← provider.commitModel keys.modelKey w
    let (second, state) ← provider.commitConstraints keys.constraintsKey state g
    pure ((first, second), state)
  prove := fun keys state (key, request) _ =>
    provider.prove (keys.proverKey key) state request
  Admits := fun ⟨(w, g), _⟩ _ (key, request) _ => A.Serves key request ∧
    R.IsValid A.spec (provider.model w) (provider.constraints g) request

/-! **Sessions.** A _session_ with a prover with a state, within $n$ queries and $k$ proofs, consists of secrets and a number of proofs up to $k$.
It also has a malicious verifier (`InstanceVerifier`), which is given what the prover publishes and makes at most $n$ hash queries.
It also has an environment (`InstanceVerifier.steps`), which returns only instances and witnesses that are admitted. The instance that it returns on a view is the _next instance_. -/
structure StatefulProver.Session {Keys Published Instance Proof}
    (Z : StatefulProver Keys Published Instance Proof) (n k : ℕ) where
  secrets : Z.Secrets
  proofs : ℕ
  few : proofs ≤ k
  verifier : Published → InstanceVerifier Instance Proof
  bounded : ∀ published, (verifier published).QueryBound n
  environment : InstanceView Published Instance Proof →
    Option (Instance × Z.Witness)
  fair : ∀ view x u, environment view = some (x, u) →
    Z.Admits secrets (view.proofs.map fun (earlier, _) => earlier) x u
abbrev StatefulProver.Session.nextInstance {K P X Y n k}
    {Z : StatefulProver K P X Y} (session : Z.Session n k)
    (view : InstanceView P X Y) : Option X :=
  (session.environment view).map fun (x, _) => x

/-! **The real execution of a session.** The prover starts under given keys. The verifier then interacts (`InstanceVerifier.steps`) with uniform draws, the hash function and the prover's proofs under these keys. The result is its view. -/
def StatefulProver.Session.real {Keys Published Instance Proof}
    {Z : StatefulProver Keys Published Instance Proof} {n k}
    (session : Z.Session n k) (keys : Keys) :
    RandomizedAlgorithm (InstanceView Published Instance Proof) := do
  let (published, state) ← Z.start keys session.secrets
  (session.verifier published).steps (.sample · .done)
    (fun state input => .query input fun a => .done (a, state))
    (Z.prove keys) session.environment session.proofs
    { key := published } state

/-! **Completeness.** A provider (`PreprocessingArgument.Provider`) is _complete_ if the following holds for every hash function at which the indexer makes keys, and for all random choices.
When it commits to secrets in its domain, its openings open the commitments, and both commit proofs pass.
In the real execution of any session with it (`StatefulProver.Session.real`), the verifier accepts every proof under its key. -/
def PreprocessingArgument.Provider.Complete {R}
    {A : PreprocessingArgument R} (provider : A.Provider) : Prop :=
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
    ∀ n k (session : provider.stateful.Session n k),
      ∀ view ∈ ((session.real keys).run hash).support,
      let ((C, _), C', _) := view.key
      ∀ key request proof, ((key, request), proof) ∈ view.proofs →
        (A.verify (keys.verifierKey key) C C' request proof).evaluate hash = true

/-! **Simulators.** A _simulator_ keeps a state. It produces the published value from the keys, and each proof from its instance, by randomized oracle algorithms (`RandomizedAlgorithm`). Its state tells which answers to hash queries are _programmed_. It sees no query of the adversary. -/
structure StatefulSimulator (Keys Published Instance Proof : Type) where
  State : Type
  start : Keys → RandomizedAlgorithm (Published × State)
  programmed : State → BitString → Option Digest
  simulateProof : State → Instance → RandomizedAlgorithm (Proof × State)

/-! **Zero knowledge.** For each value of the public parameters, take an indexer, a prover with a state (`StatefulProver`), a simulator $\mathcal S$ (`StatefulSimulator`) and a number $N$ of proofs. The provers have _zero knowledge_ by $\mathcal S$ with error $\zeta$ if the following holds for every parameter-choosing adversary (`ParameterAdversary`) with $n_0$ and $n_1$ queries, whose second choice is a session within $n_2$ queries and $\min(k, N)$ proofs (`StatefulProver.Session`).
In the real experiment, the adversary runs, and then the session (`StatefulProver.Session.real`).
In the simulated experiment, the adversary runs as before. Then $\mathcal S$ takes the place of the prover. A query of the verifier gets the answer that $\mathcal S$ has programmed, or else that of the hash function.
The statistical distance (`statisticalDistance`) between the results, which consist of the keys, the adversary's choices and the view, is at most $\zeta(n_0 + n_1 + n_2, k)$. -/
def StatefulProver.ZeroKnowledge {Parameters : Type}
    {Keys Published Instance Proof : Parameters → Type}
    (index : ∀ pp, DeterministicAlgorithm (Option (Keys pp)))
    (Z : ∀ pp, StatefulProver
      (Keys pp) (Published pp) (Instance pp) (Proof pp))
    (simulator : ∀ pp, StatefulSimulator
      (Keys pp) (Published pp) (Instance pp) (Proof pp))
    (N : Parameters → ℕ) (ζ : ℕ → ℕ → ℝ≥0∞) : Prop :=
  ∀ (n₀ n₁ n₂ k : ℕ),
    let Choice pp := (Z pp).Session n₂ (min k (N pp))
    let Result := Option (Σ pp, Keys pp × Choice pp ×
      InstanceView (Published pp) (Instance pp) (Proof pp))
    ∀ chooser : ParameterAdversary Keys Choice n₀ n₁,
    let real : RandomizedAlgorithm Result := do
      let (some ⟨pp, keys, session⟩, _) ← chooser.run index | pure none
      pure (some ⟨pp, keys, session, ← session.real keys⟩)
    let simulated : RandomizedAlgorithm Result := do
      let (some ⟨pp, keys, session⟩, _) ← chooser.run index | pure none
      let S := simulator pp
      let (published, state) ← S.start keys
      let view ← (session.verifier published).steps (.sample · .done)
        (fun state input => match S.programmed state input with
          | some a => pure (a, state)
          | none => .query input fun a => pure (a, state))
        (fun state x _ => S.simulateProof state x)
        session.environment session.proofs { key := published } state
      pure (some ⟨pp, keys, session, view⟩)
    statisticalDistance (Prob real) (Prob simulated) ≤ ζ (n₀ + n₁ + n₂) k

end Statements
