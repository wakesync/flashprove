-- Copyright 2026 Anthropic PBC. Cf. VCV-io (Copyright (c) 2024 Devon Tuma; Apache-2.0) for a part.
-- SPDX-License-Identifier: Apache-2.0
import Statements.Service
/-! Earlier definitions, which only proofs use. -/
set_option backward.isDefEq.respectTransparency.types true
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ENNReal Classical
namespace Statements

/-! **Interfaces.** An _interface_ $I$ fixes what passes between a service and the outside. It consists of six sets:
- $\mathrm{Mode}$, the modes in which a batch can be proved;
- $\mathrm{Published}$, what the service publishes at the start;
- $\mathrm{BatchString}$, what it releases for a batch as a whole;
- $\mathrm{Package}$, what it gives to one client;
- $\mathrm{Answer}$, what it gives when it is asked about an earlier batch;
- $\mathrm{Ask}$, what can be asked about a batch. Unless it is given, this set has one element. -/
structure Interface where
  (Mode Published BatchString Package Answer : Type)
  Ask : Type := Unit

/-! **Batches.** A _batch_ $B$ consists of a mode and a list of client requests, some of which are marked as corrupted. -/
structure Batch (Mode : Type) where
  mode : Mode
  members : List (ClientRequest × Bool)

/-! **Corrupted requests.** The _corrupted requests_ of $B$ are its marked requests, in order. -/
def Batch.corrupted {Mode : Type} (batch : Batch Mode) :
    List ClientRequest :=
  (batch.members.filter (·.2)).map (·.1)

/-! **What is shown of a batch.** What is _shown_ of a batch is its mode, its proof string in $\mathrm{BatchString}$, and a list of client requests with their packages. -/
abbrev Shown (I : Interface) : Type :=
  I.Mode × I.BatchString × List (ClientRequest × I.Package)

/-! **Adversaries.** An _adversary_ $\mathcal A$ against a service with interface $I$ (`Interface`) acts for all corrupted clients and for whoever asks the service. It is a tree, in which each node is one of the following moves:
- stop;
- query the hash function at a bit string (`BitString`);
- draw a number from $\{0, \dots, N\}$;
- see what is shown (`Shown`) of the next batch;
- ask about batch number $i$, counted from $0$, naming an element of $\mathrm{Ask}$, and get an answer or nothing.

After every move but the first kind, the tree goes on as a function of what the adversary learned. -/
inductive Adversary (I : Interface) : Type
  | stop
  | query (input : BitString) (next : Digest → Adversary I)
  | sample (bound : ℕ) (next : Fin (bound + 1) → Adversary I)
  | nextBatch (next : Shown I → Adversary I)
  | ask (batch : ℕ) (what : I.Ask)
      (next : Option I.Answer → Adversary I)

/-! **Bounded adversaries.** Let $n, m, k \in \mathbb N$. The adversary is _bounded_ by $n$ queries and $m$ asks after $k$ batches if every path of the tree has the following properties:
- it makes at most $n$ queries to the hash function;
- it makes at most $m$ asks;
- each ask concerns one of the first $k$ batches or a batch seen earlier on the path. -/
def Adversary.Bounded {I : Interface} :
    Adversary I → (queries asks seen : ℕ) → Prop
  | .stop, _, _, _ => True
  | .query _ next, queries, asks, seen =>
      0 < queries ∧
        ∀ answer, (next answer).Bounded (queries - 1) asks seen
  | .sample _ next, queries, asks, seen =>
      ∀ draw, (next draw).Bounded queries asks seen
  | .nextBatch next, queries, asks, seen =>
      ∀ shown, (next shown).Bounded queries asks (seen + 1)
  | .ask batch _ next, queries, asks, seen =>
      0 < asks ∧ batch < seen ∧
        ∀ answer, (next answer).Bounded queries (asks - 1) seen

/-! **The view.** A _view_ $v$ records what an adversary has learned:
- a commitment (`Commitment`) and the published value;
- what was shown of each batch;
- each ask, with the number of its batch, what was asked and the answer or nothing;
- the query log (`Trace`);
- the numbers drawn. -/
structure ServiceView (I : Interface) where
  commitment : Commitment
  published : I.Published
  batches : List (Shown I) := []
  asks : List (ℕ × I.Ask × Option I.Answer) := []
  trace : Trace := []
  randomSamples : List ℕ := []

/-! **Worlds.** Let $m$ be a monad. Both randomized oracle algorithms (`RandomizedAlgorithm`) and probability distributions are used for $m$. A _world_ for $I$ answers an adversary. It consists of a set of states and of the following operations in $m$:
- $\mathrm{start}$ returns a commitment, a published value and a first state;
- $\mathrm{draw}$ returns a number in $\{0, \dots, N\}$;
- $\mathrm{query}$ answers a query to the hash function;
- $\mathrm{batch}$ returns what is shown of a batch;
- $\mathrm{ask}$ answers what is asked about the batch of a given number.

The last three also take a state and return the next one. -/
structure World (m : Type → Type) (I : Interface) where
  State : Type
  start : m (Commitment × I.Published × State)
  draw : (bound : ℕ) → m (Fin (bound + 1))
  query : State → BitString → m (Digest × State)
  batch : State → Batch I.Mode → m (Shown I × State)
  ask : State → ℕ → I.Ask → m (Option I.Answer × State)

/-! **The steps of the experiment.** Let $\mathcal D$ be a _scheduler_: a function that sends a view to a batch or to nothing. The _steps_ of the experiment carry out the moves of the adversary one after another, starting from a view, a state and a number $k$ of remaining batches. For each move,
- if the adversary stops, the steps end with the current view;
- if it queries, draws or asks, the world answers, and the view is extended by the move and its answer;
- if it wants the next batch, $\mathcal D$ is applied to the view. The steps end with the current view if $k = 0$ or if $\mathcal D$ gives nothing. Otherwise the view is extended by what the world shows of the batch that $\mathcal D$ gives, and $k$ decreases by $1$. -/
def World.steps {m : Type → Type} [Monad m] {I : Interface}
    (world : World m I)
    (scheduler : ServiceView I → Option (Batch I.Mode)) :
    Adversary I → ℕ → ServiceView I → world.State →
      m (ServiceView I)
  | .stop, _, view, _ => pure view
  | .query input next, remaining, view, state => do
      let (answer, state) ← world.query state input
      world.steps scheduler (next answer) remaining
        { view with trace := view.trace ++ [(input, answer)] }
        state
  | .sample bound next, remaining, view, state => do
      let draw ← world.draw bound
      world.steps scheduler (next draw) remaining
        { view with
          randomSamples := view.randomSamples ++ [draw.val] }
        state
  | .nextBatch _, 0, view, _ => pure view
  | .nextBatch next, remaining + 1, view, state =>
      match scheduler view with
      | none => pure view
      | some batch => do
        let (shown, state) ← world.batch state batch
        world.steps scheduler (next shown) remaining
          { view with batches := view.batches ++ [shown] } state
  | .ask batch what next, remaining, view, state => do
      let (answer, state) ← world.ask state batch what
      world.steps scheduler (next answer) remaining
        { view with asks := view.asks ++ [(batch, what, answer)] }
        state

/-! **The experiment.** Let an adversary (`Adversary`) be given for each commitment and published value. The _experiment_ with a world (`World`), a scheduler (`World.steps`) and at most $k$ batches starts the world, chooses the adversary for the commitment and the published value, and carries out its steps from the view that holds these two alone. Its result is the last view. -/
def World.experiment {m : Type → Type} [Monad m] {I : Interface}
    (world : World m I)
    (scheduler : ServiceView I → Option (Batch I.Mode))
    (adversary : Commitment → I.Published → Adversary I)
    (batchCount : ℕ) : m (ServiceView I) := do
  let (commitment, published, state) ← world.start
  world.steps scheduler (adversary commitment published) batchCount
    { commitment, published } state

/-! **Services.** A _service_ $Z$ with interface $I$ (`Interface`) consists of a set of states and of three randomized oracle algorithms (`RandomizedAlgorithm`):
- $\mathrm{start}$ returns a commitment, a published value and a first state;
- $\mathrm{batch}$ takes a state, a mode and a list of client requests, without marks. It returns a proof string for the batch, a package for each index $i$ of the list, and the next state;
- $\mathrm{ask}$ takes a state, the number of a batch and what is asked. It returns an answer or nothing, and the next state. -/
structure Service (I : Interface) where
  State : Type
  start : RandomizedAlgorithm
    (Commitment × I.Published × State)
  batch : State → I.Mode → List ClientRequest →
    RandomizedAlgorithm (I.BatchString × (ℕ → I.Package) × State)
  ask : State → ℕ → I.Ask →
    RandomizedAlgorithm (Option I.Answer × State)

/-! **The real world.** In the _real world_ of $Z$ (`World`), the hash function answers the queries, the numbers are uniform, and $Z$ does the rest. Of a batch, its mode and proof string are shown, with each corrupted request and that request's package. -/
def Service.world {I : Interface} (service : Service I) :
    World RandomizedAlgorithm I where
  State := service.State
  start := service.start
  draw bound := .sample bound .done
  query state input :=
    .query input fun answer => .done (answer, state)
  batch state batch := do
    let (proofString, package, state) ←
      service.batch state batch.mode (batch.members.map (·.1))
    pure ((batch.mode, proofString,
      (batch.members.zipIdx.filter (·.1.2)).map fun member =>
        (member.1.1, package member.2)), state)
  ask := service.ask

/-! **Simulators.** Let $T$ and $T'$ be sets. A _simulator_ $\mathcal S$ for an interface $I$ (`Interface`) with leaked values in $T$ and $T'$ consists of a set of states and of the following functions with random values:
- $\mathrm{start}$ takes a number of batches and gives a commitment, a published value and a first state;
- $\mathrm{query}$ answers a query to the hash function;
- $\mathrm{batch}$ takes a mode, a list of client requests and a value in $T$. It gives a proof string for the batch and a package for each index of the list;
- $\mathrm{ask}$ takes the number of a batch, what is asked and a value in $T'$. It gives an answer or nothing.

The last three also take a state and give the next one. -/
structure ServiceSimulator (I : Interface) (AtBatch AtAsk : Type)
    where
  State : Type
  start : ℕ → PMF (Commitment × I.Published × State)
  query : State → BitString → PMF (Digest × State)
  batch : State → I.Mode → List ClientRequest → AtBatch →
    PMF (I.BatchString × (ℕ → I.Package) × State)
  ask : State → ℕ → I.Ask → AtAsk →
    PMF (Option I.Answer × State)

/-! **Simulators that get only what is asked.** A simulator (`ServiceSimulator`) with leaked values in $T$ and $C$ acts _per ask_ as a simulator with leaked values in $T$ and in the functions from $\mathrm{Ask}$ to $C$. At an ask it gets only the function's value at what is asked. -/
def ServiceSimulator.perAsk {I : Interface} {AtBatch C : Type}
    (simulator : ServiceSimulator I AtBatch C) :
    ServiceSimulator I AtBatch (I.Ask → C) :=
  { simulator with
    ask := fun state batch what leaked =>
      simulator.ask state batch what (leaked what) }

/-! **The ideal world.** Let $\ell$ be a _leak_: a function that sends each batch to a probability distribution on $T \times T'$. In the _ideal world_ of $\mathcal S$ with leak $\ell$ and $k$ batches (`World`), $\mathcal S$ starts from $k$ and answers the queries, and the numbers are uniform. For each batch $B$, a pair $(t, t')$ is drawn from $\ell(B)$.
- $\mathcal S$ makes the proof string and the packages from the mode, the corrupted requests and $t$. The mode, the proof string and the corrupted requests with their packages are shown.
- $\mathcal S$ gets $t'$ with each ask about $B$.

An ask about a batch that has not occurred is answered by nothing. -/
def ServiceSimulator.world {I : Interface} {AtBatch AtAsk : Type}
    (simulator : ServiceSimulator I AtBatch AtAsk)
    (leak : Batch I.Mode → PMF (AtBatch × AtAsk))
    (batchCount : ℕ) : World PMF I where
  State := simulator.State × List AtAsk
  start := (simulator.start batchCount).map fun started =>
    (started.1, started.2.1, started.2.2, [])
  draw bound := PMF.uniformOfFintype (Fin (bound + 1))
  query state input := (simulator.query state.1 input).map
    fun answered => (answered.1, answered.2, state.2)
  batch state batch := do
    let (now, later) ← leak batch
    let (proofString, package, next) ←
      simulator.batch state.1 batch.mode batch.corrupted now
    pure ((batch.mode, proofString,
      batch.corrupted.zipIdx.map fun member =>
        (member.1, package member.2)), next, state.2 ++ [later])
  ask state batch what :=
    match state.2[batch]? with
    | none => pure (none, state)
    | some later =>
        (simulator.ask state.1 batch what later).map fun made =>
          (made.1, made.2, state.2)

/-! **Limits.** _Limits_ $\Lambda$ consist of a relation, which says when a list of client requests is _admitted_ as a batch of a given mode, and of three natural numbers, which bound the batches, the queries and the asks. -/
structure Limits (Mode : Type) where
  admits : Mode → List ClientRequest → Prop
  (batches queries asks : ℕ)

/-! **Runs within limits.** A _run_ within limits $\Lambda$ (`Limits`) consists of a scheduler $\mathcal D$ (`World.steps`), an adversary $\mathcal A$ (`Adversary`) for each commitment and published value, and a number $k$ of batches, such that
- each batch that $\mathcal D$ gives is admitted;
- each $\mathcal A$ is bounded, after $0$ batches, by the numbers of queries and asks in $\Lambda$;
- $k$ is at most the number of batches in $\Lambda$. -/
structure Run (I : Interface) (limits : Limits I.Mode) where
  scheduler : ServiceView I → Option (Batch I.Mode)
  adversary : Commitment → I.Published → Adversary I
  batchCount : ℕ
  fits : ∀ view, ∀ batch ∈ scheduler view,
    limits.admits batch.mode (batch.members.map (·.1))
  bounded : ∀ commitment published,
    (adversary commitment published).Bounded
      limits.queries limits.asks 0
  few : batchCount ≤ limits.batches

/-! **Properties that hold in every run.** Let $\phi$ be a property of a hash function and a view. It _holds in every run_ of a service $Z$ (`Service`) within limits $\Lambda$ if $\phi(h, v)$ is true for
- every run within $\Lambda$ (`Run`),
- every hash function $h$ (`Hash`), and
- every view $v$ that has positive probability under $h$ in the experiment of the run in the real world of $Z$ (`World.experiment`). -/
def HoldsInEveryRun {I : Interface} (service : Service I)
    (limits : Limits I.Mode)
    (property : Hash → ServiceView I → Prop) : Prop :=
  ∀ (run : Run I limits) (hash : Hash),
    ∀ view ∈ ((service.world.experiment run.scheduler run.adversary
      run.batchCount).run hash).support,
      property hash view

/-! **Zero knowledge up to a leak.** Let $Z$ be a service (`Service`), $\mathcal S$ a simulator and $\ell$ a leak (`ServiceSimulator`), $\Lambda$ limits and $\varepsilon \ge 0$. The service has _zero knowledge up to_ $\ell$ within $\Lambda$, by $\mathcal S$ and with error $\varepsilon$, if the following holds for every run within $\Lambda$ (`Run`), in the experiment (`World.experiment`):
- the view in the real world of $Z$ and the view in the ideal world of $\mathcal S$ with leak $\ell$ have statistical distance at most $\varepsilon$ (`statisticalDistance`);
- in the ideal world, the query log is consistent (`Trace.Consistent`) with probability $1$. -/
def ZeroKnowledgeBy {I : Interface} {AtBatch AtAsk : Type}
    (simulator : ServiceSimulator I AtBatch AtAsk)
    (service : Service I)
    (leak : Batch I.Mode → PMF (AtBatch × AtAsk))
    (limits : Limits I.Mode) (error : ℝ≥0∞) : Prop :=
  ∀ run : Run I limits,
    let ideal := (simulator.world leak run.batchCount).experiment
      run.scheduler run.adversary run.batchCount
    statisticalDistance
      (Prob (service.world.experiment run.scheduler run.adversary
        run.batchCount))
      ideal.toOuterMeasure ≤ error ∧
    ideal.toOuterMeasure {view | ¬ view.trace.Consistent} = 0

/-! **Services that look alike on related batches.** Let $Z$ and $Z'$ be services with the same interface (`Service`), and let a relation between batches be given. The services _look alike on related batches_, within limits $\Lambda$ and with error $\varepsilon$, if the following holds for any two runs within $\Lambda$ (`Run`) with the same adversary and the same number of batches. Suppose that, at every view, either both schedulers give nothing, or they give related batches. Then the views of the two experiments, in the real worlds of $Z$ and $Z'$, have statistical distance at most $\varepsilon$ (`statisticalDistance`). -/
def LookAlikeOn {I : Interface} (Z Z' : Service I)
    (Related : Batch I.Mode → Batch I.Mode → Prop)
    (limits : Limits I.Mode) (error : ℝ≥0∞) : Prop :=
  ∀ run run' : Run I limits,
    run.adversary = run'.adversary →
    run.batchCount = run'.batchCount →
    (∀ view,
      (run.scheduler view).Rel Related (run'.scheduler view)) →
    statisticalDistance
      (Prob (Z.world.experiment run.scheduler run.adversary
        run.batchCount))
      (Prob (Z'.world.experiment run'.scheduler run'.adversary
        run'.batchCount)) ≤ error

/-! **Services that look alike.** Let the services have leaks $\ell$ and $\ell'$. They _look alike up to_ these leaks if they look alike on batches $B$ and $B'$ with the same mode, the same corrupted requests and $\ell(B) = \ell'(B')$. -/
def LookAlike {I : Interface} {Leaked : Type} (Z Z' : Service I)
    (leak leak' : Batch I.Mode → PMF Leaked) :
    Limits I.Mode → ℝ≥0∞ → Prop :=
  LookAlikeOn Z Z' fun B B' => B.mode = B'.mode ∧
    B.corrupted = B'.corrupted ∧ leak B = leak' B'

end Statements
