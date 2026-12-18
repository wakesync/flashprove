-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Cf. VCV-io (Copyright (c) 2024 Devon Tuma; Apache-2.0) for a part.
Face/Service.lean: three general definitions that extend FlashProve 0.16.0's to a service that proves batches of requests and
answers a bit check: verdicts are sound, a property holds in every run, zero knowledge up to a stated leak. No protocol is named.
-/
import VerifiableInference.Statements

set_option autoImplicit false
open scoped ENNReal
noncomputable section

namespace VerifiableInference

/-! ## 1. Verdicts for a bit check -/

/-- A client holds its request and its files. A bit check is a check, not a party, and needs neither: it reads the part of the files that the whole batch
shares and evidence from the prover, and reads something off each slot of the batch, or nothing. There are two commitments, to
the model and to the safeguard; more may be announced with the second. -/
structure BitCheck (Announced : Type := Commitment) where
  (ClientFiles Shared Evidence Reading : Type)
  shared : ClientFiles → Shared
  slot : ClientFiles → ℕ
  check : Commitment × Announced → List Token → List Token → ClientFiles → DeterministicOracleAlgorithm Bool
  read : Commitment × Announced → Shared → Evidence → DeterministicOracleAlgorithm (ℕ → Option Reading)

/-- If a client's check accepts and the bit check reads something off that client's slot, then it is the right reading for the
client's request under the two extracted secrets, but for the error. The experiment is that of Sound. -/
def VerdictsSound {Announced Weights Safeguard : Type} (bitCheck : BitCheck Announced)
    (extractor : Commitment → QueryLog → Option Weights) (extractor' : Announced → QueryLog → Option Safeguard)
    (IsRight : Weights → Safeguard → List Token → List Token → bitCheck.Reading → Prop) (ε : ℕ → ℝ≥0∞) : Prop :=
  ∀ (committerQueries proverQueries : ℕ) (State : Type)
    (committer : RandomizedOracleAlgorithm ((Commitment × Announced) × State)), committer.QueryBound committerQueries →
    ∀ prover : State → RandomizedOracleAlgorithm (List Token × List Token × bitCheck.ClientFiles × bitCheck.Evidence),
      (∀ state, (prover state).QueryBound proverQueries) →
      Prob (do
          let ((commitments, state), queryLog) ← committer.withQueryLog
          let (prompt, output, files, evidence) ← prover state
          let accepted ← (bitCheck.check commitments prompt output files).asExperimentStep
          let readings ← (bitCheck.read commitments (bitCheck.shared files) evidence).asExperimentStep
          pure (extractor commitments.1 queryLog, extractor' commitments.2 queryLog, prompt, output, accepted,
            readings (bitCheck.slot files)))
        {(extracted, extracted', prompt, output, accepted, reading) |
          accepted = true ∧ ∃ r ∈ reading, ¬ ∃ weights ∈ extracted, ∃ safeguard ∈ extracted', IsRight weights safeguard prompt output r}
        ≤ ε (committerQueries + proverQueries)

/-! ## 2. A service and the party that watches it -/

/-- What passes between a service and the outside: the rule under which a batch is proved, the files shown at the start, the file
that a batch shares, what one client gets, what may be asked for later, and the part of the batch that is then shown. -/
structure Interface where
  (Mode Published BatchFile Package Ask Part : Type)

/-- A client's request: a number of its own choice, a prompt and an output. -/
structure ClientRequest where
  nonce : ℕ
  (prompt output : List Token)

/-- A batch: its mode and its requests, each with a bit that says whether the client shows its package to the adversary. -/
structure Batch (Mode : Type) where
  mode : Mode
  members : List (ClientRequest × Bool)

def Batch.corrupted {Mode : Type} (batch : Batch Mode) : List ClientRequest := (batch.members.filter (·.2)).map (·.1)

variable {I : Interface}

/-- What the adversary sees of a batch: the mode, the file that the batch shares, and the packages of the corrupted clients. -/
abbrev Shown (I : Interface) : Type := I.Mode × I.BatchFile × List (ClientRequest × I.Package)

/-- All corrupted clients together. Beside the moves of MaliciousVerifier it may ask, at any later time, for a
part of an earlier batch. -/
inductive Adversary (I : Interface) : Type
  | stop
  | query (input : BitString) (next : Digest → Adversary I)
  | sample (bound : ℕ) (next : Fin (bound + 1) → Adversary I)
  | nextBatch (next : Shown I → Adversary I)
  | askPart (batch : ℕ) (ask : I.Ask) (next : Option I.Part → Adversary I)

/-- At most so many queries and so many asks for parts on every path, each ask of a batch among those seen. -/
def Adversary.Bounded : Adversary I → (queries parts seen : ℕ) → Prop
  | .stop, _, _, _ => True
  | .query _ next, queries, parts, seen => 0 < queries ∧ ∀ answer, (next answer).Bounded (queries - 1) parts seen
  | .sample _ next, queries, parts, seen => ∀ draw, (next draw).Bounded queries parts seen
  | .nextBatch next, queries, parts, seen => ∀ shown, (next shown).Bounded queries parts (seen + 1)
  | .askPart batch _ next, queries, parts, seen => 0 < parts ∧ batch < seen ∧ ∀ part, (next part).Bounded queries (parts - 1) seen

structure ServiceView (I : Interface) where
  commitment : Commitment
  published : I.Published
  batches : List (Shown I) := []
  parts : List (ℕ × I.Ask × Option I.Part) := []
  queryLog : QueryLog := []
  randomSamples : List ℕ := []

/-- Whoever answers the adversary, in the monad m. -/
structure World (m : Type → Type) (I : Interface) where
  State : Type
  start : m (Commitment × I.Published × State)
  draw : (bound : ℕ) → m (Fin (bound + 1))
  query : State → BitString → m (Digest × State)
  batch : State → Batch I.Mode → m (Shown I × State)
  part : State → ℕ → I.Ask → m (Option I.Part × State)

/-- The steps of both experiments. The scheduler picks the next batch from the view so far, or ends the experiment. -/
def World.steps {m : Type → Type} [Monad m] (world : World m I) (scheduler : ServiceView I → Option (Batch I.Mode)) :
    Adversary I → ℕ → ServiceView I → world.State → m (ServiceView I)
  | .stop, _, view, _ => pure view
  | .query input next, remaining, view, state => do
      let (answer, state) ← world.query state input
      world.steps scheduler (next answer) remaining { view with queryLog := view.queryLog ++ [(input, answer)] } state
  | .sample bound next, remaining, view, state => do
      let draw ← world.draw bound
      world.steps scheduler (next draw) remaining { view with randomSamples := view.randomSamples ++ [draw.val] } state
  | .nextBatch _, 0, view, _ => pure view
  | .nextBatch next, remaining + 1, view, state =>
      match scheduler view with
      | none => pure view
      | some batch => do
        let (shown, state) ← world.batch state batch
        world.steps scheduler (next shown) remaining { view with batches := view.batches ++ [shown] } state
  | .askPart batch ask next, remaining, view, state => do
      let (part, state) ← world.part state batch ask
      world.steps scheduler (next part) remaining { view with parts := view.parts ++ [(batch, ask, part)] } state

/-- An experiment with up to batchCount batches. -/
def World.experiment {m : Type → Type} [Monad m] (world : World m I) (scheduler : ServiceView I → Option (Batch I.Mode))
    (adversary : Commitment → I.Published → Adversary I) (batchCount : ℕ) : m (ServiceView I) := do
  let (commitment, published, state) ← world.start
  world.steps scheduler (adversary commitment published) batchCount { commitment, published } state

/-- An honest service at fixed secrets. For a batch it returns the shared file and, by index, a package for each request. It is
not told who is corrupted. -/
structure Service (I : Interface) where
  State : Type
  start : RandomizedOracleAlgorithm (Commitment × I.Published × State)
  batch : State → I.Mode → List ClientRequest → RandomizedOracleAlgorithm (I.BatchFile × (ℕ → I.Package) × State)
  part : State → ℕ → I.Ask → RandomizedOracleAlgorithm (Option I.Part × State)

/-- The real world: the service and the hash function. -/
def Service.world (service : Service I) : World RandomizedOracleAlgorithm I where
  State := service.State
  start := service.start
  draw bound := .sample bound .done
  query state input := .query input fun answer => .done (answer, state)
  batch state batch := do
    let (file, package, state) ← service.batch state batch.mode (batch.members.map (·.1))
    pure ((batch.mode, file, (batch.members.zipIdx.filter (·.1.2)).map fun member => (member.1.1, package member.2)), state)
  part := service.part

/-- The same service, of whose published files only a part is shown. -/
def Service.showing (service : Service I) {Posted : Type} (posted : I.Published → Posted) :
    Service { I with Published := Posted } :=
  { service with start := service.start.bind fun started => .done (started.1, posted started.2.1, started.2.2) }

/-- A simulator. With a batch it gets the mode, the corrupted requests and one leaked value; with an ask, a second one. -/
structure ServiceSimulator (I : Interface) (AtBatch AtPart : Type) where
  State : Type
  start : ℕ → PMF (Commitment × I.Published × State)
  query : State → BitString → PMF (Digest × State)
  batch : State → I.Mode → List ClientRequest → AtBatch → PMF (I.BatchFile × (ℕ → I.Package) × State)
  part : State → ℕ → I.Ask → AtPart → PMF (Option I.Part × State)

/-- The ideal world. Both leaked values of a batch are drawn with it; the second is kept until a part of that batch is asked. -/
def ServiceSimulator.world {AtBatch AtPart : Type} (simulator : ServiceSimulator I AtBatch AtPart)
    (leak : Batch I.Mode → PMF (AtBatch × AtPart)) (batchCount : ℕ) : World PMF I where
  State := simulator.State × List AtPart
  start := (simulator.start batchCount).map fun started => (started.1, started.2.1, started.2.2, [])
  draw bound := PMF.uniformOfFintype (Fin (bound + 1))
  query state input := (simulator.query state.1 input).map fun answered => (answered.1, answered.2, state.2)
  batch state batch := do
    let (now, later) ← leak batch
    let (file, package, next) ← simulator.batch state.1 batch.mode batch.corrupted now
    pure ((batch.mode, file, batch.corrupted.zipIdx.map fun member => (member.1, package member.2)), next, state.2 ++ [later])
  part state batch ask :=
    match state.2[batch]? with
    | none => pure (none, state)
    | some later => (simulator.part state.1 batch ask later).map fun made => (made.1, made.2, state.2)

/-- The limits within which a statement on a service holds: which lists of requests may form a batch of a mode, and how many
batches, queries and asks for parts there may be. -/
structure Limits (Mode : Type) where
  admits : Mode → List ClientRequest → Prop
  (batches queries parts : ℕ)

/-- The same limits, for modes that each name a mode. -/
def Limits.on {Mode Mode' : Type} (limits : Limits Mode) (mode : Mode' → Mode) : Limits Mode' :=
  { limits with admits := fun named => limits.admits (mode named) }

/-- A scheduler, an adversary and a number of batches within the limits. The scheduler stands for all clients and for whoever writes
the outputs and forms the batches; it is a function of the adversary's view. -/
structure Run (I : Interface) (limits : Limits I.Mode) where
  scheduler : ServiceView I → Option (Batch I.Mode)
  adversary : Commitment → I.Published → Adversary I
  batchCount : ℕ
  fits : ∀ view, ∀ batch ∈ scheduler view, limits.admits batch.mode (batch.members.map (·.1))
  bounded : ∀ commitment published, (adversary commitment published).Bounded limits.queries limits.parts 0
  few : batchCount ≤ limits.batches

/-! ## 3. Perfect completeness and zero knowledge -/

/-- A property of the view holds in every run, for every hash function and all random choices. -/
def HoldsInEveryRun (service : Service I) (limits : Limits I.Mode) (property : Hash → ServiceView I → Prop) : Prop :=
  ∀ (run : Run I limits) (hash : Hash),
    ∀ view ∈ ((service.world.experiment run.scheduler run.adversary run.batchCount).run hash).support, property hash view

/-- Zero knowledge up to a leak, by a given simulator: the two clauses of ZeroKnowledge. The scheduler and the adversary may
depend on the secrets of the service, so what the requests, the outputs and the forming of batches tell is not counted. -/
def ZeroKnowledgeBy {AtBatch AtPart : Type} (simulator : ServiceSimulator I AtBatch AtPart) (service : Service I)
    (leak : Batch I.Mode → PMF (AtBatch × AtPart)) (limits : Limits I.Mode) (error : ℝ≥0∞) : Prop :=
  ∀ run : Run I limits,
    let ideal := (simulator.world leak run.batchCount).experiment run.scheduler run.adversary run.batchCount
    statisticalDistance (Prob (service.world.experiment run.scheduler run.adversary run.batchCount)) (eventProbability ideal)
      ≤ error ∧
    eventProbability ideal {view | ¬ view.queryLog.Consistent} = 0

end VerifiableInference
