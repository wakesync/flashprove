-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Face/ServiceLinks.lean: a service that renews its working files by links. A link is a move of the scheduler. No protocol is named.
Limits: one current link; a batch is served from the latest link. Number and time of the links are shown.
-/
import Face.Service

set_option autoImplicit false
noncomputable section

namespace VerifiableInference
variable {I : Interface} {LinkFile Mode AtBatch AtPart : Type}

/-- A turn is a batch of a mode or, without a mode, a link. A turn that is refused has no file. -/
abbrev Interface.withLinks (I : Interface) (LinkFile : Type) : Interface :=
  { I with Mode := Option I.Mode, BatchFile := Option (I.BatchFile ⊕ LinkFile), Package := Option I.Package }

inductive Served
  | batch | link | refused
  deriving DecidableEq

/-- At most so many links, and so many batches at the start and after each link. -/
structure LinkBudget where
  (links batches : ℕ)

def LinkBudget.Allows (budget : LinkBudget) (turns : List Served) : Option Mode → Prop
  | none => turns.count .link < budget.links
  | some _ => (turns.reverse.takeWhile (· ≠ .link)).count .batch < budget.batches

instance (budget : LinkBudget) (turns : List Served) : ∀ move : Option Mode, Decidable (budget.Allows turns move)
  | none | some _ => Nat.decLt _ _

/-- The number of a turn's batch among the batches that were served. -/
def batchAt (turns : List Served) (turn : ℕ) : Option ℕ := if turns[turn]? = some .batch then some ((turns.take turn).count .batch) else none

/-- A service that can make the link with a given number. -/
structure LinkingService (I : Interface) (LinkFile : Type) extends Service I where
  link : State → ℕ → RandomizedOracleAlgorithm (LinkFile × State)

/-- The service that runs as the given one until its first link, and after a link by what the link has left. -/
def Service.linking (before : Service I) {Current : Type} (link : before.State → ℕ → RandomizedOracleAlgorithm (LinkFile × Current × before.State))
    (after : Current → before.State → I.Mode → List ClientRequest → RandomizedOracleAlgorithm (I.BatchFile × (ℕ → I.Package) × before.State)) :
    LinkingService I LinkFile where
  State := Option Current × before.State
  start := before.start.bind fun started => .done (started.1, started.2.1, none, started.2.2)
  batch := fun (current, state) mode requests =>
    (current.elim before.batch after state mode requests).bind fun made => .done (made.1, made.2.1, current, made.2.2)
  part := fun (current, state) batch ask => (before.part state batch ask).bind fun made => .done (made.1, current, made.2)
  link := fun (_, state) number => (link state number).bind fun made => .done (made.1, some made.2.1, made.2.2)

/-- A simulator that can make a link. It is told the number of the link and nothing else. -/
structure LinkingSimulator (I : Interface) (LinkFile AtBatch AtPart : Type) extends ServiceSimulator I AtBatch AtPart where
  link : State → ℕ → PMF (LinkFile × State)

/-- **The service with links.** It numbers them from 1 and refuses a turn beyond the budget. -/
def LinkingService.within (service : LinkingService I LinkFile) (budget : LinkBudget) : Service (I.withLinks LinkFile) where
  State := List Served × service.State
  start := do
    let (commitment, published, state) ← service.start
    pure (commitment, published, [], state)
  batch := fun (turns, state) move requests =>
    if budget.Allows turns move then match move with
      | none => do
        let (link, state) ← service.link state (turns.count .link + 1)
        pure (some (.inr link), fun _ => none, turns ++ [.link], state)
      | some mode => do
        let (file, package, state) ← service.batch state mode requests
        pure (some (.inl file), fun index => some (package index), turns ++ [.batch], state)
    else pure (none, fun _ => none, turns ++ [.refused], state)
  part := fun (turns, state) turn ask => (batchAt turns turn).elim (pure (none, turns, state)) fun batch => do
    let (part, state) ← service.part state batch ask
    pure (part, turns, state)

def LinkingSimulator.within (simulator : LinkingSimulator I LinkFile AtBatch AtPart) (budget : LinkBudget) :
    ServiceSimulator (I.withLinks LinkFile) (Option AtBatch) (Option AtPart) where
  State := List Served × simulator.State
  start count := (simulator.start count).map fun started => (started.1, started.2.1, [], started.2.2)
  query state input := (simulator.query state.2 input).map fun answered => (answered.1, state.1, answered.2)
  batch := fun (turns, state) move requests leaked =>
    if budget.Allows turns move then match move, leaked with
      | some mode, some leaked => do
        let (file, package, state) ← simulator.batch state mode requests leaked
        pure (some (.inl file), fun index => some (package index), turns ++ [.batch], state)
      | _, _ => do
        let (link, state) ← simulator.link state (turns.count .link + 1)
        pure (some (.inr link), fun _ => none, turns ++ [.link], state)
    else pure (none, fun _ => none, turns ++ [.refused], state)
  part := fun (turns, state) turn ask leaked => match batchAt turns turn, leaked with
    | some batch, some leaked => (simulator.part state batch ask leaked).map fun made => (made.1, turns, made.2)
    | _, _ => pure (none, turns, state)

/-- A link leaks nothing. -/
def leakWithLinks (leak : Batch Mode → PMF (AtBatch × AtPart)) : Batch (Option Mode) → PMF (Option AtBatch × Option AtPart)
  | ⟨some mode, members⟩ => (leak ⟨mode, members⟩).map (Prod.map some some)
  | ⟨none, _⟩ => PMF.pure (none, none)

/-- A link has no request and counts as a batch. -/
def Limits.withLinks (limits : Limits Mode) : Limits (Option Mode) :=
  { limits with admits := fun move requests => move.elim (requests = []) (limits.admits · requests) }

variable (view : ServiceView (I.withLinks LinkFile))

def ServiceView.turns : List Served :=
  view.batches.map fun | (_, some (.inl _), _) => .batch | (_, some (.inr _), _) => .link | (_, none, _) => .refused

def ServiceView.links : List LinkFile := view.batches.filterMap fun shown => shown.2.1.bind (·.getRight?)

/-- The last link before a turn. -/
def ServiceView.linkBefore (turn : ℕ) : Option LinkFile := ({ view with batches := view.batches.take turn }).links.getLast?

/-- The batches that were served, and the asks for their parts. -/
def ServiceView.withoutLinks : ServiceView I :=
  { view with
    batches := view.batches.filterMap fun
      | (some mode, some (.inl file), packages) => some (mode, file, packages.filterMap fun own => own.2.map (own.1, ·))
      | _ => none
    parts := view.parts.filterMap fun (turn, asked) => (batchAt view.turns turn).map (·, asked) }

/-- Every turn within the budget is served, a batch with a package for each corrupted client, and every other turn is refused. -/
def ServiceView.ServedWithin (budget : LinkBudget) : Prop :=
  ∀ turn shown, view.batches[turn]? = some shown →
    if budget.Allows (view.turns.take turn) shown.1 then
      (∃ file ∈ shown.2.1, file.isLeft = shown.1.isSome) ∧ ∀ own ∈ shown.2.2, own.2.isSome
    else shown.2.1 = none

end VerifiableInference
