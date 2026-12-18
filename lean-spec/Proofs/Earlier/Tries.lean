-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Earlier.LongExactRequests
import Proofs.Earlier.ServiceQueries
/-! Earlier definitions, which only proofs use. -/
set_option backward.isDefEq.respectTransparency.types true
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ENNReal Classical
namespace Statements

/-! **Turns that are tries.** In an interface (`Interface`) _with tries_, a mode has a further bit, which marks the batch as _lost_. So the scheduler names it before the turn, and everyone sees it. The string of a batch and the packages may be missing. -/
abbrev Interface.withTries (I : Interface) : Interface :=
  { I with
    Mode := I.Mode × Bool
    BatchString := Option I.BatchString
    Package := Option I.Package }

/-! **Services that try a batch.** Let $Z$ be a service (`Service`), and let an algorithm, the _try_, return either nothing or what $Z$ could return for a batch. The service $Z$ _with tries_ runs the try for each batch. It _keeps_ the result if there is one and the batch isn't lost. Otherwise it _drops_ the batch: it shows nothing and keeps its state. An ask about a kept batch is answered by $Z$ (`batchAt`), and any other by nothing. -/
def Service.withTries {I : Interface} (Z : Service I)
    (attempt : Z.State → I.Mode → List ClientRequest → RandomizedAlgorithm
      (Option (I.BatchString × (ℕ → I.Package) × Z.State))) :
    Service I.withTries where
  State := List Turn × Z.State
  start := do
    let (commitment, published, state) ← Z.start
    pure (commitment, published, [], state)
  batch := fun (turns, state) (mode, lost) requests => do
    match ← attempt state mode requests, lost with
    | some (proofString, package, next), false =>
      pure (some proofString, fun i => some (package i),
        turns ++ [.batch], next)
    | _, _ => pure (none, fun _ => none, turns ++ [.refused], state)
  ask := fun (turns, state) turn what =>
    match batchAt turns turn with
    | none => pure (none, turns, state)
    | some batch => do
      let (answer, state) ← Z.ask state batch what
      pure (answer, turns, state)

/-! **The kept part of a view.** The _kept part_ of a view has the batches with a string, with the packages that are not missing, and the asks about these batches, which are numbered in their order. -/
def ServiceView.kept {I : Interface} (view : ServiceView I.withTries) :
    ServiceView I :=
  let turns := view.batches.map fun (_, proofString, _) =>
    if proofString.isSome then Turn.batch else .refused
  { view with
    batches := view.batches.filterMap
      fun ((mode, _), proofString, packages) => proofString.map
        (mode, ·, packages.filterMap fun own => own.2.map (own.1, ·))
    asks := view.asks.filterMap fun (turn, asked) =>
      (batchAt turns turn).map (·, asked) }

end Statements
