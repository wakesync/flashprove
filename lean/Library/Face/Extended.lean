-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Face/Extended.lean: the real world seen through an extension, and worlds that are close. No protocol is named.
-/
import Face.SimulatorFacts

set_option autoImplicit false
noncomputable section
open scoped ENNReal

namespace VerifiableInference

variable {I J : Interface} {AtBatch AtPart AtBatch' AtPart' : Type}

/-- As ServiceSimulator.extend, over the service and the hash function. -/
def World.extend (below : World RandomizedOracleAlgorithm I) (extension : Extension I J) : World RandomizedOracleAlgorithm J where
  State := extension.State × below.State
  start := do
    let (commitment, published, state) ← below.start
    let (published, own) ← extension.start commitment published
    pure (commitment, published, own, state)
  draw := below.draw
  query state input := do
    let (digest, own) ← extension.query state.1 input
    pure (digest, own, state.2)
  batch state batch := do
    let (shown, next) ← below.batch state.2 ⟨extension.mode batch.mode, batch.members⟩
    let (file, package, own) ← extension.batch state.1 shown
    pure ((batch.mode, file, batch.corrupted.zipIdx.map fun member => (member.1, package member.2)), own, next)
  part state batch ask := do
    let (part, next) ← (extension.asks state.1 batch ask).elim (pure (none, state.2)) (below.part state.2 batch)
    let (part, own) ← extension.part state.1 batch ask part
    pure (part, own, next)

/-- In every run within the limits the views are within the distance. -/
def World.Near (first second : World RandomizedOracleAlgorithm I) (limits : Limits I.Mode) (error : ℝ≥0∞) : Prop :=
  ∀ run : Run I limits, statisticalDistance (Prob (first.experiment run.scheduler run.adversary run.batchCount))
    (Prob (second.experiment run.scheduler run.adversary run.batchCount)) ≤ error

/-- The law of the view in the ideal world. -/
def Run.ideal {limits : Limits I.Mode} (run : Run I limits) (simulator : ServiceSimulator I AtBatch AtPart) (leak : Batch I.Mode → PMF (AtBatch × AtPart)) :=
  (simulator.world leak run.batchCount).experiment run.scheduler run.adversary run.batchCount

/-- The first clause of ZeroKnowledgeBy, for any real world. -/
def World.SimulatedBy (world : World RandomizedOracleAlgorithm I) (simulator : ServiceSimulator I AtBatch AtPart) (leak : Batch I.Mode → PMF (AtBatch × AtPart))
    (limits : Limits I.Mode) (error : ℝ≥0∞) : Prop :=
  ∀ run : Run I limits, statisticalDistance (Prob (world.experiment run.scheduler run.adversary run.batchCount)) (eventProbability (run.ideal simulator leak)) ≤ error

/-- The second clause. -/
def ServiceSimulator.AnswersConsistently (simulator : ServiceSimulator I AtBatch AtPart) (leak : Batch I.Mode → PMF (AtBatch × AtPart)) (limits : Limits I.Mode) : Prop :=
  ∀ run : Run I limits, eventProbability (run.ideal simulator leak) {view | ¬ view.queryLog.Consistent} = 0

end VerifiableInference
