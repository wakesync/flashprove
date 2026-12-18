-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Face/LookAlikeAcross.lean: two services compared in runs that each keep limits of their own. LookAlike has one set of limits for both. Definitions only.
LIMITS, first. Nothing bounds the distance of what is told; where no two runs tell the same, or a side admits no batch, the lines are empty; an error of 1 or more says nothing.
-/
import Face.ProofService
import Face.LookAlike
import Face.Shares

set_option autoImplicit false
noncomputable section
open scoped ENNReal

namespace VerifiableInference
variable {I : Interface} {AtBatch AtPart : Type} (simulator : ServiceSimulator I AtBatch AtPart) (leak leak' : Batch I.Mode → PMF (AtBatch × AtPart)) (service service' : Service I) (limits limits' : Limits I.Mode) (error : ℝ≥0∞)

/-- **Two services look alike to a watcher**: no batch holds a request of the party's own, and at every view both schedulers stop or pick one mode. No leak is named. -/
def AlikeToWatchers : Prop :=
  ∀ (run : Run I limits) (run' : Run I limits'), run.adversary = run'.adversary → run.batchCount = run'.batchCount →
    (∀ view, ∀ batch ∈ run.scheduler view, batch.corrupted = []) → (∀ view, ∀ batch ∈ run'.scheduler view, batch.corrupted = []) →
    (∀ view, (run.scheduler view).map (·.mode) = (run'.scheduler view).map (·.mode)) →
    statisticalDistance (Prob (service.world.experiment run.scheduler run.adversary run.batchCount)) (Prob (service'.world.experiment run'.scheduler run'.adversary run'.batchCount)) ≤ error
end VerifiableInference
