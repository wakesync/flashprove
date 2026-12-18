-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Face/LookAlike.lean: two services that the adversary cannot tell apart while they leak the same.
-/
import Face.Service

set_option autoImplicit false
open scoped ENNReal
noncomputable section

namespace VerifiableInference

/-- One adversary meets two services, each with its own scheduler. If on every view the two schedulers both stop, or pick
batches with the same mode, corrupted requests and leak, then the two distributions of views are within the error. -/
def LookAlike {I : Interface} {Leaked : Type} (service service' : Service I) (leak leak' : Batch I.Mode → PMF Leaked)
    (limits : Limits I.Mode) (error : ℝ≥0∞) : Prop :=
  ∀ run run' : Run I limits, run.adversary = run'.adversary → run.batchCount = run'.batchCount →
    (∀ view, (run.scheduler view).map (fun batch => (batch.mode, batch.corrupted, leak batch)) =
      (run'.scheduler view).map fun batch => (batch.mode, batch.corrupted, leak' batch)) →
    statisticalDistance (Prob (service.world.experiment run.scheduler run.adversary run.batchCount))
      (Prob (service'.world.experiment run'.scheduler run'.adversary run'.batchCount)) ≤ error

end VerifiableInference
