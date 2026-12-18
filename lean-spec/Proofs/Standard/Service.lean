-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Earlier.Service
import Proofs.Standard.Basic

/-! Written-out forms of definitions. -/
noncomputable section
open MeasureTheory
open scoped ENNReal Classical
namespace Statements

def LookAlike_old {I : Interface} {Leaked : Type}
    (service service' : Service I)
    (leak leak' : Batch I.Mode → PMF Leaked)
    (limits : Limits I.Mode) (error : ℝ≥0∞) : Prop :=
  ∀ run run' : Run I limits,
    run.adversary = run'.adversary →
    run.batchCount = run'.batchCount →
    (∀ view, (run.scheduler view).map
        (fun batch => (batch.mode, batch.corrupted, leak batch)) =
      (run'.scheduler view).map fun batch =>
        (batch.mode, batch.corrupted, leak' batch)) →
    statisticalDistance
      (Prob (service.world.experiment run.scheduler run.adversary
        run.batchCount))
      (Prob (service'.world.experiment run'.scheduler run'.adversary
        run'.batchCount)) ≤ error

theorem LookAlike_eq_old : @LookAlike = @LookAlike_old := by
  unfold LookAlike LookAlike_old; unfold LookAlikeOn; simp only [Standard.map_eq_map, Prod.mk.injEq]

end Statements
