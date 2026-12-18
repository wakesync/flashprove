-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Face/HidingAtString.lean: zero knowledge when some hash values are prescribed, and the core simulator that starts from a table of answers. Definitions only.
-/
import Face.FixedString
import Face.Shares

set_option autoImplicit false
noncomputable section
open scoped ENNReal

namespace VerifiableInference

/-- **ZeroKnowledgeBy with prescribed hash values**: the hash function of the real world has these values and is uniform at all other inputs. Service, scheduler and adversary
come after the values and may depend on them. A query at an input with a prescribed value counts toward the bound. -/
def ZeroKnowledgeAtValuesBy {I : Interface} {AtBatch AtPart : Type} (values : BitString → Option Digest) (simulator : ServiceSimulator I AtBatch AtPart) (service : Service I)
    (leak : Batch I.Mode → PMF (AtBatch × AtPart)) (limits : Limits I.Mode) (error : ℝ≥0∞) : Prop :=
  ∀ run : Run I limits,
    let ideal := (simulator.world leak run.batchCount).experiment run.scheduler run.adversary run.batchCount
    statisticalDistance (ProbWithValues values (service.world.experiment run.scheduler run.adversary run.batchCount)) (eventProbability ideal)
      ≤ error ∧
    eventProbability ideal {view | ¬ view.queryLog.Consistent} = 0

end VerifiableInference

namespace FlashProve.Compiler
open VerifiableInference

/-- The core (Drafter.simulator) whose table holds the given answers at the start. -/
def Drafter.simulatorFrom {Mode Published Outcome Verdict Report : Type} {verdictOf : Report → Option Verdict}
    (drafter : Drafter Mode Published Outcome Verdict Report verdictOf) (table : Table) (slots : ℕ) :
    ServiceSimulator (proofsOnly Mode Published Report) (List Bool × List (Fin slots)) (List Report) :=
  { drafter.simulator slots with
    start := fun _ => do
      let ((commitment, published, kept), table) ← drafter.start.answeredBy Table.answer table
      pure (commitment, published, table, kept, []) }

end FlashProve.Compiler
