-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Face/Numbering.lean: services whose views are near.
-/
import Face.Service

set_option autoImplicit false
noncomputable section

namespace VerifiableInference

/-- In every run the views of the two services are within the distance. -/
def NearViews {I : Interface} (first second : Service I) (limits : Limits I.Mode) (distance : ENNReal) : Prop :=
  ∀ run : Run I limits, statisticalDistance (Prob (first.world.experiment run.scheduler run.adversary run.batchCount))
    (Prob (second.world.experiment run.scheduler run.adversary run.batchCount)) ≤ distance

end VerifiableInference
