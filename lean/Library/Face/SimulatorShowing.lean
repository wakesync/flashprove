-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Face/SimulatorShowing.lean: a simulator of whose published files only a part is shown. No protocol is named.
-/
import Face.Service

set_option autoImplicit false
noncomputable section

namespace VerifiableInference

/-- The same simulator, of whose published files only a part is shown (as Service.showing). -/
def ServiceSimulator.showing {I : Interface} {AtBatch AtPart Posted : Type} (simulator : ServiceSimulator I AtBatch AtPart)
    (posted : I.Published → Posted) : ServiceSimulator { I with Published := Posted } AtBatch AtPart :=
  { simulator with start := fun count => (simulator.start count).map fun started => (started.1, posted started.2.1, started.2.2) }

end VerifiableInference
