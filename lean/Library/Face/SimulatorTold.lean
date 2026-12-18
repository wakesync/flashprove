-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Face/SimulatorTold.lean: a simulator that reads what it is told through two functions. A definition.
-/
import Face.Service

set_option autoImplicit false

namespace VerifiableInference
variable {I : Interface} {AtBatch AtPart AtBatch' AtPart' : Type}

/-- What is told at a batch and at a part passes a function first; at a batch it may depend on the mode. -/
def ServiceSimulator.toldThrough (simulator : ServiceSimulator I AtBatch AtPart) (now : I.Mode → AtBatch' → AtBatch) (later : AtPart' → AtPart) : ServiceSimulator I AtBatch' AtPart' :=
  { simulator with
    batch := fun state mode requests told => simulator.batch state mode requests (now mode told)
    part := fun state index ask told => simulator.part state index ask (later told) }

end VerifiableInference
