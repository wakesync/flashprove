-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Face/ServiceBudget.lean: how many queries an honest service makes.
-/
import Face.SimulatorFacts

set_option autoImplicit false

namespace VerifiableInference

/-- On the states that it reaches, the service makes at most so many queries at the start, for a batch and for a part. -/
def Service.AsksAtMost {I : Interface} (service : Service I) (start batch part : ℕ) : Prop :=
  ∃ Reached : service.State → Prop, service.start.QueryBound start ∧ service.start.Always (Reached ·.2.2) ∧
    ∀ state, Reached state →
      (∀ mode requests, let step := service.batch state mode requests; step.QueryBound batch ∧ step.Always (Reached ·.2.2)) ∧
      ∀ index ask, let step := service.part state index ask; step.QueryBound part ∧ step.Always (Reached ·.2)

end VerifiableInference
