-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/GlueDrawn.lean: a simulator that draws among copies of one simulator is that simulator. -/
import KL.Drawn
namespace KL
open VerifiableInference
theorem undrawn {I : Interface} {A B : Type} {n : ℕ} {simulator : ServiceSimulator I A B} {service leak limits e}
    (k : ZeroKnowledgeBy (drawnSimulator fun _ : Fin (n + 1) => simulator) service leak limits e) : ZeroKnowledgeBy simulator service leak limits e := fun run => by
  have := k run; dsimp only at this ⊢; rwa [drawn_ideal, PMF.bind_const] at this
end KL
