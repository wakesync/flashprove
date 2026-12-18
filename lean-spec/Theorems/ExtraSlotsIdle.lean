-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Running
import Statements.SlotsLater
import Proofs.Extra.SlotsIdle
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements

/-! **Delayed opening of slots needs no hash queries and has bounded activity.** Let $t \in \mathbb{N}$, and let the idle instances be those that aren't proving steps (`BatchInstruction`). Take a bound-enforcing batch prover for $t$ proving steps. Its slot-opening prover (`KeyedIOP.slotOpeningProver`) has the activity bound $t$ (`StatefulProver.WorksAtMost`). -/
theorem openingNeedsNoQueries {D : Type} (I : KeyedIOP D)
    (IsValid H bound secrets) (t : ℕ) :
    (I.slotOpeningProver IsValid H bound secrets t).WorksAtMost
      (Set.range (.inl ∘ .inl))ᶜ t := by
  with_reducible_and_instances exact @Proved.openingNeedsNoQueries D I IsValid H bound secrets t

end Statements
