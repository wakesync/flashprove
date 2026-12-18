-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The types of theorems, for their proofs. -/
import Statements.Code.Batches
import Statements.Running
import Statements.SlotsLater
import Proofs.Earlier.Core
import Proofs.Earlier.HeldProofs
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements

def Goal.openingNeedsNoQueries : Prop :=
  ∀ {D : Type} (I : KeyedIOP D)
    (IsValid H bound secrets) (t : ℕ),
    (I.slotOpeningProver IsValid H bound secrets t).WorksAtMost
      (Set.range (.inl ∘ .inl))ᶜ t

end Statements
