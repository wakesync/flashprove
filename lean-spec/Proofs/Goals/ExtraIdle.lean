-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The types of theorems, for their proofs. -/
import Statements.Code.Fixed
import Statements.Code.JudgeRelation
import Statements.Code.LabelsApart
import Statements.Code.LateStarts
import Statements.Code.PartialCounting
import Statements.Code.Represented
import Statements.Code.Slots
import Statements.FamilyExtended
import Statements.Running
import Statements.ShowingLater
import Proofs.Earlier.Attacks
import Proofs.Earlier.Core
import Proofs.Earlier.HeldProofs
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements

def Goal.disclosingNeedsNoQueries : Prop :=
  ∀ (t : ℕ),
    (∀ D (I : KeyedIOP D) IsValid H bound secrets,
      (I.boundEnforcingProver IsValid H bound secrets t).WorksAtMost
        (.range .inr) t) ∧
    (∀ K (T : Translator K) check (pp : ExtendedParameters T check)
        H secrets Provable,
      (pp.boundEnforcingProver H secrets Provable t).WorksAtMost (.range .inr)
          t) ∧
    (∀ {Keys Published X Proof Common Item Common' Own : Type}
      (Z : StatefulProver Keys Published X Proof)
      (read : X → Divided Common Item) (split : Proof → Divided Common' Own),
      (Z.disclosingLater read split t).WorksAtMost (.range .inr) t) ∧
    ∀ {Keys Published X Proof : Type} {m : ℕ}
      (Z : Fin (m + 1) → StatefulProver Keys Published X Proof) idle,
      (∀ i, (Z i).WorksAtMost idle t) →
        (StatefulProver.mixed Z).WorksAtMost idle t

end Statements
