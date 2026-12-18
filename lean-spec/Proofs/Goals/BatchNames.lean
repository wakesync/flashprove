-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The types of theorems, for their proofs. -/
import Proofs.Earlier.BatchNames
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ENNReal Classical
namespace Statements

def Goal.soundByName : Prop :=
  ∀ (verifierDescription : ParsedVerifierDescription),
    let P := verifierDescription.iop
    let ε := soundnessErrorForMany
    ∃ (E : Commitment → Trace → Option P.Weights)
      (E' : Commitment → Trace → Option P.Safeguard),
      (verifierDescription.gameByName E E').Hard ε ∧
      P.SoundWithBits E E'

end Statements
