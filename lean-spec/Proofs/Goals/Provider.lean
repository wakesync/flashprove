-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The types of theorems, for their proofs. -/
import Statements.Code.Provider
import Proofs.Earlier.VerifierDescription
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Statements

def Goal.witnessesExist : Prop :=
  ∀ (verifierDescription : ParsedVerifierDescription)
    (proverDescription : ParsedProverDescription verifierDescription)
    (accepted : proverDescription.Passes),
    True ∧
      Nonempty verifierDescription.iop.Safeguard ∧
      (verifierDescription.FixNothing →
        Nonempty verifierDescription.iop.Weights) ∧
      (Nonempty verifierDescription.iop.Weights →
        ∃ proverSetup : ProverSetup verifierDescription,
          proverSetup.description = proverDescription)

end Statements
