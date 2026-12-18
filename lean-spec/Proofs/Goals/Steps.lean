-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The types of theorems, for their proofs. -/
import Statements.Code.Provider
import Proofs.Earlier.SoundWithBits
import Proofs.Earlier.Steps
import Proofs.Earlier.VerifierDescription
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ENNReal Classical
namespace Statements

def Goal.indexerKeysPass : Prop :=
  ∀ {models}
    (verifierDescription : ParsedVerifierDescription models),
    let P := verifierDescription.iop
    P.makeKeys.toRandomized.QueryBound (2 ^ 54) ∧ ∀ hash,
      let ((first, second), made) := P.makeKeys.evaluate hash
      (P.weights.keyPasses first).evaluate hash ∧
        (P.safeguard.keyPasses second).evaluate hash ∧ ∀ p,
          (P.index p).isSome ∧
            (P.keyPasses p (made p).key).evaluate hash

end Statements
