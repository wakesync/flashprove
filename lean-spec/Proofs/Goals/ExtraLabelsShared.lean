-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The types of theorems, for their proofs. -/
import Statements.Code.FlashProveInterpreter
import Statements.Code.LabelsApart
import Proofs.Earlier.Core
import Proofs.Earlier.Sites
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements

def Goal.separatorsCanAgree : Prop :=
    let Parameters := SeparatedParameters flashProveChecker flashProveTranslator
    ∃ A : Parameters → DeterministicAlgorithm DomainSeparators,
      (∀ pp, (A pp).toRandomized.QueryBound (2 ^ 12) ∧ ∀ hash,
        let made : Parameters := { pp with separators := (A pp).evaluate hash }
        made.separatorsPass.evaluate hash = true) ∧
      ∀ pp pp' : Parameters, (∃ hash, PassWithoutCollision hash pp pp' 0 0) →
      ∀ hash,
        let (x, x') := (pp.separators, pp'.separators)
        let (y, y') := ((A pp).evaluate hash, (A pp').evaluate hash)
        (x.label = x'.label → y.label = y'.label ∧
          (x.proofLabel = x'.proofLabel → y.proofLabel = y'.proofLabel)) ∧
        (x.label' = x'.label' → y.label' = y'.label' ∧
          (x.proofLabel' = x'.proofLabel' →
            y.proofLabel' = y'.proofLabel'))

end Statements
