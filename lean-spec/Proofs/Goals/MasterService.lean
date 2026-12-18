-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The types of theorems, for their proofs. -/
import Proofs.Earlier.MasterService
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ENNReal Classical
namespace Statements

def Goal.masterMatricesExist : Prop :=
  ∀ {verifierDescription : ParsedVerifierDescription}
    {proverDescription : KL.Klv.Scrolls}
    (E : SameWeightsProverDescription verifierDescription
      proverDescription),
    let J := E.sameWeights.joint.schedules
    (∀ weights, ∃ matrix : E.sameWeights.reference.Secret,
      E.sameWeights.Matches weights (arrayOf matrix)) ∧
    (∀ weights (matrix : E.sameWeights.reference.Secret),
      E.sameWeights.Matches weights (arrayOf matrix) →
      MasterComparison.Agrees (some E.sameWeights) (arrayOf weights.1) matrix) ∧
    0 < batchesPerCopy J E.joint ∧
    ∀ i, let T := (verifierDescription.contents i).schedules
      E.sameWeights.contents.beside T false E.text →
      ¬ J.describe <+: T.describe ∧ ¬ T.describe <+: J.describe

end Statements
