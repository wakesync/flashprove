-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The types of theorems, for their proofs. -/
import Proofs.Earlier.LongExactRequests
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ENNReal Classical
namespace Statements

def Goal.longBf16WitnessesExist : Prop :=
  ∀
    (verifierDescription : ParsedVerifierDescription)
    (proverDescription : ParsedProverDescription verifierDescription)
    (isPartial : Fin (verifierDescription.last + 1) → Bool)
    (accepted :
      verifierDescription.rooms.Planned proverDescription isPartial)
    (weights :
      Nonempty verifierDescription.iop.Weights ∨
        verifierDescription.FixNothing),
    let S := (verifierDescription.contents 0).schedules
    AllowsLinks S (proverDescription 0) 0 (2 ^ 13) ∧
    ∃ partialDescription : PartialProverDescription verifierDescription,
      partialDescription.contents = proverDescription ∧
      partialDescription.isPartial = isPartial ∧
      (∃ secrets : verifierDescription.iop.Secrets, ∀ g p texts,
        verifierDescription.iop.Admitted p (withoutScores texts) →
          partialDescription.Fits (secrets.1, g) p texts) ∧
      ∃ T : Tables verifierDescription,
        ∀ s, T.AreWitnesses proverDescription s
          (partialDescription.Fits s)

end Statements
