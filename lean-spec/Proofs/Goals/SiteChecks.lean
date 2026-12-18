-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The types of theorems, for their proofs. -/
import Proofs.Earlier.Catalogs
import Proofs.Earlier.Executable
import Proofs.Earlier.FinalStatements
import Proofs.Earlier.PublicSites
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ENNReal Classical
namespace Statements

def Goal.coServiceSecretsExist : Prop :=
  ∀ (J : CoServices)
    (weights : ∀ i, Nonempty (J.iop i).Weights)
    (witnesses : ∀ c i s, (J.tables c i).AreWitnesses
      (J.member i).proverDescription.contents s
      ((J.member i).proverDescription.Fits s))
    (oneLabel : ∀ i, ∃ K : Catalog, K.HasOneLabel ∧
      ∀ j, J.commitmentOf j false = J.commitmentOf i false →
        (J.member j).verifierDescription ∈ Set.range K.member)
    (equal : ∀ i j, J.commitmentOf i true = J.commitmentOf j true →
      J.commitmentOf i false = J.commitmentOf j false ∧
      J.member i = J.member j ∧ ∀ c, J.tables c i ≍ J.tables c j),
    (∀ i own, ∃ secrets : J.Secrets, secrets.own i = own) ∧
      ∃ secrets : J.Secrets, secrets.Quiet

def Goal.setupsAreCoServices [KL.Final.Intake] : Prop :=
  ∀ (verifierDescription : ParsedVerifierDescription)
    (read : ∀ i, ∃ raw : RawVerifierDescription,
      raw.ReadAs (verifierDescription.variant i))
    (weights : Nonempty verifierDescription.iop.Weights)
    (proverDescription : ParsedProverDescription verifierDescription)
    (passes : proverDescription.Passes) (bound : ChosenProofBound)
    (renews : AllowsLinks (verifierDescription.contents 0).schedules
      (proverDescription 0) bound.links bound.batches),
    ∃ S : CoService, S.verifierDescription = verifierDescription ∧
      S.proverDescription.contents ≍ proverDescription ∧
      S.bound = bound ∧
      ∀ i, S.proverDescription.isPartial i = false

end Statements
