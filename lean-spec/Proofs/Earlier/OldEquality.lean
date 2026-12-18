-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.Equality
import Proofs.Earlier.Core
/-! Earlier definitions, which only proofs use. -/
set_option backward.isDefEq.respectTransparency.types true
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements
variable {K : ValidityChecker} {T : Translator K} {L : SameWeightsChecker K} {U : SameWeightsTranslator L}

/-! **Same-weights proofs for fixed separators.** This form, on the compiler for fixed separators, serves proofs alone. -/
def oldSameWeightsArgument (pp : SameWeightsParameters T U) :
    PreprocessingArgument sameWeightsRelation :=
  { (pp.translatedComparison.oldCompiled pp.compared pp.allSeparatorsPass :
      PreprocessingArgument sameWeightsRelation) with
    Serves _ r := r = emptyRequest }

def SameWeightsProverParameters.oldProviders (pp : SameWeightsProverParameters T U)
    (secrets : Set pp.translatedComparison.iop.Secrets) :
    Set (oldSameWeightsArgument pp.toSameWeightsParameters).Provider :=
  {provider | ∃ x ∈ pp.translatedComparison.provers pp.proverDescription
      secrets,
    provider = { pp.translatedComparison.oldProvider pp.compared
        pp.allSeparatorsPass
      x.1 x.2 secrets (IsModel := ⊤) (AreConstraints := ⊤)
      (IsValid := sameWeightsRelation.IsValid) with }}

end Statements
