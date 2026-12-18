-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.Batches
import Statements.Fixed
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements
variable {K : ValidityChecker} {T : Translator K}

/-! **FlashProve on tensors.** _FlashProve on tensors_ is the compiled IOP (`KeyedIOP.compiled`) of separated parameters for the relation on tensors (`tensorRelation`). Its indexer uses their domain separators without a check. -/
def SeparatedParameters.argument (pp : SeparatedParameters K T) :
    PreprocessingArgument tensorRelation :=
  (T.translate pp.description).compiled ⟨id, id, id⟩ pp.onTensors
    (pure (some pp.separators))

/-! **Specified providers on tensors.** For a prover description and a set of secrets, these are the providers (`KeyedIOP.provider`) of the honest provers that the prover description specifies (`KeyedIOP`). -/
def SeparatedParameters.providers (pp : SeparatedParameters K T)
    (data : K.ProverDescription) (secrets : Set pp.iop.Secrets) :
    Set pp.argument.Provider :=
  let I := T.translate pp.description
  {provider | ∃ x ∈ I.provers data secrets,
    provider = I.provider _ _ _ x.provers x.join secrets}

end Statements
