-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.Core
import Proofs.Earlier.Checkers
import Proofs.Earlier.Compiled
import Proofs.Earlier.PickedDescriptions
/-! Earlier definitions, which only proofs use. -/
set_option backward.isDefEq.respectTransparency.types true
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements
variable {K : ValidityChecker} {T : Translator K} {D : Type}

/-! **FlashProve.** For a validity checker and a translator, _FlashProve_ is the family of the compiled IOPs of all separated parameters (`KeyedIOP.oldCompiled`). Its indexer refuses unless the domain separators pass. -/
def oldArgument (pp : SeparatedParameters K T) :
    PreprocessingArgument tensorRelation :=
  pp.translated.oldCompiled pp.onTensors pp.separatorsPass

/-! **Specified providers.** For a set of secrets, these are the providers (`KeyedIOP.oldProvider`) of the honest provers that the prover description specifies (`KeyedIOP`). -/
def SeparatedProverParameters.providers (pp : SeparatedProverParameters K T)
    (secrets : Set pp.iop.Secrets) :
    Set (oldArgument pp.toSeparatedParameters).Provider :=
  {provider | ∃ x ∈ pp.translated.provers pp.proverDescription secrets,
    provider = pp.translated.oldProvider _ _ x.1 x.2 secrets}

/-! **Extractors for FlashProve.** One for the model and one for the constraints give extractors for FlashProve, which read the digest in a commitment. -/
def TensorExtractor.compiled (E E' : TensorExtractor) (T : Translator K)
    (pp : SeparatedParameters K T) : (oldArgument pp).Extractor :=
  ⟨(E ·.1), (E' ·.1)⟩

end Statements
