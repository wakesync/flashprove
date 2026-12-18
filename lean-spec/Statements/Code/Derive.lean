-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Parts are from Alessandro Chiesa, Giacomo Fenzi and Guy Weissenberg (CREDITS.md).
import Statements.Code.Fixing
import Statements.Derive
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements
variable {K : ValidityChecker}

/-! **FlashProve.** For a translator, _FlashProve_ is the family of the compiled IOPs of all public parameters (`KeyedIOP.compiled`), for the served part of the model class (`Spec.served`) in the relation of model classes. Tensors are read for the resolved class definition (`TensorReaders`), and the indexer makes the domain separators (`Translator`). For whole model classes with a judge model, see `judgedArgument`. -/
def flashProveArgument (T : Translator K) (pp : PublicParameters K) :
    PreprocessingArgument specRelation :=
  let text := pp.spec.resolvedText
  (T.translate pp.description).compiled
    { model := T.read.model text
      constraints G := { set := T.read.constraints text G, judges := [] }
      request := encode text }
    pp.spec.served
    (some <$> T.separators pp.description)

/-! **Specified providers.** For a set of secrets, these are the providers (`KeyedIOP.provider`) of the honest provers that the prover description specifies (`KeyedIOP`). -/
def ProverParameters.providers (pp : ProverParameters K) (T : Translator K)
    (secrets : Set (T.translate pp.description).iop.Secrets) :
    Set (flashProveArgument T pp.toPublicParameters).Provider :=
  let I := T.translate pp.description
  {provider | ∃ x ∈ I.provers pp.proverDescription secrets,
    provider = I.provider _ _ _ x.provers x.join secrets}

/-! **Extractors for FlashProve.** Two tensor extractors (`TensorExtractor`) define extractors for FlashProve. These extract tensors from the digest in a commitment, and read a model or constraints off the tensors. -/
def _root_.Statements.TensorExtractor.reading (E E' : TensorExtractor)
    (T : Translator K) (pp : PublicParameters K) :
    (flashProveArgument T pp).Extractor :=
  let text := pp.spec.resolvedText
  ⟨fun (C, _) Q => (E C Q).map (T.read.model text),
    fun (C, _) Q => (E' C Q).map fun G =>
      { set := T.read.constraints text G, judges := [] }⟩

/-! **Protocol generators.** A _protocol generator_ consists of any two functions. One maps a committed part of a model class and commitment parameters to commit-proof data (`ValidityChecker`). The other maps a model class and protocol parameters to a verifier description and a prover description, or to nothing. -/
structure Generator (K : ValidityChecker) where
  commitPart : SecretKind → Spec → KL.Dsl.Value → K.CommitPart
  descriptions : Spec → ProtocolParameters →
    Option (K.VerifierDescription × K.ProverDescription)

/-! **Derivation.** Given a model class and protocol parameters, the protocol generator's two descriptions define the _derived parameters_ if all of the following holds. Otherwise the inputs are refused.

- The descriptions pass the verifier-description check, the prover-description check and the key-coverage check.
- For each secret, the verifier description has the protocol generator's commit-proof data.
- The number of proofs in the protocol parameters is at most the number of batches in the proof bound, and at most $2^{15}$. -/
def Generator.derive (G : Generator K) (s : Spec) (par : ProtocolParameters) :
    Option (ProverParameters K) := do
  let (d, d') ← G.descriptions s par
  if passes : K.checkVerifierDescription s par d ∧
      (K.checkProverDescription d d').isSome then
    let bound := Option.get _ passes.right
    guard (K.coversKeys s par d ∧
      par.proofs ≤ min bound.batches (2 ^ 15) ∧ ∀ kind,
      K.commitPart d kind = G.commitPart kind (s.part kind) par.commitment)
    pure { spec := s, parameters := par, description := d
           passes := passes.left
           proverDescription := d', bound
           proverPasses := (Option.some_get _).symm }
  else none

/-! **Accepted generator inputs.** These are the pairs of a model class and protocol parameters that aren't refused. -/
structure Generator.Accepted (G : Generator K) where
  spec : Spec
  parameters : ProtocolParameters
  derives : (G.derive spec parameters).isSome

/-! **The parameters of accepted generator inputs.** They are the derived parameters. -/
abbrev Generator.Accepted.derived {G : Generator K} (inputs : G.Accepted) :
    ProverParameters K :=
  Option.get _ inputs.derives

end Statements
