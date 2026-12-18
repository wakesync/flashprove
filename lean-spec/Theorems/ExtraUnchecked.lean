-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.DescriptionBoxes
import Proofs.Extra.Unchecked
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements

/-! **Zero knowledge under any domain separators.** All parameters are for FlashProve's validity checker and translator.

For all separated parameters (`SeparatedParameters`), the indexer of the IOP (`HolographicProtocol.generateKeys`) makes at most $2^{54}$ hash queries.
There is a simulator for each value of the separated parameters for a prover (`SeparatedProverParameters`), such that the following holds. In FlashProve on tensors (`SeparatedParameters.argument`), any family of specified providers (`SeparatedParameters.providers`) has zero knowledge (`StatefulProver.ZeroKnowledge`, `PreprocessingArgument.Provider.stateful`). The number of proofs and the error are those of `flashProveHides`. -/
theorem proversHideUnderAnySeparators :
    let K := validityChecker.core
    let T := translator.core
    (∀ pp : SeparatedParameters K T,
      pp.iop.generateKeys.toRandomized.QueryBound (2 ^ 54)) ∧
    (let A (pp : SeparatedProverParameters K T) :=
      pp.toSeparatedParameters.argument
    ∃ simulator : ∀ pp, StatefulSimulator (A pp).Keys (A pp).Published
        ((A pp).KeyName × ProofRequest) (A pp).Proof,
      ∀ (ι : Type) (pp : ι → SeparatedProverParameters K T)
        (provider : ∀ i, (A (pp i)).Provider),
      (∀ i, ∃ secrets, provider i ∈ (pp i).toSeparatedParameters.providers
        (pp i).proverDescription secrets) →
      StatefulProver.ZeroKnowledge (fun i => (A (pp i)).index)
        (provider · |>.stateful) (simulator <| pp ·)
        (fun i => min (pp i).bound.batches (2 ^ 15))
        fun n k => zeroKnowledgeErrorAt n k + k * n / 2 ^ 230) := by
  with_reducible_and_instances exact @Proved.proversHideUnderAnySeparators _

end Statements
