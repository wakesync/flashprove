-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The types of theorems, for their proofs. -/
import Statements.Code.Fixed
import Statements.Code.FlashProveInterpreter
import Proofs.Earlier.Attacks
import Proofs.Earlier.Core
import Proofs.Earlier.Sites
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements

def Goal.proversHideUnderAnySeparators [KL.Final.Intake] : Prop :=
    let K := flashProveChecker
    let T := flashProveTranslator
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
        fun n k => zeroKnowledgeErrorAt n k + k * n / 2 ^ 230)

end Statements
