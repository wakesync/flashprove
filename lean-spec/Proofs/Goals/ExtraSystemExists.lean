-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The types of theorems, for their proofs. -/
import Statements.Code.FlashProveDeploymentCheck
import Proofs.Earlier.Core
import Proofs.Earlier.Judges
import Proofs.Earlier.PickedMasters
import Proofs.Earlier.Sites
set_option autoImplicit false
noncomputable section
namespace Statements

def Goal.passingDescriptionsFormASystem : Prop :=
    let X := @SystemTools.mk flashProveChecker judgeModelChecker
      flashProveTranslator flashProveExtendedProverCheck judgeModelTranslator
      flashProveSameWeightsChecker flashProveSameWeightsTranslator
    ∀ (w : SharingMap)
      (batchProver : _ → ExtendedParameters X.models X.extended)
      (judge : _ → BatchProverParameters X.J X.judges)
      (comparison : _ → Descriptions X.L.Description X.L.ProverDescription)
      (uniform : Bool),
    (∀ e, let pp := batchProver (w.batchProverOf e)
      (X.L.check pp.description (comparison e).verifier).isSome ∧
      (X.L.checkProver pp.description pp.proverDescription
        (comparison e).verifier (comparison e).prover).isSome) →
    uniform ∈ flashProveCompatibilityCheck w
      (fun i => ((batchProver i).description,
        (batchProver i).proverDescription, (batchProver i).chosen))
      (fun j => ((judge j).description, (judge j).proverDescription,
        (judge j).chosen))
      comparison →
    (¬ uniform → ∀ i c, ¬ (batchProver i).isRestricted c) →
    ∃ z : MultiProtocolSystem X flashProveCompatibilityCheck,
      z.toSharingMap = w ∧ z.uniform = uniform ∧
      z.batchProver ≍ (fun i => { batchProver i with
        separators := X.K.publishedSeparators (batchProver i).description } :
          _ → ExtendedParameters X.models X.extended) ∧
      z.judge ≍ judge ∧ z.comparison ≍ comparison ∧
      z.separators ≍ fun e =>
        X.L.publishedSeparators (comparison e).verifier

end Statements
