-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.DescriptionBoxes
import Proofs.Extra.DeployExists
set_option autoImplicit false
noncomputable section
namespace Statements

/-! **Protocol descriptions that pass the checks form a multi-protocol system.** Take a sharing map, extended parameters for each batch prover, parameters for each judge model, and the same-weights description and the prover description of each same-weights proof. Let them pass the checks that a multi-protocol system requires and meet its condition on restricted length variants (`MultiProtocolSystem`), on FlashProve's checkers and translators. Then they form such a system, in which batch provers and same-weights proofs have their published separators. -/
theorem passingDescriptionsFormASystem :
    let X := translator.systemTools
    ∀ (w : SharingMap)
      (batchProver : _ → ExtendedParameters X.models X.extended)
      (judge : _ → BatchProverParameters X.J X.judges)
      (comparison : _ → Descriptions X.L.Description X.L.ProverDescription)
      (uniform : Bool),
    (∀ e, let pp := batchProver (w.batchProverOf e)
      (X.L.check pp.description (comparison e).verifier).isSome ∧
      (X.L.checkProver pp.description pp.proverDescription
        (comparison e).verifier (comparison e).prover).isSome) →
    uniform ∈ validityChecker.compatibility w
      (fun i => ((batchProver i).description,
        (batchProver i).proverDescription, (batchProver i).chosen))
      (fun j => ((judge j).description, (judge j).proverDescription,
        (judge j).chosen))
      comparison →
    (¬ uniform → ∀ i c, ¬ (batchProver i).isRestricted c) →
    ∃ z : MultiProtocolSystem X validityChecker.compatibility,
      z.toSharingMap = w ∧ z.uniform = uniform ∧
      z.batchProver ≍ (fun i => { batchProver i with
        separators := X.K.publishedSeparators (batchProver i).description } :
          _ → ExtendedParameters X.models X.extended) ∧
      z.judge ≍ judge ∧ z.comparison ≍ comparison ∧
      z.separators ≍ fun e =>
        X.L.publishedSeparators (comparison e).verifier := by
  with_reducible_and_instances exact @Proved.passingDescriptionsFormASystem

end Statements
