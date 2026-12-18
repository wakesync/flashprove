-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.DescriptionBoxes
import Statements.Code.PartialCounting
import Statements.Running
import Proofs.Extra.CountFitted
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements

/-! **Bound-enforcing batch provers for extended parameters are complete on provable batches and zero knowledge.** All parameters are extended parameters (`ExtendedParameters`) for FlashProve's validity checker, extended prover check and translators. Keys are made by the indexer of the IOP (`HolographicProtocol.generateKeys`).

Take extended parameters, specified provers for a set of secrets and a provability condition (`ExtendedParameters.provers`), and any number $t$. Let $Z$ be their bound-enforcing batch prover for $t$ proving steps (`ExtendedParameters.boundEnforcingProver`).

- It has the query bounds $2^{66}$ and $2^{55}$ (`StatefulProver.QueryBound`).
- Take any hash function, the indexer's keys, and any possible execution of $Z$ under these keys (`StatefulProver.possibleRuns`). The instructions of this execution pass for its secrets and the chosen proof bound (`HolographicProtocol.InstructionsPass`).
There is a simulator for each choice of extended parameters, whose algorithm for a batch step doesn't depend on the batch number, such that the following holds. Any family of such bound-enforcing batch provers for $t$ proving steps has zero knowledge (`StatefulProver.ZeroKnowledge`) for any number of instructions and up to $2^{64}$ hash queries, with the following errors.

- For every bound $t$ on the proving steps (`StepCount`), the error is that with renewals (`renewalError`) plus $5 t^2 / 2^{183}$.
- For $t = 2^{15}$, if no chosen proof bound has a link proof, the error is $2^{-146}$. -/
theorem extendedBoundEnforcingProversAreCompleteAndHide :
    let Parameters := ExtendedParameters (K := validityChecker.core)
      translator.core validityChecker.extendedCheck
    let X := translator.extended
    (∀ pp : Parameters,
      ∀ secrets Provable, ∀ H ∈ pp.provers X secrets Provable, ∀ t,
      let Z := pp.boundEnforcingProver H secrets Provable t
      Z.QueryBound (2 ^ 66) (2 ^ 55) ∧
      ∀ hash, ∀ keys ∈ pp.iop.generateKeys.evaluate hash,
      ∀ own named published instructions,
        (published, instructions) ∈ Z.possibleRuns hash keys (own, named) →
        pp.iop.InstructionsPass pp.chosen own.val hash keys published
            instructions) ∧
    ∃ simulator : ∀ pp : Parameters, StatefulSimulator pp.iop.Keys
        Publication (BatchInstruction pp.iop)
        (Option (StepAnswer × Bytes)),
      (∀ pp state p name name', let S := (simulator pp).simulateProof state
        S (.inl (some (p, name))) = S (.inl (some (p, name')))) ∧
      ∀ (ι : Type) (pp : ι → Parameters) (H secrets Provable : ∀ _, _),
      (∀ i, H i ∈ (pp i).provers X (secrets i) (Provable i)) →
      let Hides (t : ℕ) (ε : ℝ≥0∞) := ∀ instructions,
          StatefulProver.ZeroKnowledge
        (pp · |>.iop.generateKeys)
        (fun i => (pp i).boundEnforcingProver (H i) (secrets i) (Provable i) t)
        (simulator <| pp ·) instructions fun n _ => if n ≤ 2 ^ 64 then ε else 1
      (∀ t : StepCount, Hides t (renewalError t + 5 * t ^ 2 / 2 ^ 183)) ∧
      ((∀ i, (pp i).chosen.links = 0) → Hides (2 ^ 15) (1 / 2 ^ 146)) := by
  with_reducible_and_instances exact @Proved.extendedBoundEnforcingProversAreCompleteAndHide _

end Statements
