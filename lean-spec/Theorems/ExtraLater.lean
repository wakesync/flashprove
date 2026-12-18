-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.DescriptionBoxes
import Statements.Operating
import Statements.Running
import Proofs.Extra.LaterServe
import Proofs.Extra.LiftCounting
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements

/-! **Bound-enforcing batch provers are complete within the chosen proof bound, also for requests disclosed later.** Take parameters of a batch prover (`BatchProverParameters`) for FlashProve's validity checker and translator.

Take honest provers that the prover description specifies for a set of secrets, and any number $t$. Let $Z$ be their bound-enforcing batch prover for correctly scored requests and $t$ proving steps (`KeyedIOP.boundEnforcingProver`). It has the query bounds $2^{66}$ and $2^{55}$ (`StatefulProver.QueryBound`). At every hash function, the instructions of each possible execution of $Z$ under the indexer's keys (`HolographicProtocol.generateKeys`, `StatefulProver.possibleRuns`) pass for its secrets and the chosen proof bound (`HolographicProtocol.InstructionsPass`). -/
theorem boundEnforcingProversAreComplete
    (pp : BatchProverParameters validityChecker.core translator.core) :
    let s := pp.onTensors
    let I := pp.translated
    ∀ secrets, ∀ x ∈ I.provers pp.proverDescription secrets, ∀ t,
      let Z := I.boundEnforcingProver s.IsCorrectlyScored x.provers pp.chosen
          secrets t
      Z.QueryBound (2 ^ 66) (2 ^ 55) ∧
      ∀ hash, ∀ keys ∈ pp.iop.generateKeys.evaluate hash,
      ∀ own named published instructions,
        (published, instructions) ∈ Z.possibleRuns hash keys (own, named) →
        I.iop.InstructionsPass pp.chosen own.val hash keys published
            instructions := by
  with_reducible_and_instances exact @Proved.boundEnforcingProversAreComplete _ pp

/-! **Bound-enforcing batch provers are zero knowledge.** All parameters are for FlashProve's validity checker and translator. Keys are made by the indexer of the IOP (`HolographicProtocol.generateKeys`). There is a simulator for each value of the parameters of a batch prover (`BatchProverParameters`), whose algorithm for a batch step doesn't depend on the batch number, such that the following holds. Take any family of parameters, each with honest provers that the prover description specifies for a set of secrets. Their bound-enforcing batch provers (`KeyedIOP.boundEnforcingProver`) for correctly scored requests (`SpecOnTensors.IsCorrectlyScored`) and $t$ proving steps have zero knowledge (`StatefulProver.ZeroKnowledge`) for any number of instructions and up to $2^{64}$ hash queries, with the following errors.
For every bound $t$ on the proving steps (`StepCount`), the error is the error with renewals (`renewalError`) plus $5 t^2 / 2^{183}$.
For $t = 2^{15}$, if no chosen proof bound has a link proof, the error is $2^{-146}$. -/
theorem boundEnforcingProversHide :
    let K := validityChecker.core
    let T := translator.core
    ∃ simulator : ∀ pp : BatchProverParameters K T,
        StatefulSimulator pp.iop.Keys
        Publication (BatchInstruction pp.iop)
        (Option (StepAnswer × Bytes)),
      (∀ pp state p name name', let S := (simulator pp).simulateProof state
        S (.inl (some (p, name))) = S (.inl (some (p, name')))) ∧
      ∀ (ι : Type) (pp : ι → BatchProverParameters K T) (secrets x : ∀ _, _),
      (∀ i, x i ∈ (pp i).translated.provers
        (pp i).proverDescription (secrets i)) →
      let Hides (t : ℕ) (ε : ℝ≥0∞) := ∀ instructions,
          StatefulProver.ZeroKnowledge
        (pp · |>.iop.generateKeys)
        (fun i => (pp i).translated.boundEnforcingProver
            (pp i).onTensors.IsCorrectlyScored
          (x i).provers (pp i).chosen (secrets i) t)
        (simulator <| pp ·) instructions fun n _ => if n ≤ 2 ^ 64 then ε else 1
      (∀ t : StepCount, Hides t (renewalError t + 5 * t ^ 2 / 2 ^ 183)) ∧
      ((∀ i, (pp i).chosen.links = 0) → Hides (2 ^ 15) (1 / 2 ^ 146)) := by
  with_reducible_and_instances exact @Proved.boundEnforcingProversHide _

end Statements
