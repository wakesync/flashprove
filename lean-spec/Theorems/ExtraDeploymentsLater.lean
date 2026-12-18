-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.DescriptionBoxes
import Statements.ShowingLater
import Proofs.Extra.ShowDeployed
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements

/-! **Multi-protocol systems with delayed disclosure are zero knowledge.** There is a simulator for each multi-protocol system (`MultiProtocolSystem`) on FlashProve's checkers and translators, whose algorithm for a proving step doesn't depend on the batch number, such that the following holds.
Take any family of multi-protocol systems, each with specified provers for a set of secrets and provability conditions (`SystemTranslator`). Let each system have at most $J$ judge models and at most $N$ working copies, counting one for each batch prover and one for each link proof in its chosen proof bound. Let $t$ be a bound on the proving steps (`StepCount`).
Take the provers of these systems (`KeyedSystem.prover`) with delayed disclosure for $t$ proving steps (`StatefulProver.disclosingLater`), where proving steps and responses are divided as follows.

- A component step (`KeyedSystem.Step`) is divided as in `DisclosedStep.read`, and other proving steps have no disclosable items.
- In a step response, each client string with its opening is an item component.

With their indexers (`KeyedSystem.index`), these provers have zero knowledge (`StatefulProver.ZeroKnowledge`) for any number of instructions and up to $2^{64}$ hash queries, with error
$$(N + 1)\, t / 2^{154} + J t^2 / 2^{172}.$$
If no system of the family has a judge model, the error is $(N + 1)\, t / 2^{156}$. -/
theorem systemsDiscloseLater :
    let X := translator.systemTools
    let Systems := MultiProtocolSystem X validityChecker.compatibility
    ∃ simulator : ∀ z : Systems, StatefulSimulator
        (∀ i, (z.translated.iop i).Keys) Unit
        (z.translated.Step × ℕ ⊕ ℕ × ℕ × ProofRequest) _,
      (∀ z state step name name', let S := (simulator z).simulateProof state
        S (.inl (step, name)) = S (.inl (step, name'))) ∧
      ∀ (ι : Type) (z : ι → Systems) (H secrets Provable : ∀ _, _),
      (∀ a, H a ∈ translator.system.provers
        (z a) (secrets a) (Provable a)) →
      ∀ (N J : ℕ) (t : StepCount),
      (∀ a, ∑ i, (((z a).batchProver i).chosen.links + 1) ≤ N ∧
        (z a).judges ≤ J) →
      let Hides (ε : ℝ≥0∞) := ∀ instructions, StatefulProver.ZeroKnowledge
        (fun a => (z a).translated.index)
        (fun a => ((z a).translated.prover (H a) (secrets a)
            (Provable a)).disclosingLater
          (fun | .prove i step => (.prove i step.read.common, step.read.items)
               | step => (step, []))
          (fun (C, strings, own) => ((C, strings), own)) t)
        (simulator <| z ·) instructions fun n _ => if n ≤ 2 ^ 64 then ε else 1
      Hides ((N + 1) * t / 2 ^ 154 + J * t ^ 2 / 2 ^ 172) ∧
      ((∀ a, (z a).judges = 0) →
        Hides ((N + 1) * t / 2 ^ 156)) := by
  with_reducible_and_instances exact @Proved.systemsDiscloseLater

end Statements
