-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Written by a script: the types of the theorems of Theorems/Surface/EnforcingRestricted.lean. -/
import Statements.Surface.Code.JointBoxes
import Statements.Surface.Enforcing

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements.Surface

def New.restrictedBoundEnforcingProversAreZeroKnowledge : Prop :=
  ∀ (files : AuxiliaryFiles) (name : ProtocolName),
    name.IsRestricted →
    let P := publishedProtocols files name
    ∀ bound, name.claim.bound.Covers bound →
    ∃ simulator : StatefulSimulator _ _ (BatchInstruction P.iop) _,
      (∀ state p number number', let S := simulator.simulateProof state
        S (.inl (some (p, number))) = S (.inl (some (p, number')))) ∧
      ∀ H ∈ (restrictedProvers files name).provers,
      let Y := P.iop.boundEnforcingProver P.IsCorrectlyScored H.toProvers bound
      let AllProvable : P.iop.Secrets × (ℕ → List ProofRequest) →
          List (BatchInstruction P.iop) → BatchInstruction P.iop → Unit → Prop
        | (x, batches), earlier, instruction, _ => ∀ p number,
          Sum.inl (some (p, number)) ∈ instruction :: earlier →
          H.Provable x p (batches number)
      let Z steps := (Y steps).restrictedTo AllProvable
      (∀ steps, (Z steps).QueryBound (2 ^ 66) (2 ^ 55) ∧
        ∀ hash, let keys := P.iop.generateKeys.evaluate hash
        ∀ x batches published instructions, (published, instructions) ∈
            (Z steps).possibleRuns hash keys (x, batches) →
          P.iop.InstructionsPass bound x hash keys published instructions) ∧
      let Hidden steps error := (Z steps).IsZeroKnowledge
        P.iop.generateKeys simulator (errorUpTo ⊤ error)
      HoldsWithBatchErrors Hidden bound.links

end Statements.Surface
