-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The types of theorems, for their proofs. -/
import Statements.Code.FlashProvePartialInterpreter
import Statements.Code.PartialCounting
import Statements.Running
import Proofs.Earlier.Core
import Proofs.Earlier.HeldProofs
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements

def Goal.extendedBoundEnforcingProversAreCompleteAndHide [KL.Final.Intake] : Prop :=
    let Parameters := ExtendedParameters (K := flashProveChecker)
      flashProveTranslator flashProveExtendedProverCheck
    let X := flashProveExtendedTranslator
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
      ((∀ i, (pp i).chosen.links = 0) → Hides (2 ^ 15) (1 / 2 ^ 146))

end Statements
