-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The types of theorems, for their proofs. -/
import Statements.Code.FlashProveInterpreter
import Statements.Operating
import Statements.Running
import Proofs.Earlier.Core
import Proofs.Earlier.HeldProofs
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements

def Goal.boundEnforcingProversAreComplete [KL.Final.Intake] : Prop :=
  ∀
    (pp : BatchProverParameters flashProveChecker flashProveTranslator),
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
            instructions

def Goal.boundEnforcingProversHide [KL.Final.Intake] : Prop :=
    let K := flashProveChecker
    let T := flashProveTranslator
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
      ((∀ i, (pp i).chosen.links = 0) → Hides (2 ^ 15) (1 / 2 ^ 146))

end Statements
