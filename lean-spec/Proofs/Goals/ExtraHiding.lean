-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The types of theorems, for their proofs. -/
import Statements.Code.FlashProveInterpreter
import Statements.LookingAlike
import Proofs.Earlier.Core
import Proofs.Earlier.Sites
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements

def Goal.proversAreIndistinguishable [KL.Final.Intake] : Prop :=
    (∀ (Parameters : Type)
      (Keys Published Instance Proof : Parameters → Type) index
      (Z Z' : ∀ pp, StatefulProver
        (Keys pp) (Published pp) (Instance pp) (Proof pp)) simulator N ζ,
      StatefulProver.ZeroKnowledge index Z simulator N ζ →
      StatefulProver.ZeroKnowledge index Z' simulator N ζ →
      StatefulProver.Indistinguishable index Z Z' N (2 * ζ · ·)) ∧
    ∀ (ι : Type) (pp : ι →
        BatchProverParameters flashProveChecker flashProveTranslator)
      (Z Z' : ∀ _, _),
      (∀ i, (∃ secrets, Z i ∈ (pp i).batchProvers secrets) ∧
        ∃ secrets, Z' i ∈ (pp i).batchProvers secrets) →
      let Alike (steps : ℕ) (ε : ℝ≥0∞) := StatefulProver.Indistinguishable
        (pp · |>.iop.generateKeys)
        Z Z' (fun _ => steps) fun n _ => 2 * if n ≤ 2 ^ 64 then ε else 1
      (∀ t : StepCount, Alike t (renewalError t + 5 * t ^ 2 / 2 ^ 183)) ∧
      ((∀ i, (pp i).chosen.links = 0) → Alike (2 ^ 15) (1 / 2 ^ 146))

end Statements
