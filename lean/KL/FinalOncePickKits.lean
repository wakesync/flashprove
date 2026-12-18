-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalOncePickKits.lean: statement 6 for kits under keys for batches and one-time files, with first programs and the pick told. -/
import KL.FinalOnceWhole
import KL.FinalIndexFixed
noncomputable section
namespace KL.Final.Beside
open KL.Klv KL.Bridge KL.Cards KL.Paths FlashProve FlashProve.Compiler VerifiableInference VerifiableInference.WithLinks CommitAndProve
open scoped ENNReal Classical
variable {J : Beside}
/-- The prover picks by its secrets between the seat and the tried places. -/
def onceArgumentAsPicked (seating tried : J.Seating) (meant : ℕ → Fin (J.last + 1)) (team : ∀ weights, J.Team weights) (choice : J.Weights → ℕ → List Token × List Token → Prop) := let verifier := onceVerifierAs (meant <| · / 2) Prod.fst
  byIndex (I := J.Weights) (K := fun _ => Σ _ : J.Made, J.KeyedKeys) (Pf := Sets.KeyedProof J.sets) (fun w => moving (WithLinks.argumentAfter (J.making.asExperimentStep.underRule endRule)
    (Routines.argumentAt (J := J.runBy (team w).others) (stamped J.own) J.ownStamps (either seating tried) Prod.fst Prod.snd verifier (team w).routines (team w).safeguards) verifier)
    fun _ x => (Routines.ran (J := J.runBy (team w).others) meant tried (team w).routines (choice w) x.1, x.2)) verifier
end KL.Final.Beside
