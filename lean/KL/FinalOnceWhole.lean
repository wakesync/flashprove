-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalOnceWhole.lean: statement 6 for kept kits under keys for batches and one-time files, with fresh and with hashed coins. After KL/FinalKeyedWhole and KL/FinalKeyedSeeded. -/
import KL.OnceWhole
import KL.FinalOnceKits
import KL.FinalOnceSets
import KL.FinalKeyedSeeded
noncomputable section
namespace KL
open FlashProve FlashProve.Compiler VerifiableInference VerifiableInference.WithLinks CommitAndProve
open scoped ENNReal Classical
namespace Final.Beside
open Klv Bridge Cards Paths
variable {J : Beside}
section
variable (meant : ℕ → Fin (J.last + 1)) (seating : J.Seating) {X : Type} (ask : X → ClientRequest) (copy : X → ℕ) (join : ClientRequest → ℕ → X)
/-- The verifier takes proofs of kits with the function that the number names. -/
def onceVerifierAs (commitment : Commitment) (x : X) (proof : Sets.KeyedProof J.sets) :=
  (if Sets.Same J.sets proof.1 (meant (ask x).nonce) then Sets.onceVerify J.sets commitment (ask x).prompt (ask x).output proof else pure false).asExperimentStep.toCommitAndProve
/-- **The argument.** C makes the indexes of all one-time programs, commits, and makes the seals of the batches' indexes. P proves at the kit that the number names, and adds all openings. -/
def onceArgumentBy (team : ∀ weights, J.Team weights) := argumentBehind (J.making.asExperimentStep.underRule endRule) (stamped J.own) J.ownStamps seating ask copy (onceVerifierAs meant ask) team
def onceSimulatorFor (tables : J.Tables) (standIn : J.Secrets) := argumentSimulatorBehind J.making.asExperimentStep (stamped J.own) J.ownStamps tables seating ask copy join standIn
end
def oncePrivacyError [Lifetime] (J : Beside) (queries proofs : ℕ) : ℝ≥0∞ := if queries ≤ 2 ^ 64 ∧ ∀ kit, proofs ≤ (J.site kit).budget.batches then J.onceError else 1
def oncePrivacyErrorOnCopies [Lifetime] (J : Beside) (queries proofs : ℕ) : ℝ≥0∞ := if queries ≤ 2 ^ 64 ∧ proofs + J.links ≤ Lifetime.turns then J.onceError else 1
end Final.Beside
end KL
