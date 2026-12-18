-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalOnceCopies.lean: statement 6 under keys for batches and one-time files, on one copy and on renewed copies, for one setup and for rooms. After KL/FinalKeyedCopies. -/
import KL.FinalOnce
import KL.FinalOnceRooms
import KL.OnceCopies
noncomputable section
open FlashProve FlashProve.Compiler in
set_option maxHeartbeats 1000000 in
theorem KL.Troupe.adoptedOnCopyUnder {p I} [Big p] (C : Troupe p I) (N : Names C.Mode) (x : (C.named N).Secrets) (L) (first : (C.named N).Mode) (trees) (W W₀ : Spun.Witnesses C.S) (t) (blank blank' : (C.named N).Secrets) :
    let D (W : Spun.Witnesses C.S) := (C.named N).taking (W.named _) (C.taking W t C.verdict).best.tables C.verdict; let W' := W.adopt W₀ x
    ∀ m r, ((D W).dressed first blank (fun _ => True) trees).proveOnCopy ((D W).later L first blank (fun _ => True) trees) m (x, r) = ((D W').dressed first blank' (fun _ => True) trees).proveOnCopy ((D W').later L first blank' (fun _ => True) trees) m (x, r) := by
  have := (C.named N).adopted x L first trees (W.named _) (W₀.named _) t blank blank'
  erw [Spun.adopt_named] at this
  exact this.2.2.2
namespace KL.Final
open KL.Klv KL.Paths FlashProve FlashProve.Compiler VerifiableInference VerifiableInference.WithLinks CommitAndProve
open scoped ENNReal Classical
def noStamps : Stamps := fun _ => ⟨someTag, [], fun _ => [], default⟩
namespace Provider
variable {setup : Setup} (provider : Provider setup) (budget : LinkBudget) (step : Stamping Seal setup.Places)
abbrev nodeUnder (bytes : Seal) (tables : setup.kernel.Witnesses) :=
  (setup.kernel.under (setup.names bytes) bytes.batch.length).node provider.planned ((tables.named _).tagged _) (provider.plans.links setup.schedules.pair) (provider.somePlaces, someTag) budget
end Provider
namespace Rooms
variable {kinds : ℕ → Bool} {rooms : Rooms kinds} {staff : rooms.Staff} (seat : List Token × List Token → rooms.Places) (budget : LinkBudget) (step : Stamping rooms.Seal rooms.Places)
abbrev onceCopyVerifier (rooms : Rooms kinds) (commitment : Commitment) (x : (List Token × List Token) × ℕ) (proof : rooms.KeyedProof) := (rooms.onceVerify commitment x.1.1 x.1.2 proof).asExperimentStep.toCommitAndProve
section
variable {safeguard weights} (routine : Routine staff safeguard weights) (verifier : Commitment → (List Token × List Token) × ℕ → rooms.KeyedProof → OracleAlgorithm 256 Bool)
abbrev Routine.nodeUnder (bytes : rooms.Seal) := (routine.tagged.best.named (rooms.namesTagged bytes)).node staff.links staff.someTagged (weights, safeguard) (2 ^ 26) budget
abbrev Routine.onCopiesAtStep (made : step.Made) := Whole.Alone.argumentAnew (Ix := rooms.Weights) (Pf := rooms.KeyedProof) (routine.nodeUnder budget (step.bytes made))
  ((rooms.sealingUnder (step.bytes made)).stamped (rooms.indexingUnder (step.bytes made)) rooms.named ℕ (step.stamp made)) seat
  ((rooms.sealingUnder (step.bytes made)).finishingOnce (rooms.indexingUnder (step.bytes made)) (step.stamp made)) endRule (·, safeguard) verifier
def Routine.onCopiesBehind (ruled : RandomizedOracleAlgorithm step.Made) := WithLinks.argumentAfter ruled (routine.onCopiesAtStep seat budget step verifier) verifier
def Routine.onceOnCopies := routine.onCopiesBehind seat budget rooms.stamping rooms.onceCopyVerifier (rooms.stamping.run.underRule endRule)
end
def Staff.simulatorOnCopiesBehind (staff : rooms.Staff) (one : step.Made) : Simulator 256 Unit Commitment ((List Token × List Token) × ℕ) rooms.KeyedProof :=
  ((Whole.Alone.deskAnew (N := Unit) ℕ _ seat (rooms.sealing.readOff someTag)).also step.Made).simulator
    ((Sealing.stampedLinked (fun made => rooms.sealingUnder (step.bytes made)) (rooms.indexingUnder <| step.bytes ·) step.stamp rooms.named ℕ one).simulator
      (ServiceSimulator.after (I := turnsAt staff.tagged.Mode) step.run fun made => Cards.Rooms.simulatorUnder staff.tagged staff.links staff.someTagged staff.blank budget (rooms.namesTagged (step.bytes made)))) budget.links none (some ([true], [0]))
def Staff.onceSimulatorOnCopies (staff : rooms.Staff) := staff.simulatorOnCopiesBehind seat budget rooms.stamping noStamps
end Rooms
end KL.Final
