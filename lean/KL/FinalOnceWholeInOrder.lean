-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalOnceWholeInOrder.lean: statement 6 for rooms and for several sets under all keys, where the prover tries a first program, drops the proof if its tables miss the rules, and then proves by the total one.
Privacy is that with the pick told (KL/FinalToldPick). The try doesn't count against the copy, and its time isn't in the view. -/
import KL.FinalOnceCopies
import KL.FinalOncePickKits
import KL.FinalOnceInOrder
noncomputable section
namespace VerifiableInference.WithLinks
open CommitAndProve
variable {Ix X PP IVK ISK Pf : Type} {R : IndexedRelation Ix X Unit PP}
/-- The prover proves one instance in full, tests whether to keep the proof, and else proves another. -/
def tryingFirst (A : Argument 256 Ix X Unit IVK ISK Pf) (first total : X → X) (test : X → DeterministicOracleAlgorithm Bool) : Argument 256 Ix X Unit IVK ISK Pf :=
  { A with P key x w := (A.P key (first x) w).bind fun π => (test x).asExperimentStep.toCommitAndProve.bind fun keep => if keep then .pure π else A.P key (total x) w }
theorem tryingFirst_run {A : Argument 256 Ix X Unit IVK ISK Pf} {first total test h key x w} : ((tryingFirst A first total test).P key x w).run h = (A.P key (if (test x).evaluate h then first x else total x) w).run h := by
  simp only [tryingFirst, CommitAndProve.run_bind, RandomizedOracleAlgorithm.run_toCommitAndProve, DeterministicOracleAlgorithm.run_asExperimentStep, PMF.pure_bind]
  split; exacts [PMF.bind_pure _, PMF.bind_const ..]
end VerifiableInference.WithLinks
namespace KL.Final
open KL.Klv KL.Paths FlashProve FlashProve.Compiler VerifiableInference VerifiableInference.WithLinks CommitAndProve
open scoped ENNReal Classical
namespace Rooms
variable {kinds : ℕ → Bool} {rooms : Rooms kinds} {staff : rooms.Staff}
namespace Routine
variable {safeguard weights} (routine : Routine staff safeguard weights)
/-- The places take the text, and at this string the routine's own tables meet the rules of their program. -/
def TakesAt (string : List Bytes) (places : rooms.Places) (text : List Token × List Token) : Prop := let C := routine.troupe; let x : C.Secrets := (weights, safeguard); let asked : List ClientRequest := [⟨0, text.1, text.2⟩]
  ((rooms.setup places.1).WellFormed text.1 text.2 ∧ (rooms.setup places.1).Admitted places.2 asked) ∧ (C.crew string x).Met (C.W.load string x) places asked
/-- Whether this holds doesn't depend on the string. -/
def EvenAt (places : rooms.Places) : Prop := ∀ text string other, routine.TakesAt string places text → routine.TakesAt other places text
/-- The prover's own test, at the string that the hash function gives. -/
def testAt (places : rooms.Places) (text : List Token × List Token) : DeterministicOracleAlgorithm Bool :=
  DeterministicOracleAlgorithm.underRule endRule ((drawString (rooms.setup 0).kernel.index.pieces).bind fun string => .done (routine.TakesAt string places text))
end Routine
/-- **Not empty**: at some secrets a routine takes, in all rooms and at all strings, each text that has places there. -/
theorem someRoutineTakes (staff : rooms.Staff) : ∃ weights safeguard, ∃ routine : Routine staff safeguard weights, ∀ places, routine.EvenAt places ∧ ∀ text : List Token × List Token, (rooms.setup places.1).WellFormed text.1 text.2 →
    (rooms.setup places.1).Admitted places.2 [⟨0, text.1, text.2⟩] → ∀ string, routine.TakesAt string places text := by
  obtain ⟨x, all⟩ := Proof.somewhere staff
  exact ⟨_, _, ⟨staff.tables, (staff.meets.at x).less nofun, staff.troupe.best.tables⟩, fun _ => ⟨fun _ _ s k => ⟨k.1, (all _ _ k.1.2).met s⟩, fun _ a b s => ⟨⟨a, b⟩, (all _ _ b).met s⟩⟩⟩
end Rooms
end KL.Final
