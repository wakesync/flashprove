-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalJudgeParts.lean: what a judge's frames and its batch's program name of its text. -/
import KL.FinalJudge
import KL.CardsToldAll
namespace KL.Final.Judge
open KL.Klv KL.Bridge KL.Ends
attribute [local irreducible] Dsl.modelText Says.Last Says.digest
variable (judge : Judge)
/-- What the frames hash: the block with the Judge, and the model block. -/
def part : String := Says.Judging.part judge.statement
def modelPart : String := Dsl.modelText judge.statement
theorem Proof.named : judge.settings.Named judge.schedules judge.layout judge.statement := (of_decide_eq_true (Says.Judging.parts judge.accepted).2.1).1
theorem Proof.naming : let T := judge.schedules
    (∀ x ∈ some judge.part, Says.Last T.guard.frame x) ∧ T.states = (some judge.statement).elim [] (Says.digest ·.toUTF8.toList) ∧ ∀ x ∈ some judge.modelPart, Says.Last (Says.modelFrame T judge.layout) x :=
  have k := Proof.named judge; ⟨fun _ m => Option.some.inj m ▸ k.2.1.2, k.2.1.1, fun _ m => Option.some.inj m ▸ k.2.2.1⟩
/-- One block means one name, one longest input, equal lengths of prompt and question, one word and one start token. -/
theorem partFixesTheSettings {judge other : Judge} (same : judge.part = other.part) : judge.settings = other.settings := congrArg (fun x => (Says.Judging.found x).elim _ Says.Judging.of) same
/-- **The frames fix model block and block, and the batch's program the whole text**, short of a collision. -/
theorem frameFixesTheStatement (judge other : Judge) : let Apart (one another : String) := Says.digest one.toUTF8.toList = Says.digest another.toUTF8.toList → one = another
    (Says.modelFrame judge.schedules judge.layout = Says.modelFrame other.schedules other.layout → Apart judge.modelPart other.modelPart → judge.modelPart = other.modelPart) ∧
    (judge.schedules.guard.frame = other.schedules.guard.frame → Apart judge.part other.part → judge.part = other.part ∧ judge.settings = other.settings) ∧
    (judge.schedules.states = other.schedules.states → Apart judge.statement other.statement → judge.statement = other.statement) :=
  have a := Proof.named judge; have b := Proof.named other
  ⟨fun same apart => apart (a.2.2.1.digest (same ▸ b.2.2.1)), fun same apart => have e := apart (a.2.1.2.digest (same ▸ b.2.1.2)); ⟨e, partFixesTheSettings e⟩, fun same apart => apart (a.2.1.1.symm.trans (same.trans b.2.1.1))⟩
end KL.Final.Judge
