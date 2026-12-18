-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/PathsSchemeKeysSame.lean: the ties of the single theorem for any keys: relation, requests, rules, provider and simulator. -/
import KL.PathsSchemeKeysMet
import KL.FinalAnyKeysKeyedServe
import KL.KeyedAnyRules
noncomputable section
namespace KL.Keyed.Late.Any
open KL.Klv hiding turns
open KL.Final FlashProve FlashProve.Compiler VerifiableInference
open Keyed.Any (PublicParameters)
open Keyed.Top (ReadAs OverTheSpec)
open scoped Classical
theorem Proof.routine_isSomeRule {Name} {keys : Final.Keys Name} {staff : keys.Staff} {weights safeguard} (routine : Keys.Routine staff safeguard weights) :
    ∃ routines : Keyed.Any.Routines staff, routines.routine weights safeguard = routine := by
  let model := routine.tables.model; let W := staff.tables
  have zero {V : (keys.setup keys.base).kernel.Witnesses} {s} (k : (keys.setup keys.base).kernel.Owes (staff.planned keys.base) V (weights, s)) : V.model.branch weights = 0 := Nat.lt_one_iff.1 (k.1.1.trans_eq (Keys.Proof.oneBranch staff))
  have k (w s) : (keys.setup keys.base).kernel.MeetsAt (staff.planned keys.base) (fun _ _ => False) W (w, s) := (staff.meets.at _).less nofun
  have mixed (s) : (keys.setup keys.base).kernel.MeetsAt (staff.planned keys.base) (fun _ _ => False) { W with model } (weights, s) := ⟨⟨routine.meets.1.1, (k weights s).1.2⟩, fun string m l y =>
    (congrFun₂ (Guarded.same _ (W := W.at string (weights, s)) (W' := Spun.Witnesses.at { W with model } string (weights, s)) (x := W.load string (weights, s))
      ((zero routine.meets.1).trans (zero (k weights s).1).symm) rfl rfl).1 m l).mpr ((k weights s).2 string m l y)⟩
  refine ⟨⟨fun w => if w = weights then model else W.model, fun w s => if e : w = weights then if e' : s = safeguard then e ▸ e' ▸ routine else ⟨{ W with model }, e ▸ mixed s, staff.fill⟩
    else ⟨W, k w s, staff.fill⟩, fun w s => ?_⟩, by simp⟩
  by_cases e : w = weights; swap; · simp only [e, dite_false, if_false]
  subst e; by_cases e' : s = safeguard; · subst e'; simp [model]
  simp only [e', dite_true, dite_false, if_true]
variable [Lifetime] {pp : PublicParameters} (passes : pp.Passes)
/-- **The relation of each key in the terms of its spec.** The one vector is read as the key's weights. All keys have one function, and at a class that allows no gap each token of a right reply is the one that it draws. -/
theorem overTheSpec : let own := passes.keys.setup
    (∀ name : pp.Name, ∃ inputs ∈ (pp.pinned name).inputs (pp.spec name) (pp.par.at name), ReadAs (pp.spec name) (pp.par.at name) inputs ∧ OverTheSpec (own name) (pp.pinned name).statement inputs) ∧
    ∀ name (places : (own name).Places) (scoreClass : Fin 42) (request : Request), let prompt := scoreClass.1 :: request.words
      (pp.relation.takes (⟨name, places⟩, scoreClass) request ↔ ¬pp.first name ∧ (own name).Admitted places [⟨0, prompt, request.reply⟩]) ∧
      ∀ (weights : passes.keys.Weights) (safeguard : passes.keys.Safeguard), (pp.relation.holds (⟨name, places⟩, scoreClass) weights safeguard request ↔
        (own name).ValidOutput (weights.at name) prompt request.reply ∧ ∀ bits ∈ request.bits, (own name).IsVerdict (weights.at name) (safeguard.at name) prompt request.reply bits) ∧
        (scoreClass.1 % 7 = 0 → pp.relation.holds (⟨name, places⟩, scoreClass) weights safeguard request →
          ∀ position (within : position < request.reply.length), passes.keys.nextToken weights (request.words ++ request.reply.take position) = some request.reply[position]) :=
  ⟨fun name => Keyed.Top.Proof.overTheSpec (passes.keys.setup name) (passes.stated name), fun name _ _ _ => ⟨.rfl, fun weights _ =>
    ⟨⟨fun ⟨⟨_, valid⟩, right⟩ => ⟨valid, fun bits asked => (right bits asked).2⟩, fun ⟨valid, right⟩ => ⟨⟨passes.toAreKeys, valid⟩, fun bits asked => ⟨passes.toAreKeys, right bits asked⟩⟩⟩,
      fun exact ⟨⟨_, valid⟩, _⟩ i hi => (congrFun (Keys.keysAgree passes.keys weights name).1 _).symm.trans ((validOutput_atExactClass _ _ _ exact ..).1 valid i hi)⟩⟩⟩
include passes in
/-- **Requests.** Rules exist. With weights there are safeguards, a copy serves 2^13 batches, number 0 is total, and each total key has places that take all of its well-formed requests.
Behind klr each key has at each class a right request with bits, which a total key takes, and at class 0 a wrong well-formed one without. -/
theorem requestsExist (some : Nonempty pp.Weights) : (Nonempty Keyed.Any.Rule ∧ Nonempty pp.Safeguard ∧ 2 ^ 13 ≤ (pp.plans 0).serves (pp.files 0).schedules.pair ∧ ¬pp.first 0) ∧ ∀ name : pp.Name, ∃ places,
    (¬pp.first name → ∀ (scoreClass : Fin 42) (request : Request), (pp.publicFiles name).WellFormed (scoreClass :: request.words) request.reply → pp.relation.takes (⟨name, places⟩, scoreClass) request) ∧
    ∀ line, Rostered pp line name → ∀ weights safeguard,
      (∀ scoreClass, ∃ request, request.bits.isSome ∧ pp.relation.holds (⟨name, places⟩, scoreClass) weights safeguard request ∧ (¬pp.first name → pp.relation.takes (⟨name, places⟩, scoreClass) request)) ∧
      ∃ request : Request, request.bits = none ∧ (pp.publicFiles name).WellFormed (0 :: request.words) request.reply ∧ ¬pp.relation.holds (⟨name, places⟩, 0) weights safeguard request := by
  let keys := passes.keys; have are := passes.toAreKeys
  have all (n : pp.Name) (total : ¬pp.first n) := Rooms.Proof.total (keys.setup n) (.inr ⟨Keys.Weights.at (keys := keys) some.some n⟩) (by have k := (passes.planned.1.2 n).2; simp only [Bool.eq_false_iff.2 total] at k; exact k)
  refine ⟨⟨Keyed.Any.rulesExist, ⟨(passes.staff some).tables.blank⟩, (all pp.base passes.planned.1.1).1, passes.planned.1.1⟩, fun n => ?_⟩
  obtain ⟨places, takes⟩ : ∃ places, ¬pp.first n → ∀ p o, (keys.setup n).WellFormed p o → pp.Admitted ⟨n, places⟩ [⟨0, p, o⟩] :=
    (em _).elim (fun no => ⟨(Final.Proof.facts (keys.setup n)).2.1.some, (absurd no ·)⟩) fun total => (all n total).2.2.imp fun _ k _ p o fit => ⟨total, k p o fit⟩
  refine ⟨places, fun total _ _ => takes total _ _, fun _ ⟨_, rooms, room, _, _, _, ⟨_, b⟩, lined, yes, _⟩ w s => ?_⟩
  have texts := ((roomsChecker_givesStaff rooms lined yes).2 room).2.2
  obtain e : rooms.setup room = keys.setup n := by revert b; generalize rooms.setup room = x; obtain ⟨_, _, _⟩ := x; rintro ⟨⟩; rfl
  rw [e] at texts
  obtain ⟨right, words, reply, fit, wrong⟩ := Keyed.OneSetup.Proof.both _ _ (Keys.Safeguard.at (keys := keys) s n) (texts (Keys.Weights.at (keys := keys) w n)).2
  exact ⟨fun c => let ⟨p, o, v, valid, is⟩ := right c c.2; ⟨⟨p, o, .some v⟩, rfl, ⟨⟨are, valid⟩, by rintro _ ⟨⟩; exact ⟨are, is⟩⟩, (takes · _ _ valid.1)⟩, ⟨words, reply, none⟩, rfl, fit, fun ⟨⟨_, valid⟩, _⟩ => wrong valid⟩
end KL.Keyed.Late.Any
