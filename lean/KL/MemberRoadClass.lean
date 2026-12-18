-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/MemberRoadClass.lean: each member of a spec of an integer frame has tensors in its key's format. -/
import KL.MemberLays
import KL.FinalSpec
import KL.CardsRoom
import KL.MemberFramed
namespace KL.Final
open KL.Klv KL.Bridge KL.Ends
theorem Proof.laysClass [Intake] (setup : Setup) {pin texts text tokens} (read : setup.Read pin texts (some text) tokens) {x : Dsl.Inputs} (tie : x.Ties setup.schedules setup.layout text) (blank : pairBlank setup.schedules setup.layout = [])
    {depth dial} (road : setup.layout.lineup = .menu depth dial) (aloof : @Menu.aloof depth dial) : ∀ P ∈ pair setup.schedules setup.layout, (∃ v, P.branch.Format v) → Eval.Lays x.read P.branch.Format (fun w => @Menu.Sparse depth dial w ∧ (depth.budgets = [] → @Menu.Afford.Lean depth (@Menu.families depth dial) w)) (@Menu.shapes depth dial) := fun P m ⟨v, any⟩ M member => by
  obtain ⟨⟨⟩, h⟩ := Option.isSome_iff_exists.1 tie.walked.1; obtain ⟨walk, framed⟩ := Dsl.Spec.framed_of ((fun {y : Except String Unit} (h : y.toOption = some ()) => show y = .ok () by cases y <;> cases h; rfl) h) road
  have s := (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 (KL.Even.need_nil.1 (List.append_eq_nil_iff.1 blank).1)).1).1; rw [road] at s
  rw [pair, pairAt, Setup.members, road] at m; cases List.mem_singleton.1 m
  obtain ⟨u, f, k⟩ := Menu.framed_lays framed (of_decide_eq_true s).1 ⟨aloof, v, any.1⟩ _ _ member
  exact ⟨u, f, fun v _ _ t => ⟨_, Dsl.Spec.opened_framed walk, k v (t fun _ _ _ => f.2.2.1.shaped).cousins⟩⟩
end KL.Final
