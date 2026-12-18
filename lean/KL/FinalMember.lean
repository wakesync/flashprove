-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalMember.lean: behind the plans' check, each member of a spec can be committed, and runs as its text says. -/
import KL.MemberRoadTen
import KL.MemberRoadBf16
import KL.MemberRoadClass
import KL.CardsRoomOk
import KL.FinalPlans
import KL.FinalSpecAlone
import KL.FinalShapes
import KL.FinalWholeRead
namespace KL.Final
open KL.Klv KL.Bridge KL.Ends KL.Spec
/-- Some weights hold a member that runs as the given one: equal logits, levels at all taps and saturation, on all texts of known tokens within the context. Its private sizes may be larger, with zeros. -/
def MembersAreCommitted (setup : Setup) (spec : Dsl.Spec) : Prop := ∀ member, Eval.IsMember spec member →
  ∃ weights : setup.Weights, ∃ read ∈ spec.opened weights.tensors, Eval.IsMember spec read ∧ (Eval.eval spec read).Equivalent (Eval.eval spec member)
theorem Proof.members [Intake] (setup : Setup) {pin texts text tokens} (read : setup.Read pin texts (some text) tokens) {x : Dsl.Inputs} (tie : x.Ties setup.schedules setup.layout text)
    (made : Formed setup.schedules setup.layout ∧ pairBlank setup.schedules setup.layout = []) : MembersAreCommitted setup x.read := fun M member => by
  suffices ∃ weights : setup.Weights, Eval.Runs x.read weights.tensors M by
    obtain ⟨w, R, m, k⟩ := this; obtain ⟨_, m', y⟩ := (theSpecsRelation setup read x tie w).1; cases m.symm.trans m'; exact ⟨w, R, m, y, k⟩
  obtain ⟨z, -⟩ := pair_blank _ _ made.2 0 Lineup.length_members.1
  obtain ⟨P, first⟩ : ∃ P, P ∈ (pair setup.schedules setup.layout)[0]? := ⟨_, List.getElem?_eq_getElem Lineup.length_members.1⟩
  have format (w : setup.Weights) (e : setup.layout.branch w.1 = 0) : P.branch.Format w.tensors := by
    obtain ⟨b, mb, f⟩ := (Proof.inFormat w).1.1
    rw [e, List.getElem?_map, show (pair setup.schedules setup.layout)[0]? = _ from first] at mb; cases mb; exact f
  have room : Cards.memberFaults setup.schedules setup.layout = [] := List.isEmpty_iff.1 tie.holds
  unfold Cards.memberFaults at room; split_ifs at room with c
  · obtain ⟨depth, D, e⟩ : ∃ depth D, setup.layout.lineup = .menu depth D := by revert c; cases setup.layout.lineup <;> simp
    obtain ⟨lie, word⟩ := Cards.room_lie _ _ e room
    have zero (v : List ℕ → ZMod HashCore.F128.p128) : setup.layout.branch v = 0 := by simp [Layout.branch, word, sumT]
    obtain ⟨w, ⟨small, f, sparse, lean⟩, runs⟩ := Proof.laysClass setup read tie made.2 e word.2 P (List.mem_of_getElem? first) ⟨_, format (Proof.loose setup z.1 (unfixed_ofRead read _)) (zero _)⟩ M member
    rw [pair, pairAt, Setup.members, e] at first; cases first
    obtain ⟨y, -, agree⟩ := Cards.roomed _ _ e room made.1 z small f sparse lean
    have same := Shapes.same lie agree
    refine ⟨Proof.loose setup y.1 (unfixed_ofRead read _), runs _ (format _ (zero _)) same fun hold => ?_⟩
    show Twins (setup.layout.at .weight y.1.1 y.1.1) w
    rw [Cards.read, Layout.at, zero] at same agree; rw [Layout.at, zero]; exact Shapes.twins hold same agree
  obtain ⟨s, lie, lays⟩ := (if road : _ then Proof.laysTen setup read tie made.2 road else Proof.laysBf16 setup read tie made.2 (by revert c road; cases setup.layout.lineup <;> simp)) P (List.mem_of_getElem? first)
  obtain ⟨w, ⟨small, f, -⟩, runs⟩ := lays M member
  obtain ⟨y, e, -, agree⟩ := pair_onto _ _ made.1 room z first small f
  have within : withinAxes (setup.layout.laid.getD 0 []) P.branch.once (setsOf setup.schedules setup.layout) := by
    have := List.flatten_eq_nil_iff.1 room _ (List.mem_mapIdx.2 ⟨0, Lineup.length_members.1, rfl⟩)
    exact (List.getElem?_eq_some_iff.1 first).2 ▸ (of_decide_eq_true (KL.Even.need_nil.1 (List.append_eq_nil_iff.1 this).1)).1.1
  have same := Shapes.same (lie _ within) agree
  refine ⟨Proof.loose setup y.1 (unfixed_ofRead read _), runs _ (format _ e) same fun hold => ?_⟩
  show Twins (setup.layout.at .weight y.1.1 y.1.1) w
  rw [Layout.at, e] at same agree ⊢; exact Shapes.twins hold same agree.proper
/-- **Each member can be committed**, behind the plans' check. -/
theorem everyMemberIsCommitted [Intake] {setup : Setup} (provider : Provider setup) {pin texts text tokens} (read : setup.Read pin texts (some text) tokens) (inputs : Dsl.Inputs) (tie : inputs.Ties setup.schedules setup.layout text) :
    MembersAreCommitted setup inputs.read := Proof.members setup read tie (Proof.formed provider.accepted)
/-- **The same for a set of length keys**, whose rooms read one vector alike, behind the plans' check. -/
theorem Rooms.everyMemberIsCommitted [Intake] {kinds} {rooms : Rooms kinds} (staff : rooms.Staff) {pin texts text tokens} (read : (rooms.setup 0).Read pin texts (some text) tokens) (inputs : Dsl.Inputs)
    (tie : inputs.Ties (rooms.setup 0).schedules (rooms.setup 0).layout text) : MembersAreCommitted (rooms.setup 0) inputs.read :=
  let ⟨total, each⟩ := Rooms.Proof.sizes staff.accepted; Final.Proof.members _ read tie (Rooms.Proof.formedAt _ (Bool.eq_false_iff.2 total ▸ (each 0).2))
end KL.Final
