-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalMemberServed.lean: what is valid for members is in the relation of some weights and safeguard. -/
import KL.FinalMember
import KL.FinalMemberGuard
import KL.ReadAlike
namespace KL.Final
open KL.Klv KL.Bridge KL.Ends
theorem Proof.validOfAlike {spec : Dsl.Spec} {M M' : Eval.LanguageModel} {blocks r bits} (h : (Eval.eval spec M).Equivalent (Eval.eval spec M')) (vocab : (Eval.eval spec M).vocab = spec.vocab) (members : List.Forall₂ (Eval.ConstraintSet.IsMember spec) blocks spec.blocks)
    (valid : Eval.AllValid spec M blocks r bits) : Eval.AllValid spec M' blocks r bits ∧ Eval.wire blocks (Eval.eval spec M) r = Eval.wire blocks (Eval.eval spec M') r := by
  obtain ⟨fit, scores, rfl, plain⟩ := valid
  have k B (m : B ∈ blocks) := h.values fit (List.le_sum_of_mem (List.mem_map_of_mem m)) (by
    obtain ⟨i, lt, rfl⟩ := List.getElem_of_mem m; exact vocab ▸ (members.get lt (members.length_eq ▸ lt)).2)
  refine ⟨⟨?_, fun B m => (k B m).2.1.1 (scores B m), List.flatMap_congr fun B m => (k B m).2.2, plain⟩, congrArg (Says.number <| · ++ _) (List.flatMap_congr fun B m => by simp only [Eval.ConstraintSet.wire, (k B m).2.2])⟩
  unfold Eval.Request.WellFormed; rw [← h.sizes.1, ← h.sizes.2.1]; exact fit
/-- Each member of the model's block has weights, and beside them each member of the block of constraints a safeguard, under which each request at a listed score and temperature that is valid for the members holds, with their bits. -/
def MembersAreServed (setup : Setup) (inputs : Dsl.Inputs) : Prop := ∀ model, Eval.IsMember inputs.read model → ∃ weights : setup.Weights, ∀ set, List.Forall₂ (Eval.ConstraintSet.IsMember inputs.read) [set] inputs.read.blocks →
  ∃ safeguard : setup.Safeguard, ∀ prompt reply revealed, let r := request prompt reply; inputs.Lists r → Eval.IsValid inputs.read model set (.ofWire r) revealed →
    inputs.Holds weights.tensors (safeguard.tensors weights) prompt reply (Eval.wire [set] (Eval.eval inputs.read model) (.ofWire r))
theorem Proof.membersServed {setup : Setup} {pin texts text tokens} (read : setup.Read pin texts (some text) tokens) {inputs : Dsl.Inputs} (tie : inputs.Ties setup.schedules setup.layout text) (models : MembersAreCommitted setup inputs.read)
    (sets : ∀ {blocks}, List.Forall₂ (Eval.ConstraintSet.IsMember inputs.read) blocks inputs.read.blocks → ∃ s : setup.Safeguard, List.Forall₂ (Eval.ConstraintSet.Alike inputs.read.vocab inputs.read.width) (inputs.read.blocksIn s.alone) blocks) :
    MembersAreServed setup inputs := fun model member => by
  obtain ⟨w, M, m, is, alike⟩ := models model member; refine ⟨w, fun blocks members => ?_⟩; obtain ⟨s, same⟩ := sets members
  obtain ⟨_, _, _, _, reads, -⟩ := Proof.gives setup read tie w
  obtain ⟨_, m', opens, -⟩ := Proof.opensMember setup read tie reads; cases m.symm.trans m'
  refine ⟨s, fun p o v listed valid => ?_⟩
  obtain ⟨_, _, _, sits⟩ := tie.sits; obtain ⟨_, one, plain, -⟩ := Eval.one_block sits; replace valid := (Eval.allValid_one one (List.forall₂_cons.1 (one ▸ members)).1.1 plain).2 valid
  obtain ⟨a, b⟩ := Proof.validOfAlike alike.symm (alike.sizes.1.symm.trans opens.ends.1) members valid
  obtain ⟨c, d⟩ := validAlike same ⟨opens.ends.1, opens.ends.2.2.2⟩ a
  rw [tensors_alone setup tie]
  exact (Dsl.Inputs.holds_all tie).2 ⟨listed, M, m, ⟨is, safeguardsHoldMembers setup read tie s⟩, ⟨v, c⟩, b.trans d.symm⟩
/-- **All members are served**, behind the plans' check: 4 to 6 speak of all weights and safeguards. -/
theorem membersAreServed {setup : Setup} (provider : Provider setup) {pin texts text tokens} (read : setup.Read pin texts (some text) tokens) (inputs : Dsl.Inputs) (tie : inputs.Ties setup.schedules setup.layout text) :
    MembersAreServed setup inputs := Proof.membersServed read tie (everyMemberIsCommitted provider read inputs tie) (membersOfBlocksAreCommitted setup read tie provider.accepted)
/-- **The same for a set of length keys**, behind the plans' check. -/
theorem Rooms.membersAreServed {kinds} {rooms : Rooms kinds} (staff : rooms.Staff) {pin texts text tokens} (read : (rooms.setup 0).Read pin texts (some text) tokens) (inputs : Dsl.Inputs)
    (tie : inputs.Ties (rooms.setup 0).schedules (rooms.setup 0).layout text) : MembersAreServed (rooms.setup 0) inputs := by
  obtain ⟨_, -, -, -, -, s, -⟩ := Rooms.nothingIsEmpty _ _ staff.accepted (.inl (unfixed_ofRead read 0)) fun _ => []
  refine Final.Proof.membersServed read tie (Rooms.everyMemberIsCommitted staff read inputs tie) (Final.Proof.blocksLaid _ read tie (s.at 0) fun Y m => ?_)
  obtain ⟨total, each⟩ := Rooms.Proof.sizes staff.accepted
  have ok := (of_decide_eq_true (Bool.eq_false_iff.2 total ▸ (each 0).2)).2; rw [show rooms.further 0 = _ from m] at ok
  exact ⟨_, _, (List.append_eq_nil_iff.1 (List.append_eq_nil_iff.1 (List.isEmpty_iff.1 (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 ok).2).2)).1).2⟩
end KL.Final
