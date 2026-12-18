-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- op_step.rs computes FV.Op.Step.eval. -/
import FV.Gen.Funs
import FV.Proof.Steps
open Aeneas Aeneas.Std Result Tie fv FV.ByteIo FV.Value
namespace FV.OpStep

theorem digest_spec (x : Slice U8) : op_step.digest x ⦃ r => r.val = x.val ⦄ok := by
  unfold op_step.digest
  ob o_assert _ => _ size
  exact ospec_mono (take_spec _ _ _) fun r h => h.2.trans (List.take_of_length_le (by simp; scalar_tac))

theorem rule_spec (kind n : Usize) : op_step.rule kind n ⦃ r => TreeLeaves.toRule r = Op.Step.rule kind.val n.val ⦄ok := by
  simp only [op_step.rule, lift, bind_tc_ok, UScalar.eq_equiv]
  ob o_assert _ => _ small
  split_ifs with a b <;> oend <;> simp_all [Op.Step.rule, TreeLeaves.toRule, UScalar.cast_val_eq]

theorem word_spec (w : Slice Usize) (k : Usize) : w.index_usize k ⦃ r => r.val = (w.val.map (·.val)).getD k.val 0 ⦄ok :=
  ospec_mono (o_sidx _ _) fun r h => by simp [h]

theorem all_zero_spec (table : Slice field.F) (n : Usize) : op_step.all_zero table n ⦃ _ => ∀ i < n.val, Field.zs table.val i = 0 ⦄ok := by
  refine for_inv0 (fun k => ∀ i < k, Field.zs table.val i = 0) (by simp) fun k _ _ h => ?_
  unfold op_step.all_zero_loop.body
  for_next lt
  · rename_i j hj
    ob o_sidx _ _ => a ha; ob Field.is_zero_spec _ => b rfl; ob o_assert _ => _ zero
    oend
    exact ⟨lt, hj, rfl, Nat.forall_lt_succ_right.2 ⟨h, by simpa [Field.zs, ha] using zero⟩⟩
  · oend; exact fun i hi => h i (by omega)

theorem next_spec (code : Usize) (x : value.Args) (w : Slice Usize) (t : value.Transcript) : op_step.next code x w t ⦃ r =>
    Op.Step.next code.val (x.vals.getD · .none) (w.val.map (·.val)) t.abs = some r.abs ⦄ok := by
  unfold op_step.next Op.Step.next
  ob get_spec _ _ => v hv; ob bytes_spec _ => proof hproof
  rw [hv] at hproof
  simp only [UScalar.eq_equiv, UScalar.ofNatCore_val_eq] at hproof ⊢
  rw [← hproof]
  split_ifs
  · exact Steps.turns_spec _ _ _
  · exact Steps.commit_spec _ _
  · unfold op_step.opened
    ob word_spec _ _ => _ h0; ob word_spec _ _ => _ h1; ob word_spec _ _ => _ h2; ob word_spec _ _ => _ h3; ob rule_spec _ _ => _ hrule
    ob word_spec _ _ => _ h4; ob get_spec _ _ => _ hv2; ob bytes_spec _ => _ hroot; ob digest_spec _ => _ same
    ob get_spec _ _ => v3 hv3; ob nats_spec _ => all hall; ob word_spec _ _ => count h5; ob o_srange' _ _ => places ⟨-, room, hplaces⟩
    ob word_spec _ _ => _ h6
    have first : places.val.map (·.val) = (List.range count.val).map v3.abs.nat := by
      replace room : count.val ≤ all.val.length := room
      refine List.ext_getElem (by simpa [hplaces] using room) fun i _ hi => ?_
      have : i < all.val.length := by simp at hi; omega
      simp [hplaces, Val.nat, ← hall, this]
    refine ospec_mono (Steps.query_spec _ _ _ _ _ _) fun _ h => ?_
    simpa only [Trees.toShape, first, same, hroot, hrule, UScalar.eq_equiv, h0, h1, h2, h3, h4, h5, h6, hv2, hv3, UScalar.ofNatCore_val_eq] using h
  · ob get_spec _ _ => _ hv2; ob fs_spec _ => _ htable; ob word_spec _ _ => n hn; ob all_zero_spec _ _ => _ zero
    rw [zs_eq htable, hv2, hn] at zero
    oend
    exact (if_pos zero).trans (by simp [value.Transcript.abs])

@[step] theorem run_spec (code : Usize) (x : value.Args) (w : Slice Usize) :
    op_step.run code x w ⦃ v => v.abs = Op.Step.eval code.val x.vals (w.val.map (·.val)) ⦄ok := by
  unfold op_step.run Op.Step.eval
  simp only [UScalar.eq_equiv, UScalar.ofNatCore_val_eq]
  by_cases first : code.val = 0 <;> simp only [first, if_true, if_false]
  · ob get_spec _ _ => _ hv0; ob bytes_spec _ => _ hstate; ob digest_spec _ => _ same
    ob get_spec _ _ => _ hv1; ob nats_spec _ => _ hall; ob word_spec _ _ => _ hpos
    oend
    simp [value.Val.abs, value.Transcript.abs, same, hstate.trans (congrArg _ hv0), hpos, hall.trans (congrArg _ hv1), Val.nat]
  · ob get_spec _ _ => _ hv; ob transcript_spec _ => t ht
    rw [show x.vals.getD 0 .none = _ from hv.symm.trans ht]
    dsimp only
    split_ifs
    · oend; simp [value.Val.abs, value.Transcript.abs]
    · ob next_spec _ _ _ _ => r hr; oend; rw [hr]; rfl
end FV.OpStep
