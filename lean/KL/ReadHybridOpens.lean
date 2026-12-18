-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ReadHybridOpens.lean: a class's weights, with Super's family on, open to a member of the spec. -/
import KL.ReadHybridHeld
import KL.ReadFrame
import KL.CcViewSuper
import KL.BudgetRead
import KL.MemberHybridSeated
namespace KL.Eval.Hybrid
open KL.Menu (Depth)
attribute [-instance] KL.Menu.Depth.plain
variable {spec : Dsl.Spec} {P : Depth} {D : Llama.Dial} {B q w}
local notation "M" => Ends.Model.at (Menu.lined D Ends.oneSlot) B q
def _root_.KL.Dsl.Spec.openedSuper (spec : Dsl.Spec) (P : Depth) (w : Spec.Tensors) : Network scheme := @opened P spec.context w
theorem opened_ends {context} : let N := opened context w; (N.ends.vocab = Menu.tokens ∧ N.ends.context = context) ∧ N.layers.length = Menu.depth w := by
  unfold opened; split <;> exact ⟨⟨rfl, rfl⟩, by simp [read]⟩
open KL.Menu KL.Reach in
theorem super_on {N} (s : fulfilled D) (F : (body (families D)).Format w) (on : (Says.Menu.held D N w).2 matches .hybrid _ | .distant _) : Depth.super ∧ w 0 "mask/super/family" [0] = 1 := by
  by_cases up : Depth.far; swap
  · rw [Says.Menu.held_near (Bool.eq_false_iff.2 up), Says.Menu.heldNear] at on; split_ifs at on; assumption
  obtain ⟨x, rfl, -⟩ := reached.cells (fulfilled.far s up).1; have p := far_parted up
  obtain ⟨G, C⟩ := Menu.chosen (of_decide_eq_true (near_suited s).1).2.1 (near_format s F).1; have y := C.deep.2 0 (Nat.zero_le _)
  obtain ⟨-, ⟨has, rfl⟩ | ⟨has, rfl⟩ | ⟨has, -⟩⟩ | ⟨z, -⟩ := mem_nearby.1 C.mem
  · simp only [Says.Menu.held, up, if_true, Option.elim, Says.Menu.heldFar] at on; rw [if_pos ⟨has, by exact y⟩] at on; cases on
  exacts [⟨has, y⟩, absurd has (by simp [p]), absurd p.1 z]
/-- **The weights open to a member**, which runs as the program in them. -/
theorem opens_super (h : spec.framed = .ok (.menu P D)) (s : Menu.fulfilled D) (F : (M).Format w) (on : (Says.Menu.held D M w).2 matches .hybrid _ | .distant _) (rows) :
    Opens spec (.hybrid (spec.openedSuper P w)) (Says.Menu.meaning (Says.Menu.held D M w).1 (Says.Menu.held D M w).2) rows := by
  obtain ⟨⟨-, c, -⟩, ⟨far, cells⟩, -⟩ := framed_sizes h; rw [Dsl.Spec.openedSuper, ← c]; obtain ⟨⟨a, b⟩, len⟩ := opened_ends (context := Depth.context) (w := w)
  have fm : (Menu.body (Menu.families D)).Format w := Menu.format_is ▸ F.1.1
  obtain ⟨has, up⟩ := super_on s fm on
  obtain ⟨held, H, m, name, keys, is⟩ := Menu.Views.Super.hosted s (framed_parted h) fm has up
  obtain ⟨⟨family, u, inst⟩, ends⟩ := framed (N := opened Depth.context w) h F m name keys is (fun _ => rfl) (.tail _ (.tail _ (.head _))) ⟨a, b, len.trans_le ((Finset.card_filter_le ..).trans_eq (Finset.card_range _))⟩
  have deep := is.deep.1; rw [List.length_map, len] at deep
  exact ⟨⟨family, u, inst, (Require.meets_iff_of_budgets (Menu.framed_budgets h).1 u).1 (affords h s F.1 u inst.1.1 has up _), lined_inBounds s (framed_parted h) F has up (far.trans (c ▸ rfl))⟩, same_held ⟨⟨rfl, rfl, rfl, rfl⟩, fun v lt => by have := (F.2 v lt).1.1 rfl; omega, deep.ne'⟩ rfl (fun _ => cells) on .., ends⟩
end KL.Eval.Hybrid
