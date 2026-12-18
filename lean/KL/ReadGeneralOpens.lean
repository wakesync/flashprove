-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ReadGeneralOpens.lean: a class's weights, with the family wide on, open to a member of the spec. -/
import KL.BudgetRead
import KL.CcViewWide
import KL.MemberGeneralOf
import KL.CardsSaysMenu
namespace KL.Eval.General
open KL.Menu (Depth)
attribute [-instance] KL.Menu.Depth.plain
variable {spec : Dsl.Spec} {P : Depth} {D : Llama.Dial} {B q w}
local notation "M" => Ends.Model.at (Menu.lined D Ends.oneSlot) B q
def _root_.KL.Dsl.Spec.openedWide (_ : Dsl.Spec) (P : Depth) (w : Spec.Tensors) : Network scheme := @read P w
/-- **The weights open to a member**, which runs as the program in them. -/
theorem opens_wide (h : spec.framed = .ok (.menu P D)) (s : Menu.fulfilled D) (F : (M).Format w) (on : (Says.Menu.held D M w).2 matches .broad _) {rows} (le : rows ≤ spec.context) :
    Opens spec (.general (spec.openedWide P w)) (Says.Menu.meaning (Says.Menu.held D M w).1 (Says.Menu.held D M w).2) rows := by
  obtain ⟨⟨-, c, d⟩, ⟨far, cells⟩, -⟩ := framed_sizes h
  have near : Depth.far = false := Bool.eq_false_iff.2 fun up => by
    obtain ⟨x, e⟩ := Option.isSome_iff_exists.1 cells; simp only [Says.Menu.held, up, if_true, e, Option.elim, Says.Menu.heldFar] at on; split_ifs at on
  have all := (of_decide_eq_true (Menu.fulfilled.near s near)).1
  have W : M = Says.Menu.classed (Menu.families D) (Menu.more D) B q := by rw [Menu.lined, (Menu.laced_near near).2]; rfl
  have F' := W ▸ F; obtain ⟨G, C⟩ := Menu.chosen (of_decide_eq_true all).2.1 F'.1.1.1
  rw [Says.Menu.held_near near, Says.Menu.heldNear] at on ⊢
  obtain ⟨up, -⟩ | ⟨no, ⟨up, -⟩ | ⟨no', b, rfl⟩⟩ := Says.Menu.which all C (F'.1.1.2 G C.mem); · rw [if_pos up] at on; cases on
  · rw [if_neg no, if_pos up] at on; cases on
  have up : Broad.family.on 0 w "family" = 1 := C.deep.2 0 (Nat.zero_le _)
  obtain ⟨held, is⟩ := Menu.Views.Wide.hosted all b F'.1.1 up
  obtain ⟨⟨family, u, inst⟩, ends⟩ := framed (N := read w) (H := Menu.Views.Wide.host (Menu.Views.kit D)) h F (List.mem_append_right _ (by rw [if_pos b]; exact .head _)) rfl (show ["vocab", "used_tokens", "d_model", "context", "embedding", "bias_block", "head"] ⊆ ["vocab", "used_tokens", "d_model", "context", "bias_block", "embedding", "head"] by decide) is (fun _ => rfl) (by simp only [scheme, read, readAs, Ends.written, List.mem_cons, true_or, or_true])
    ⟨rfl, rfl, by simpa [read, readAs] using C.deep.1⟩
  have S := same all b F' up; have few : rows ≤ 32 * Depth.reach.spans := by
    have := of_decide_eq_false (far.symm.trans near); rw [← rows_eq b, c]; split <;> omega
  rw [d] at S; rw [if_neg no, if_neg no', W]
  exact ⟨⟨family, u, inst, (Require.meets_iff_of_budgets (Menu.framed_budgets h).1 u).1 (General.affords h s F.1 u inst.1.1 b up), inBounds b all F' up (framed_short h near)⟩, ⟨S.sizes, S.unused, fun l a b => S.logit l a (b.trans few), fun l a b => S.probe l a (b.trans few), fun l a b => S.flagged l a (b.trans few)⟩, ends⟩
end KL.Eval.General
