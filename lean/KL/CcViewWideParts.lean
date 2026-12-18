-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/CcViewWideParts.lean: window, constant channels and the sizes of experts under the view of wide. -/
import KL.CcViewKit
import KL.SeatGeneral
namespace KL.Menu.Views.Wide
attribute [-instance] Spec.Reach.short Depth.plain
attribute [local instance] Menu.Depth.reach
open Finset Spec Narrow
open Dsl (Value)
open Eval (Admits)
variable [Depth] {w : Tensors} {levers held i}
theorem mask_is {n} (le : shortest ≤ n) (pos : 0 < shortest) (far : ∀ d < Reach.spans, ∀ e < 64, w i "wide/words/far" [d, e] = if 32 + n ≤ 32 * d + e then beyond else 0) :
    Is levers w held (mask i) (if min n (32 * Reach.spans) = 32 * Reach.spans then .word "causal" else .node "window" [("length", .int (min n (32 * Reach.spans) : ℕ))]) := by
  have at' {g d k} (on : On w g) (h : (loses i g d k).Holds levers w) (hd : d < 32 * Reach.spans) (small : k = 0 ∨ k = beyond.toNat) : n ≤ d ↔ k ≠ 0 := by
    have := h on; simp only [Size.val, List.map, List.prod_cons, List.prod_nil, Nat.cast_one, one_mul, mul_one] at this
    rw [show ((lost i).at d).val w = w i "wide/words/far" [d / 32, 32 + d % 32] from rfl, far _ (by omega) _ (by omega)] at this
    have z := zero_of_le this (by unfold beyond at *; split <;> omega) (by unfold beyond at *; split <;> omega)
    unfold beyond at *; split at z <;> omega
  have within {g path a b l} (on : On w g) (e : window i g path a b = .ok l) (h : Hold levers w l) : a ≤ n ∧ n ≤ b ∧ b < 32 * Reach.spans := by
    unfold window at e; split at e <;> cases e; rename_i k
    refine ⟨?_, (at' on (h _ (by simp)) k.2.2 (.inr rfl)).2 (by decide), k.2.2⟩
    by_contra c; have := (at' on (h (loses i g (a - 1) 0) (by simp [show shortest < a by omega])) (by omega) (.inl rfl)).1 (by omega); omega
  refine .free fun _ s g path l e h on σ => ?_
  split at e
  · rename_i k; subst k; split; exacts [.inl rfl, .inr ⟨_, rfl, _, _, rfl, ⟨_, Eval.isAll_int.2 rfl, by unfold shortest at *; omega, by omega, one_dvd _⟩, rfl⟩]
  split at e
  · cases e; rw [if_pos]; · rfl
    split at h; swap; · omega
    have := (at' on (h _ (.head _)) (by omega) (.inl rfl)).not.2 (by simp); omega
  · have := within on e h; rename_i k _; rw [if_neg (by omega)]; exact ⟨_, rfl, _, _, rfl, Eval.isAll_int.2 (by omega), rfl⟩
  · have := within on e h; rw [if_neg (by omega)]; exact ⟨_, rfl, _, _, rfl, ⟨_, Eval.isAll_int.2 rfl, by omega, by omega, one_dvd _⟩, rfl⟩
  cases e
theorem biased_is {k : ℕ} (one : ∀ n < 16, 512 * n < width w → w 0 "wide/words/last" [n] = 1 → n = k) (raw : ∀ n < 16, ((bits wide).at n).val w = if 512 * n < width w then 1 else 0) (bit : ∀ n < 16, w 0 "wide/words/last" [n] = 0 ∨ w 0 "wide/words/last" [n] = 1) :
    Is levers w held biased (.int k) := .free fun _ s g path l e h on σ => by
  split at e; · exact .inr nofun
  swap; · cases e
  split at e <;> cases e; rename_i n lt
  have off {x : Narrow.Word} (m : (Line.off (g ++ [x.not])).Holds levers w) : x.val w ≠ 0 := fun z => m (on.add (by simp only [Narrow.Word.val, Narrow.Word.not, Ex.val_sub] at z ⊢; rw [z]; rfl))
  have a := off (h _ (.head _)); have b : w 0 "wide/words/last" [n] ≠ 0 := off (h _ (.tail _ (.head _))); rw [raw n lt] at a
  exact Eval.isAll_int.2 (congrArg _ (one n lt (by_contra fun c => a (if_neg c)) ((bit n lt).resolve_left b)).symm)
end KL.Menu.Views.Wide
