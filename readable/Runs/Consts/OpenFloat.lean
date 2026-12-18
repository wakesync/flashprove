-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Consts.OpenTen
import Consts.OpenBlank
/- The format's reach for frames in bf16. -/
open KL KL.Klv KL.Bridge KL.Spec KL.Ends KL.Bf16
namespace Consts
theorem allIn_one {f : List ℕ → Bool} {n} (h : ∀ i ≤ n, f [i]) : allIn [n] f := List.all_eq_true.2 fun i m => h i (Nat.le_of_lt_succ (List.mem_range.1 m))
theorem float_small (X : Whole) (lines : X.ends.lines < 2 ^ 100) (width : X.Z.width < 2 ^ 100) : Small X.onceData := fun q m => ⟨Whole.once_kind q m, by
  have bit {p : Prop} [Decidable p] : |(if p then 1 else 0 : ℤ)| ≤ 2 ^ 126 := by split <;> simp
  simp only [Whole.onceData, Frame.turnData, Frame.turnDataBy, Frame.groupData, Frame.widthData, Frame.pinData, List.mem_cons, List.mem_append, List.mem_map, List.mem_ite_nil_left, List.mem_ite_nil_right, List.not_mem_nil, or_false] at m
  rcases m with rfl | ⟨_, -, rfl⟩ | ⟨-, rfl | rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨_, -, rfl⟩
  · exact allIn_one fun i h => decide_eq_true (by simp only [List.headD_cons, abs_le]; omega)
  · refine allIn_of (fun l => decide_eq_true ?_) _
    exact (fun x : ℤ => show |if |x| ≤ 2 ^ 55 then x else 0| ≤ 2 ^ 126 by split; exacts [le_trans ‹_› (by norm_num), by simp]) _
  rotate_left 2; · exact allIn_one fun i h => decide_eq_true (by simp only [List.headD_cons, abs_le]; omega)
  all_goals exact allIn_of (fun l => decide_eq_true bit) _⟩
/-- The frame at one slot. -/
def base (Z : Frame) (b e : ℕ) : Whole := ⟨Z, oneSlot, b, e, 0, 0, false⟩
theorem base_eq (X : Whole) (c : X.B.cards = 8) : let Y := base X.Z X.blocks X.entries; X.once = Y.once ∧ X.sets = Y.sets ∧ X.onceData = Y.onceData ∧ X.blank = Y.blank ∧ X.keepable = Y.keepable ∧ X.ends.lines = Y.ends.lines := by
  obtain ⟨Z, ⟨_, _, _, _⟩, b, e, _, _, _⟩ := X; cases c; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
structure FloatTests (A : Axes) (X : Whole) : Prop where
  reach : A.Reach X.once X.sets
  apart : (X.onceData.map (·.1)).Nodup
  names : (X.blank.map (·.1)).Nodup
  blank : X.blank.all A.plain = true
  keepable : X.keepable
  few : X.ends.lines ≤ 2 ^ 20 ∧ X.Z.width < 2 ^ 100
theorem FloatTests.at {A} {X : Whole} (t : FloatTests A (base X.Z X.blocks X.entries)) (c : X.B.cards = 8) : FloatTests A X := by
  obtain ⟨a, b, d, e, f, g⟩ := base_eq X c; exact ⟨a ▸ b ▸ t.1, d ▸ t.2, e ▸ t.3, e ▸ t.4, f ▸ t.5, g ▸ t.6⟩
theorem FloatTests.reaches {A X laid} (t : FloatTests A X) (lie : A.Lie laid) : Reaches laid X.player.branch X.sets :=
  ⟨t.reach.within_axes lie, t.apart, float_small X (t.few.1.trans_lt (by norm_num)) t.few.2⟩
/-- With further kinds in all layers. -/
structure MixTests (A : Axes) (X : Whole) (C : Mix.Core) : Prop extends FloatTests A X where
  whole : C.lacking = none
  more : A.Reach C.once C.sets
  all : ((X.blank ++ C.blank).map (·.1)).Nodup
  further : C.blank.all A.plain = true
theorem MixTests.at {A C} {X : Whole} (t : MixTests A (base X.Z X.blocks X.entries) C) (c : X.B.cards = 8) : MixTests A X C := ⟨t.1.at c, t.2, t.3, (base_eq X c).2.2.2.1 ▸ t.4, t.5⟩
theorem MixTests.mixed {A laid} {Y : Mix.Whole} (t : MixTests A Y.toWhole Y.core) (lie : A.Lie laid) : Reaches laid Y.player.branch Y.late.sets ∧ (Y.blank.map (·.1)).Nodup ∧ Y.blank.all A.plain = true := by
  have r := t.reach; have m := t.more
  refine ⟨⟨Axes.Reach.within_axes (R := .all [Y.core.kept Y.toWhole, Y.core.once]) (sets := Y.core.present Y.toWhole ++ Y.core.sets) ?_ lie, (t.reaches lie).2⟩, ?_⟩
  · simp only [Mix.Core.kept, Mix.Core.present, t.whole]
    exact ⟨by simp only [Rules.all, List.flatMap_cons, List.flatMap_nil, List.all_append, r.1, m.1]; rfl, by simp only [Rules.all, List.flatMap_cons, List.flatMap_nil, List.all_append, r.2, m.2]; rfl,
      by simp only [Rules.all, List.flatMap_cons, List.flatMap_nil, List.all_append, r.3, m.3]; rfl, by rw [List.all_append, r.4, m.4]; rfl⟩
  simp only [Mix.Whole.blank, t.whole]; exact ⟨t.all, by rw [List.all_append, t.blank, t.further]; rfl⟩
end Consts
