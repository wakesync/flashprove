-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/MemberIntsThin.lean: a member's tensors of the family ints are 0 where nothing is live. -/
import KL.MemberIntsLay
set_option maxRecDepth 20000
namespace KL.Eval.Transformer.Plan
open Finset KL.Eval.Int Allow.DenseEq KL.Menu Allow.ClassFormat
open Spec (Tensors Reach unplaced)
open Menu.Extent (Open)
attribute [local instance] Depth.reach
theorem among {l : List Item} {s : Menu.Sizes} {q} (h : l.all (fun q => (q.slot.1, q.slot.2.1) ∈ s) = true) (m : q ∈ l) : (q.slot.1, q.slot.2.1) ∈ s := of_decide_eq_true (List.all_eq_true.1 h q m)
theorem fixed_key {l : List Item} {q} (h : l.all (fun q => ownerOf q.slot.1 = .ints ∧ (spots.lookup q.slot.1).all (·.2 ≠ 255)) = true) (m : q ∈ l) : ownerOf q.slot.1 = .ints ∧ (spots.lookup q.slot.1).all (·.2 ≠ 255) :=
  of_decide_eq_true (List.all_eq_true.1 h q m)
theorem one {l n} (h : List.Forall₂ (· < ·) l [n + 1]) : ∃ j ≤ n, l = [j] := by obtain _ | ⟨a, _ | _⟩ := h; exact ⟨_, Nat.le_of_lt_succ a, rfl⟩
variable [Depth] {Z : Plan} {w : Tensors}
theorem Ok.thin (ok : Z.Ok) (y : Depth.parted) (D) (a : Has w .all Z.outer.tensors) (h : Has w .ints Z.own) : Thin (Menu.ints D) .ints w := fun n k l o z => by
  have lit {i} (hi : i ≤ layers) q (m : q ∈ Z.items i) c := (raw (k := q.slot.1) h hi c).trans (holds_table (static i).1 q m)
  rw [h n k o] at z; obtain ⟨q, m, rfl, room⟩ := moved_inside (ok.items n) (ok.few n) z
  unfold own at z; rw [holds_table (static n).1 q m] at z
  have M q (m : q ∈ Z.masks) := lit (Nat.zero_le _) q (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ m))) (fixed_key (by computes) m)
  simp only [masks, List.forall_mem_cons, run_val] at M
  rcases n with _ | i
  · have e : (Menu.ints D).masks 0 = [Sized.queryMask, Sized.headMask, { Sized.groupMask with axis := ⟨63, 16⟩ }, Sized.expertMask] := by computes
    have c := among (s := ((Menu.ints D).masks 0).flatMap (fun m => [(m.key, [m.coarse.top + 1]), (m.key ++ "*", [m.axis.top + 1])]) ++ (("mask/ints/family", [1]) :: (intsWords 0).flatMap (·.2))) (by
      simp only [e, Plan.items, intsWords, turnSizes, fixed_of y]; rcases Reach.is with ⟨-, s, -⟩ | ⟨-, s, -⟩ <;> rw [s] <;> cases Depth.far <;> computes) m
    generalize q.slot.1 = k, q.slot.2.1 = t at c room
    obtain c | c := List.mem_append.1 c
    · obtain ⟨x, u, c⟩ := List.mem_flatMap.1 c
      obtain c | c := List.mem_pair.1 c <;> cases c <;> obtain ⟨j, v, rfl⟩ := one room
      exacts [.inl ⟨rfl, x, u, j, rfl, .inl ⟨rfl, v⟩⟩, .inl ⟨rfl, x, u, j, rfl, .inr ⟨rfl, v⟩⟩]
    obtain c | c := List.mem_cons.1 c
    · cases c; obtain ⟨_, ⟨⟩, rfl⟩ := one room; exact .inr (.inl ⟨Nat.zero_le _, rfl, .inl (.head _)⟩)
    exact .inr (.inr (.inl ⟨Nat.zero_le _, _, .head _, t, (List.mem_append.1 c).resolve_right nofun, ((congrFun M.2.2.2.2.2.2.2.2.1 _).trans lone_val).trans_ne one_ne_zero, room⟩))
  have deep : i < Z.depth := by_contra fun c => by rw [Plan.items, if_neg c] at m; cases m
  have hi := deep.trans_le ok.outer.depth.2; have d := ok.dense h hi; have few := ok.few (i + 1); replace lit := lit hi; have s := ok.shared.1; have wd := ok.outer.width.2
  rw [Plan.items, if_pos deep] at m lit; rw [Plan.parts, if_pos deep] at z d few; simp only [mem_Icc] at z d few s; generalize Z.part i = X at *
  have sw q (m : q ∈ X.switches false) := lit q (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ ((List.mem_append.1 m).resolve_right nofun)))))) (fixed_key (by computes) m)
  have up : w (i + 1) ("mask/" ++ "ints/block") [0] ≠ 0 := ((congrFun (sw _ (.head _)) _).trans lone_val).trans_ne one_ne_zero
  have ex (c : X.B.routed.isSome) : w (i + 1) ("mask/" ++ "ints/experts") [0] ≠ 0 := ((congrFun (sw _ (.tail _ (.tail _ (.head _)))) _).trans lone_val).trans_ne (by simp [c])
  have gr {g} (c : g < X.groups Z.S) : X.B.routed.isSome ∧ g < Z.S.expertGroups := by unfold Part.groups at c; split at c; exacts [⟨‹_›, c⟩, nomatch c]
  have op {key n r x} (e : w 0 key = leading n) (le : n ≤ r) (c : x < n) : Open w (.masked 0 key r) x := ⟨c.trans_le le, by simp [e, leading, c]⟩
  have ch {x} (c : x < Z.E.dModel) : Open w (.masked 0 "mask/d0*" 8192) x := ⟨c.trans_le wd.1, (((a.wide wd).2.2 x (c.trans_le wd.1)).1.trans (if_pos c)).trans_ne one_ne_zero⟩
  have qu x := @op _ _ 16 x M.1 s.2.2.1.2; have he x := @op _ _ 32 x M.2.2.1 s.1.2; have ro x c := op (r := 64) (x := x) M.2.2.2.2.1 s.2.2.2.2.2 (gr c).2
  have lv {x} (c : x < 512) (u : x % 64 < Z.S.experts / 8) : Open w (.masked 0 "live/experts" 512) x := ⟨c, by simp [show w 0 "live/experts" = _ from M.2.2.2.2.2.2.2.2.2.1, Item.val, c, u]⟩
  have tw {x} (c : x < 256) (u : unplaced X.P X.G x < X.P * X.G) : Open w (.two (i + 1) "mask/dense*" "mask/dense_groups*") x := by
    have p := Spec.placed_ok X.P (by omega) X.G (by omega); have := (p _ (p x c).1.2).2.2.1 u; rw [(p x c).2.1.2] at this
    exact ⟨c, by simp [d, leading, this], by simp [d, leading, this]⟩
  have live : List.Forall₂ (· < ·) _ q.live := by_contra fun c => z (if_neg c)
  rw [Item.val, if_pos live, ne_eq] at z
  have word {L : List Item} (m : q ∈ L) c := Or.inr (b := _ ∨ _ ∨ False) (a := False) (.inr (a := False) (.inl (⟨hi, _, .head _, _, among c m, up, room⟩ : _ ∧ ∃ x ∈ intsWords (i + 1), ∃ t, (q.slot.1, t) ∈ x.2 ∧ w (i + 1) ("mask/" ++ x.1) [0] ≠ 0 ∧ List.Forall₂ (· < ·) l t)))
  simp only [false_or, or_false] at word
  rw [Part.core, ← (X.headItems ..).take_append_drop 6] at m; simp only [Part.feedItems, List.mem_append] at m
  obtain (m | (m | m) | (((m | m) | m | m) | m) | m) | m := m
  any_goals exact .inr (.inr (.inl (word m (of_decide_eq_true rfl))))
  rotate_left 2
  · refine .inr (.inr (.inl ⟨hi, _, .tail _ (.head _), _, among (by computes) m, ex ?_, room⟩))
    generalize moved .. = u at live; simp only [halfWords, List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> obtain _ | ⟨c, -⟩ := live <;> exact (gr c).1
  rotate_left 2
  · have c := among (s := (["block", "plain", "experts"].map ("mask/ints/" ++ ·) ++ if Depth.far then ["mask/ints/near", "mask/ints/far"] else []).map (·, [1])) (by cases Depth.far <;> computes) m
    obtain ⟨k, u, c⟩ := List.mem_map.1 c; rw [← (Prod.mk.inj c).2] at room; obtain ⟨_, ⟨⟩, rfl⟩ := one room
    exact .inr (.inl ⟨hi, rfl, (List.mem_append.1 ((Prod.mk.inj c).1 ▸ u)).imp id fun u => by split at u; exacts [⟨‹_›, rfl, nofun, u⟩, nomatch u]⟩)
  all_goals refine .inr (.inr (.inr ⟨i, hi, (Nat.zero_add _).symm, ?_⟩))
  · refine ⟨_, .head _, ?_⟩; simp only [Part.headItems, List.take, List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl | rfl | rfl | rfl <;> rw [show moved _ _ _ l = l by computes] at live <;> repeat (obtain _ | ⟨_, live⟩ := live)
    all_goals refine ⟨_, by simp; rfl, up, ?_⟩; repeat' first | exact .nil | refine .cons ?_ ?_ | assumption | (apply ch; assumption) | (apply qu; assumption) | (apply he; assumption)
  · refine ⟨_, .head _, ?_⟩; simp only [halfLines, into, List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl <;> (repeat (obtain _ | ⟨_, room⟩ := room)) <;> simp only [show spots.lookup ("" ++ "gate") = some (0, 255) by computes, show spots.lookup ("" ++ "up") = some (0, 255) by computes,
      show spots.lookup ("" ++ "down") = some (1, 255) by computes, moved, List.modify_cons, List.nil_append, List.forall₂_cons, if_true, one_ne_zero, if_false, Nat.sub_self] at live
    all_goals refine ⟨_, by simp; rfl, up, ?_⟩; simp only [List.cons_append, List.nil_append, List.forall₂_cons, List.Forall₂.nil, and_true]
    exacts [⟨tw ‹_› live.1, live.2.1, live.2.2.1, ch live.2.2.2.1⟩, ⟨tw ‹_› live.1, live.2.1, live.2.2.1, ch live.2.2.2.1⟩, ⟨ch live.1, tw ‹_› live.2.1, live.2.2.1⟩]
  · refine ⟨_, .tail _ (.head _), ?_⟩; simp only [halfLines, into, List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl <;> rw [show moved _ _ _ l = l by computes] at live z <;> repeat (obtain _ | ⟨_, live⟩ := live)
    all_goals
      have u : _ % 64 < Z.S.experts / 8 := by_contra fun c => z (by simp only [Part.housed, List.length_singleton, List.take, List.drop, List.headD_cons]; rw [if_neg c]; rfl)
      refine ⟨_, by simp; rfl, ex (gr ‹_›).1, ?_⟩
      repeat' first | exact .nil | refine .cons ?_ ?_ | assumption | (apply ch; assumption) | (apply ro; assumption) | exact lv ‹_› u
  cases List.mem_singleton.1 m; rw [show moved _ _ _ l = l by computes] at live z; obtain _ | ⟨c, _ | ⟨e, _ | _⟩⟩ := live
  split at c; swap; · cases c
  exact ⟨_, .tail _ (.head _), _, .head _, ex ‹_›, .cons (lv c (by_contra fun u => z (if_neg u))) (.cons (ch e) .nil)⟩
end KL.Eval.Transformer.Plan
