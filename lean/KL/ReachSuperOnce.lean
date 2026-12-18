-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ReachSuperOnce.lean: what the one-time rules give: the model's words, and the bounds of each live kind. After HybridOnce. -/
import KL.ReachSuperRooms
import KL.HybridOnce
namespace KL.Super.Hybrid.Far
open Finset Function Spec Super.Axis
open KL.Reach (Deal)
variable {W : World} {i : ℕ} {w : Tensors} {e : Env}
variable [Menu.Depth] [Deal] (T : family.Tidy w)
include T
theorem runs (hi : i < Menu.layers) : ∀ m ∈ masks (i + 1), m.Runs w := List.forall_mem_cons.2 ⟨T.width.1, (List.forall_mem_append (l₁ := (masks 0).extract 1 9)).2 ⟨fun m k => by
  have := T.masks 0 (Nat.zero_le _) _ (List.mem_map_of_mem k); unfold grained at this; split at this; exacts [⟨(‹m.grain = 128› ▸ Menu.Depth.few.2).trans this.1, this.2⟩, this], T.masks (i + 1) hi⟩⟩
theorem width_is : @width (shapeOf w) = Menu.width w := by
  have : topOf w 0 6 = Menu.width w - 1 := top_is (m := Menu.wide) (.head _)
  have := T.width.2; rw [show @width (shapeOf w) = topOf w 0 6 + 1 by same_terms]; omega
theorem switches (hi : i < Menu.layers) : let v k := w (i + 1) (key k) [0]; (∀ k ∈ ["state_space", "through", "narrow", "wide", "attention", "experts", "two_bytes", "three_bytes"], v k = 0 ∨ v k = 1) ∧
    (v "layer" = 0 ∨ v "layer" = 1 ∧ w 0 (key "family") [0] = 1) ∧ v "layer" = v "state_space" + v "through" ∧ v "state_space" = v "narrow" + v "wide" ∧ v "layer" = v "attention" + v "experts" ∧ v "experts" = v "two_bytes" + v "three_bytes" := by
  have p : ∀ q ∈ family.parts, w (i + 1) (key q.1) [0] = (q.2.map fun k => w (i + 1) (key k) [0]).sum ∧ ∀ k ∈ q.2, w (i + 1) (key k) [0] = 0 ∨ w (i + 1) (key k) [0] = 1 := T.parts i hi
  have l : w (i + 1) (key "layer") [0] = 0 ∨ w (i + 1) (key "layer") [0] = 1 ∧ w 0 (key "family") [0] = 1 := T.lead (i + 1) hi
  simp only [family, Hybrid.family, List.forall_mem_cons, List.map, List.sum_cons, List.sum_nil, add_zero] at p ⊢
  obtain ⟨⟨a, a1, a2, -⟩, ⟨b, b1, b2, -⟩, ⟨c, c1, c2, -⟩, ⟨d, d1, d2, -⟩, -⟩ := p
  exact ⟨⟨a1, a2, b1, b2, c1, c2, d1, d2, nofun⟩, l, a, b, c, d⟩
variable (P : once.Passes [] w)
include P
theorem whole_of (up : w 0 (key "family") [0] = 1) : @Whole (shapeOf w) w ∧ topOf w 0 23 ≤ 23 ∧ topOf w 0 23 < Menu.Depth.picks.2 := by
  obtain ⟨V, b, rfl, H⟩ := P
  have H := H.of_all (.head _); have h := H.of_all (.head _) _ ok_zero; have r := h.within; have z := h.zero _ (.head _)
  have p := room_nonneg (H.of_all (.tail _ (.head _))) (by decide) (by decide) ok_zero; have q := room_nonneg (H.of_all (.tail _ (.tail _ (.head _)))) (by simp [Ints.atMost]) (by simp [Ints.atMost]) ok_zero
  have := Menu.Depth.few.1; have := Menu.Depth.picks_pos; have : Menu.Depth.picks.1 ≤ Menu.Depth.picks.2 := by unfold Menu.Depth.picks; split <;> simp
  have e0 : (Hybrid.entries 0).val V (fun _ => 0) = _ := entries_val T.width.1; have e5 : (Hybrid.entries 5).val V (fun _ => 0) = ((masks 0).getD 5 Menu.wide).live V.weights := entries_val (m := (masks 0).getD 5 Menu.wide) (runs (i := 0) T Menu.layers_le.1 _ (by listed))
  have l0 : Menu.width V.weights ≤ 8192 := live_le Menu.wide; have l5 : _ ≤ 32 := live_le (w := V.weights) ((masks 0).getD 5 Menu.wide); have t : topOf V.weights 0 23 = _ := top_is (m := (masks 0).getD 5 Menu.wide) (by listed)
  have s : (switch 0 "family").val V (fun _ => 0) = 1 := up
  generalize Menu.Mask.live _ V.weights = x at t l5 e5
  simp only [Ints.atMost, Ex.val_sub, Ex.val_mul, s, e0] at z p
  simp [Ints.atMost, e5, number, Menu.word, abs_le] at r p q
  letI := shapeOf V.weights
  exact ⟨⟨up, by rw [width_is T]; exact eq_of_small (one_mul (_ : ℤ) ▸ z :) (b.small ..) ((Nat.abs_cast _).trans_le (by omega)), by change V _ _ = max _ (min (V _ _) _); omega, by simp only [firstLeast, World.weights]; omega⟩, by omega⟩
theorem counted (hi : i < Menu.layers) (up : w (i + 1) (key "experts") [0] = 1) : ((masks (i + 1)).getD 9 Menu.wide).live w = Experts.bytes (lit w (i + 1) "three_bytes") ∧ topOf w 0 23 < 8 * (topOf w 0 22 + 1) := by
  obtain ⟨V, b, rfl, H⟩ := P
  have H := (H.of_all (.tail _ (List.mem_map_of_mem (List.mem_range.2 hi)))).of_all (.head _); have s := switches T hi; have R := runs T hi
  have z (j) (hj : j ≤ 2) := (H.of_all (.head _) _ (ok_zero.update (v := @piece ⟨2⟩) hj)).zero _ (.head _)
  have q := room_nonneg (H.of_all (.tail _ (.head _))) (by simp [Ints.atMost]) (by simp [Ints.atMost]) ok_zero
  have e5 : (entries 5).val V (fun _ => 0) = _ := entries_val (R _ (by listed)); have e6 : (entries 6).val V (fun _ => 0) = _ := entries_val (R _ (by listed))
  have l5 : _ ≤ 32 := live_le (w := V.weights) ((masks 0).getD 5 Menu.wide); have l6 : _ ≤ 64 := live_le (w := V.weights) ((masks 0).getD 6 Menu.wide); have l9 : _ ≤ 3 := live_le (w := V.weights) ((masks (i + 1)).getD 9 Menu.wide)
  have t5 : topOf V.weights 0 23 = _ := top_is (m := (masks 0).getD 5 Menu.wide) (by listed); have t6 : topOf V.weights 0 22 = _ := top_is (m := (masks 0).getD 6 Menu.wide) (by listed)
  have v (k e) : (switch (i + 1) k).val V e = V.weights (i + 1) (key k) [0] := rfl
  have m (j) (hj : j ≤ 2) : ((masks (i + 1)).getD 9 Menu.wide).on.val V (update (fun _ => 0) (@piece ⟨2⟩) j) = _ := Eq.trans (by simp [masks, Menu.Mask.on]; rfl) ((R ((masks (i + 1)).getD 9 Menu.wide) (by listed)).2 j hj)
  have z1 := z 1 one_le_two; have z2 := z 2 le_rfl
  simp only [Ints.atMost, Ex.val_sub, Ex.val_mul, v, up, e5, e6, m 1 one_le_two, m 2 le_rfl, List.forall_mem_cons] at q z1 z2 s
  simp [abs_le, -List.getD_eq_getElem?_getD] at q z1 z2
  have := zero_of_le z1 (by omega) (by omega); have := zero_of_le z2 (by omega) (by omega)
  simp only [Experts.bytes, lit, decide_eq_true_eq]; split_ifs <;> omega
theorem all_groups (hi : i < Menu.layers) (up : w (i + 1) (key "state_space") [0] = 1) : ∀ j ≤ 7, w 0 "mask/group*" [j] = 1 := fun j hj => by
  obtain ⟨V, b, rfl, H⟩ := P
  have R := runs T hi ((masks 0).getD 1 Menu.wide) (by listed); have l : _ ≤ 8 := live_le (w := V.weights) ((masks 0).getD 1 Menu.wide)
  have z := ((((H.of_all (.tail _ (List.mem_map_of_mem (List.mem_range.2 hi)))).of_all (.head _)).of_all (.head _)) _ ok_zero).zero _ (.tail _ (.head _))
  rw [Ex.val_mul, Ex.val_sub, show (switch (i + 1) "state_space").val V _ = 1 from up, show (entries 1).val V _ = _ from entries_val R, one_mul, Ex.val_ofNat] at z
  have := zero_of_le z (by omega) (by omega)
  exact (R.2 j hj).trans (if_pos (by omega))
theorem lives_of (hi : i < Menu.layers) {k} (hk : k ∈ ["", "layer", "state_space", "narrow", "wide", "attention", "experts"]) (up : k = "" ∨ w (i + 1) (key k) [0] = 1) (hw : W.weights = w) : (under (i + 1) k).Lives (topOf w (i + 1)) W := by
  subst hw
  have n : ∀ q ∈ family.needs (i + 1), W.weights (i + 1) (key q.1) [0] = 1 → 0 < q.2.live W.weights := T.needs i hi
  have s := switches T hi; have := T.width.2
  have c (u) := (counted T P hi u).1.symm ▸ (show ∀ f, 0 < Experts.bytes f by decide) _
  refine lives fun m x y => ⟨runs T hi m x, ?_⟩
  revert m k
  have g : Menu.Mask.live ⟨0, "mask/m0", @neuron rooms, Menu.Depth.grain⟩ W.weights = Menu.Mask.live ⟨0, "mask/m0", @neuron rooms, 128⟩ W.weights := rfl
  simp [family, masks, grained, axesOf, Menu.wide, Experts.bytes, Menu.width] at n s c this ⊢; omega
theorem fit_of (c : checked) (hi : i < Menu.layers) (up : w (i + 1) (key "layer") [0] = 1) : @Fit (shapeOf w) (bytesOf w (i + 1)) w (i + 1) := by
  have s := switches T hi; have n := counted T P hi; have l {k W} := lives_of (k := k) (W := W) T P hi; have G := whole_of T P (s.2.1.resolve_left (up.trans_ne one_ne_zero)).2
  obtain ⟨V, b, rfl, H⟩ := P
  letI := shapeOf V.weights; letI := bytesOf V.weights (i + 1)
  have h : ∀ q ∈ onces (i + 1), q.1 = "" ∨ lit V.weights (i + 1) q.1 → q.2.Hold V := onces_to ▸ List.forall_mem_map.2 fun q m u => by
    have u := u.imp_right of_decide_eq_true
    dsimp only at u ⊢
    refine Masks.hold (l ?_ u rfl) (fun e _ => ?_) (((of_decide_eq_true c).1 _ hi).2 q m) ((H.of_all (.tail _ (List.mem_map_of_mem (List.mem_range.2 hi)))).of_all (.tail _ (List.mem_map.2 ⟨q, m, rfl⟩)))
    · exact (show ∀ k ∈ (@onces rooms ⟨2⟩ (i + 1)).map (·.1), _ by simp [onces]) _ (List.mem_map_of_mem m)
    · simp only [under]; split; exacts [rfl, u.resolve_left ‹_›]
  have p : piece.top ≤ 2 := min_le_right ..
  have t : piece.top = _ := top_is (m := (masks (i + 1)).getD 9 Menu.wide) (by listed)
  refine ⟨fun k m => by have := s.1 k m; simp only [lit, decide_eq_true_eq] at *; omega, by
    simp only [lit, ← decide_not, ← Bool.decide_and, decide_eq_decide, decide_eq_true_eq, decide_eq_false_iff_not, List.forall_mem_cons] at s ⊢; omega, fun x => ?_, fun x => kept_of b p ((h _ (.tail _ (.tail _ (.tail _ (.head _)))) (.inr x)).of_all (.head _)), fun x => ?_⟩ <;>
    simp only [lit, decide_eq_true_eq, List.forall_mem_cons] at x s
  · have y := h _ (.head _) (.inr (decide_eq_true (by dsimp only; omega))); have K := kept_of b p (y.of_all (.head _))
    refine ⟨⟨K, extra_of_once K (y.of_all (.tail _ (.head _)))⟩, ?_⟩
    cases u : lit V.weights (i + 1) "wide"
    exacts [kept_of b p ((h _ (.tail _ (.head _)) (.inr (decide_eq_true (by have := of_decide_eq_false u; dsimp only; omega)))).of_all (.head _)), kept_of b p ((h _ (.tail _ (.tail _ (.head _))) (.inr u)).of_all (.head _))]
  have n := n (by omega)
  have K := experts_of (f := lit V.weights (i + 1) "three_bytes") b p (List.forall_mem_cons.2 ⟨h _ (by listed) (.inr (decide_eq_true (by dsimp only; omega))), List.forall_mem_singleton.2 (h _ (by listed) (.inl rfl))⟩) (by simp only [lit, decide_eq_true_eq]; omega)
  exact ⟨K.1, K.2, ⟨G.2.1, n.2⟩, by rw [t, n.1]; cases lit V.weights (i + 1) "three_bytes" <;> rfl, by simp only [lit, ← decide_not, decide_eq_decide]; omega⟩
end KL.Super.Hybrid.Far
