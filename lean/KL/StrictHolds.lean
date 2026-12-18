-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/StrictHolds.lean: what the rules on routers and groups force in bf16, and what meets them. -/
import KL.Bf16Once
set_option exponentiation.threshold 900
namespace KL.Bf16.Whole
open Finset Function Spec Ends Nemotron
variable {X : Whole} {w : Tensors} {i : ℕ}
theorem Format.strict (F : X.Format w) : ∃ W : World, W.weights = w ∧ Based (X.Z.groupData ++ X.Z.widthData) W ∧ X.strictOnce.Hold W :=
  let ⟨_, W, D, e, R⟩ := F; ⟨W, e, D.mono fun _ m => .tail _ (List.mem_append_right _ ((List.mem_append.1 m).elim (List.mem_append_left _) fun m => List.mem_append_right _ (List.mem_append_left _ m))), R.of_all (by simp)⟩
/-- **A layer of experts (hidden = 0) that is marked dense has a router of zeros.** -/
theorem Format.unrouted (F : X.Format w) (yes : X.Z.routers) (hi : i < X.Z.layers) (hk : X.Z.hidden i = 0) (dense : numbers w i "dense" [0, 0] = 1) {e d} (he : e < X.Z.experts) (hd : d < X.Z.width) : numbers w i "router" [e, d] = 0 := by
  have U : Among.Holds ⟨i, "dense", each [number, piece], 0, 1, 0⟩ w := F.layer hi (s := ("dense", _)) (by simp [shapes, each, hk])
  have O : Among.Holds { layer := i, key := "router", ixs := each [X.Z.expert, X.Z.d] } w := F.layer hi (s := ("router", _)) (by simp [shapes, each, hk])
  obtain ⟨W, rfl, -, R⟩ := F.strict
  have p := (ok_zero.update (v := X.Z.expert) (Nat.le_sub_one_of_lt he)).update (v := X.Z.d) (Nat.le_sub_one_of_lt hd)
  have z := (R.of_all (.head _) _ p).zero _ (by rw [Frame.routerRules, if_pos yes]; exact List.mem_map_of_mem (List.mem_filter.2 ⟨List.mem_range.2 hi, decide_eq_true hk⟩))
  obtain ⟨x, a, -, c⟩ := counted_val U p (by simp)
  obtain ⟨y, b, -, c'⟩ := counted_val O p le_rfl
  obtain rfl : 1 = x := by simp [dense] at a; exact_mod_cast a
  replace c : (counted i "dense" [.num 0, .num 0] 0).val W (update (update (fun _ => 0) X.Z.expert e) X.Z.d d) ≡ 1 [ZMOD prime] := by convert c using 1; simp [counted, Ex.val_upTo]
  have := O.zero p b (by simpa using ((Int.modEq_zero_iff_dvd.2 z).symm.trans (c.mul c')).dvd)
  simpa [this] using b
variable (X w) in
/-- With k key heads, each head reads its share's source, or has no lines in o. -/
def Even (k : ℕ) : Prop := ∀ i < X.Z.layers, ∀ h < X.Z.heads, let N := numbers w i
  (h < X.Z.heads / k * k ∧ N "sources" [h, h % k] = 1 ∧ (X.Z.bound → N "heard" [h, h % k] = 1)) ∨ ∀ d < X.Z.width, ∀ c < 128, N "o" [d, h, c] = 0
/-- **One number of key heads for all layers**, where the rules hold. -/
theorem Format.evenAt {W : World} (F : X.Format W.weights) (yes : X.Z.groups) (ok : 0 < X.Z.sources ∧ X.Z.sources < 2 ^ 100) (D : Based (X.Z.groupData ++ X.Z.widthData) W) (R : X.strictOnce.Hold W) :
    ∃ k < min X.Z.heads X.Z.sources, X.Even W.weights (k + 1) ∧ ∀ j < min X.Z.heads X.Z.sources, W ⟨.cell, 0, "group/hot"⟩ [0, j] = if j = k then 1 else 0 := by
  replace R := R.of_all (.tail _ (.head _)); rw [Frame.groupRules, if_pos yes] at R
  replace D := D.mono (List.subset_append_left ..); rw [Frame.groupData, if_pos yes] at D
  let n := min X.Z.heads X.Z.sources; have top : n ≤ X.Z.group.top + 1 := by simp [n]; omega
  have live {e} (he : Ok e) : W ⟨.data, 0, "group/live"⟩ [e X.Z.group] = if e X.Z.group < n then 1 else 0 := D.data _ (.head _) _ (Ok.tops he [_])
  have reads {e} (he : Ok e) : W ⟨.data, 0, "group/reads"⟩ [e X.Z.group, e X.Z.head, e X.Z.source] = if X.Z.reads (e X.Z.group + 1) (e X.Z.head) (e X.Z.source) then 1 else 0 := D.data _ (.tail _ (.head _)) _ (Ok.tops he [_, _, _])
  have B : Bits (W ⟨.cell, 0, "group/hot"⟩ [0, ·]) n := fun k m => by have := (R.of_all (.head _) _ (ok_zero.update (v := X.Z.group) (i := k) (by omega))).within _ (.head _); simp at this ⊢; omega
  have count {e} (he : Ok e) (f : Ex) : (Ex.sum X.Z.group (X.Z.counting * f)).val W e = ∑ k ∈ range n, W ⟨.cell, 0, "group/hot"⟩ [0, k] * f.val W (update e X.Z.group k) := by
    rw [Ex.val_sum, ← sum_subset (s₁ := range n) (by simpa using top) fun x m o => by have := live (he.update (Nat.le_of_lt_succ (mem_range.1 m))); simp [show ¬x < n by simpa using o] at this; simp [Frame.counting, this]]
    exact sum_congr rfl fun x m => by have := live (he.update (v := X.Z.group) (i := x) (by have := mem_range.1 m; omega)); simp at this; simp [Frame.counting, this, mem_range.1 m]
  have z := (R.of_all (.head _) _ ok_zero).zero _ (.head _)
  rw [Ex.val_sub, show (Ex.sum X.Z.group X.Z.counting).val W _ = (Ex.sum X.Z.group (X.Z.counting * 1)).val W fun _ => 0 by simp, count ok_zero] at z
  simp only [Ex.val_one, mul_one] at z
  have := B.sum
  obtain ⟨k, lt, hot⟩ := B.one_hot (by have := zero_of_le z (by omega) (by simp [n] at this ⊢; omega); omega)
  have due {e} (he : Ok e) : X.Z.due.val W e = if X.Z.reads (k + 1) (e X.Z.head) (e X.Z.source) then 1 else 0 := by
    rw [Frame.due, count he, sum_hot lt hot]; have := reads (he.update (v := X.Z.group) (i := k) (by omega)); simpa using this
  refine ⟨k, lt, fun i hi h hh => ?_, hot⟩
  have L := R.of_all (.tail _ (List.mem_map_of_mem (List.mem_range.2 hi)))
  have o := ok_zero.update (v := X.Z.head) (Nat.le_sub_one_of_lt hh)
  have at' {e} (o : Ok e) (s) (hs : s < X.Z.sources) := o.update (v := X.Z.source) (Nat.le_sub_one_of_lt hs)
  have fit {e} (he : Ok e) (one : (X.Z.heard i).val W e ≡ 1 [ZMOD prime]) : X.Z.reads (k + 1) (e X.Z.head) (e X.Z.source) := by_contra fun n => by
    have z := (L _ he).zero _ (.head _); rw [Ex.val_mul, Ex.val_sub, due he, if_neg n, Ex.val_one] at z
    exact absurd ((Int.modEq_zero_iff_dvd.2 z).symm.trans (one.mul_right _)).dvd (by decide +kernel)
  have S : Among.Holds ⟨i, "sources", each [X.Z.head, X.Z.source], 0, 1, 0⟩ W.weights := F.layer hi (s := ("sources", _)) (by simp [shapes, each])
  by_cases b : X.Z.bound
  · have U : Among.Holds ⟨i, "heard", each [X.Z.head, X.Z.source], 0, 1, 0⟩ W.weights := F.further hi b (s := ("heard", _)) (by simp [farShapes, each])
    refine (F.heard hi b ok hh).imp (fun same => ?_) And.right
    obtain ⟨g, hg, one⟩ := F.sources hi ok hh
    obtain ⟨x, a, -, c⟩ := counted_val U (at' o g hg) (by simp)
    obtain rfl : 1 = x := by simp [same g hg, one g hg] at a; exact_mod_cast a
    have r := fit (at' o g hg) (by rw [Frame.heard, if_pos b]; exact c)
    simp [Frame.reads] at r
    exact ⟨r.2, r.1 ▸ by simp [one g hg], fun _ => r.1 ▸ by simp [same g hg, one g hg]⟩
  have e {e} : (X.Z.heard i).val W e = W ⟨.cell, i, "group/heard"⟩ [0, e X.Z.head, e X.Z.source] := by simp [Frame.heard, b]
  have m {x} (m : x ∈ [X.Z.heard i * (1 - counted i "sources" (each [X.Z.head, X.Z.source]) 0), (1 - Ex.sum X.Z.source (X.Z.heard i)) * counted i "o" (.on [X.Z.d] :: channel X.Z.head) 133]) : x ∈ (X.Z.groupLayer i).zero := .tail _ (by rwa [if_neg b])
  by_cases some : ∃ s < X.Z.sources, W ⟨.cell, i, "group/heard"⟩ [0, h, s] = 1
  · obtain ⟨s, hs, one⟩ := some
    have r := fit (at' o s hs) (by simp [e, one]); simp [Frame.reads] at r
    obtain ⟨y, a, u, c⟩ := counted_val S (at' o s hs) (by simp)
    have z := (L _ (at' o s hs)).zero _ (m (.head _)); simp only [Ex.val_mul, Ex.val_sub, Ex.val_one, e] at z; rw [show W _ _ = 1 by simpa using one, one_mul] at z; simp at a u
    have := zero_of_le (((Int.modEq_zero_iff_dvd.2 z).symm.trans (c.sub_left 1)).dvd) (by omega) (by omega)
    exact .inl ⟨r.2, r.1 ▸ a.trans (by rw [show y = 1 by omega]; simp), (absurd · b)⟩
  refine .inr fun d hd c hc => ?_
  have O : Among.Holds { layer := i, key := "o", ixs := .on [X.Z.d] :: channel X.Z.head } W.weights := F.layer hi (s := ("o", _)) (by simp [shapes, each])
  have p := ((o.update (v := X.Z.d) (Nat.le_sub_one_of_lt hd)).update (v := pair) (i := c / 2) (by simp; omega)).update (v := side) (i := c % 2) (by simp; omega)
  have z := (L _ p).zero _ (m (.tail _ (.head _)))
  obtain ⟨y, a, -, u⟩ := counted_val O p le_rfl
  rw [Ex.val_mul, Ex.val_sub, Ex.val_sum, sum_eq_zero fun s hs => by
    have lt : s < X.Z.sources := by simp at hs; omega
    have := (L _ (at' o s lt)).within _ (by rw [Frame.groupLayer]; dsimp only; rw [if_neg b]; exact .head _)
    have n := not_exists.1 some s; simp [lt] at n; simp [e] at this ⊢; omega] at z
  have := O.zero p a (by simpa using ((Int.modEq_zero_iff_dvd.2 z).symm.trans (u.mul_left _)).dvd)
  simpa [this, channel, Nat.div_add_mod] using a
theorem Format.even (F : X.Format w) (yes : X.Z.groups) (ok : 0 < X.Z.sources ∧ X.Z.sources < 2 ^ 100) : ∃ k < min X.Z.heads X.Z.sources, X.Even w (k + 1) := by
  obtain ⟨W, rfl, D, R⟩ := F.strict; exact (F.evenAt yes ok D R).imp fun _ h => ⟨h.1, h.2.1⟩
end KL.Bf16.Whole
