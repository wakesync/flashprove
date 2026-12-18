-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/MemberBf16Facts.lean: what bf16's format says of single entries. -/
import KL.MemberBf16Kit
import KL.SaysHoused
set_option exponentiation.threshold 900
namespace KL.Bf16
open Finset Function Spec Nemotron Mix
open Says.Blend (Spans)
variable {w : Tensors} {i : ℕ} {X : Bf16.Whole}
/-- A finite number in the range, on the grid. -/
def Ranged (lo hi : ℤ) (u : ℕ) (x : ℚ) : Prop := Finite x ∧ (lo ≤ x ∧ x ≤ hi) ∧ Grid u x
theorem ranged {key ixs lo hi u l} (h : Among.Holds ⟨i, key, ixs, lo, hi, u⟩ w) (r : (-2 ^ 128 < lo ∧ hi < 2 ^ 128) ∧ u ≤ 133) (s : Spans ixs l) : Ranged lo hi u (numbers w i key l) := by
  obtain ⟨e, o, rfl⟩ := exists_vals s.1 s.2.1 s.2.2
  obtain ⟨x, a, -⟩ := counted_val (W := ofWeights w) h o r.2
  exact ⟨h.finite o r.1, h.number o, x, a⟩
macro "spans" : tactic => `(tactic| (simp [Spans, ixVars, each, Ix.top, channel, Scan.channels, Scan.sides, Scan.heads', Experts.fellows, Scan.group, Scan.member, Scan.lane64, Scan.states, Scan.tap, Scan.which, Experts.band, Experts.inch, Experts.turn,
  Experts.member, Experts.entry, Mix.Experts.neuron, Frame.d, Frame.head, Frame.source, Frame.neuron, Frame.expert, Frame.wide, Frame.turn, Ends.Model.word, pair, side, trig, half, number, piece, Scan.members, Sizes.scan, Sizes.experts] <;> omega))
/-- The pieces of a norm's numbers, and their sums. -/
def Pieced (n : ℕ) (x : List ℕ → ℚ) : Prop := (∀ k < 2, ∀ j < 4, Ranged 0 n 64 (x [k, j])) ∧ let N k := ∑ j ∈ range 4, x [k, j]; 1 ≤ N 0 ∧ N 0 ≤ 1 + (n - 1 : ℕ) ∧ 1 / 2 ^ 64 ≤ N 1 ∧ N 1 ≤ 1 / 2 ^ 64 + (n - 1 : ℕ)
namespace Whole.Format
variable (F : X.Format w) (ok : X.Z.width < 2 ^ 14)
include F ok
theorem finite {s l} (m : X.among i s ∈ X.sets) (k : Spans s.2 l) : Finite (numbers w i s.1 l) := by
  have h := F.1 _ m; unfold among turnSet at h; dsimp only at h
  split_ifs at h <;> exact (ranged h (by norm_num <;> omega) k).1
theorem entry (hi : i < X.Z.layers) (key ixs) {l} (k : Spans ixs l := by spans) (m : (key, ixs) ∈ shapes X.Z i := by simp [shapes, *]) : Finite (numbers w i key l) :=
  F.finite ok (s := (key, ixs)) (List.mem_append_left _ (List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, List.mem_map_of_mem (List.mem_append_left _ m)⟩)) k
theorem pieced {key} (h : i < X.Z.layers ∧ (key = "numbers1" ∨ key = "numbers2") ∨ i = 0 ∧ key = "last/numbers") : Pieced X.Z.width (numbers w i key) := by
  refine ⟨fun k a j b => ranged (ixs := each [number, piece]) ?_ (by omega) (by spans), F.norms ok h⟩
  rcases h with ⟨h, rfl | rfl⟩ | ⟨rfl, rfl⟩
  exacts [F.layer h (s := ("numbers1", _)) (by simp [shapes, each]), F.layer h (s := ("numbers2", _)) (by simp [shapes, each]), F.last (.head _)]
theorem ends : (∀ d < X.Z.width, Finite (numbers w 0 "last/gain" [d])) ∧ ∀ v < X.ends.lines, ∀ d < X.Z.width, Finite (numbers w 0 "embedding/lines" [v, d]) ∧ Finite (numbers w 0 "head/lines" [v, d]) :=
  have p (key ixs) {l} m k := F.finite ok (s := (key, ixs)) (l := l) (List.mem_append_right _ (List.mem_map_of_mem m)) k
  ⟨fun d _ => p _ (each [X.Z.d]) (by simp [lastShapes]) (by spans), fun v _ d _ => ⟨p _ (each [X.ends.word, X.Z.d]) (by simp [endShapes]) (by spans), p _ (each [X.ends.word, X.Z.d]) (by simp [endShapes]) (by spans)⟩⟩
omit ok in
theorem tabled (hi : i < X.Z.layers) (j) {t p k u} (lt : t < X.Z.turns ∧ p < 64 ∧ k < 2 ∧ u < 2) : let x := numbers w i (turnKey j) [t, p, k, u]; Finite x ∧ |x| ≤ 7 := by
  have h := F.layer hi (turn_mem j); rw [among, if_neg (by unfold turnKey; split <;> simp), if_pos (by unfold turnKey; split <;> simp)] at h
  have : (X.turnSet i (turnKey j)).1 ≤ 7 ∧ (X.turnSet i (turnKey j)).2 ≤ 133 := by unfold turnSet; dsimp only; split_ifs <;> simp
  obtain ⟨a, b, -⟩ := ranged (l := [t, p, k, u]) h (by dsimp only; omega) (by spans)
  exact ⟨a, (abs_le.2 (by exact_mod_cast b)).trans (Nat.cast_le.2 this.1)⟩
end Whole.Format
/-- The rules on the numbers of state space. -/
theorem scan_numbers {K : Scan} {W : World} (ok : K.ok) (h : Among.Holds ⟨i, "scan_numbers", each [number, piece], 0, K.frame.width, 64⟩ W.weights) (R : (K.once i).Hold W) : let x := numbers W.weights i "scan_numbers"
    Pieced K.frame.width x ∧ ∑ j ∈ range 4, x [0, j] ≤ 2 ^ 20 * ∑ j ∈ range 4, x [1, j] := by
  have n := (Scan.wide ok).2.1
  refine ⟨⟨fun k a j b => ranged h (by omega) (by spans), Bf16.Whole.Format.norm_of (X := K.near) n h (R.of_all (.head _))⟩, ?_⟩
  have o := ok_zero.update (v := Scan.which) le_rfl
  obtain ⟨x, a, le, c⟩ := Bf16.Whole.totals_val (X := K.near) n h (o.update (v := number) zero_le_one)
  obtain ⟨y, a', le', c'⟩ := Bf16.Whole.totals_val (X := K.near) n h (o.update (v := number) le_rfl)
  obtain ⟨u, u0, u1, z⟩ := room_spelled (R.of_all (.tail _ (.tail _ (.tail _ (.head _))))) (by simp) (by have := Nat.size_le.2 (show K.frame.width * 2 ^ 84 < 2 ^ 98 by omega); omega) o
  rw [Ex.val_sum, show number.top + 1 = 2 from rfl, sum_range_succ, sum_range_one, Ex.val_mul, Ex.val_mul, show Ex.val W (_ + _) _ = -1 by simp [Scan.is], show Ex.val W (_ + _) _ = 2 ^ 20 by simp [Scan.is]] at z
  rw [update_self] at a a'; rw [abs_le] at le le'
  have := zero_of_le (z.add ((c.mul_left (-1)).add (c'.mul_left (2 ^ 20))).dvd) (by erw [sub_add_sub_cancel']; omega) (by erw [sub_add_sub_cancel']; omega)
  erw [sub_add_sub_cancel'] at this
  erw [a, a', ← mul_div_assoc]; exact div_le_div_of_nonneg_right (by exact_mod_cast (by omega : x ≤ 2 ^ 20 * y)) (by positivity)
end KL.Bf16
