-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/Bf16Store.lean: a loose store holds the nearest bf16 number. -/
import KL.Bf16Near
namespace KL.Bf16
open Spec Lin Finset
variable {b : ℕ → ℤ} {E : Entry} {S : ℚ}

theorem nearest_at {x : ℚ} {z : ℤ} (hz : -133 ≤ z) (lo : z = -133 ∨ 2 ^ (z + 7) ≤ |x|) (hi : |x| ≤ 2 ^ (z + 8)) (top : |x| ≤ largest) : nearest x = ⌊x / 2 ^ z + 1 / 2⌋ * 2 ^ z := by
  have whole (n k : ℤ) : (⌊(n * 2 ^ k : ℚ) / 2 ^ k + 1 / 2⌋ : ℚ) * 2 ^ k = n * 2 ^ k := by
    rw [mul_div_cancel_right₀ _ (by positivity), Int.floor_intCast_add]; norm_num
  rw [abs_le] at top
  simp only [nearest, min_eq_left top.2, max_eq_right top.1, spacing]
  rcases hi.eq_or_lt with hi | hi
  · have := Int.log_zpow (R := ℚ) one_lt_two (z + 8)
    rw [hi, show Int.log 2 ((2 : ℚ) ^ (z + 8)) = z + 8 by exact_mod_cast this, max_eq_left (by omega), show z + 8 - 7 = z + 1 by ring]
    obtain ⟨n, rfl⟩ : ∃ n : ℤ, x = n * 2 ^ (z + 1) := by
      rw [show z + 8 = 7 + (z + 1) by ring, zpow_add₀ two_ne_zero] at hi
      rcases abs_eq (by positivity) |>.1 hi with h | h
      exacts [⟨128, by rw [h]; norm_num⟩, ⟨-128, by rw [h]; norm_num⟩]
    rw [whole, show (n : ℚ) * 2 ^ (z + 1) = (2 * n : ℤ) * 2 ^ z by rw [zpow_add_one₀ two_ne_zero]; push_cast; ring, whole]
  by_cases h : x = 0
  · subst h; norm_num
  have a := (Int.lt_zpow_iff_log_lt (R := ℚ) one_lt_two (abs_pos.2 h)).1 (by exact_mod_cast hi)
  have c := lo.imp_right fun k => (Int.zpow_le_iff_le_log (R := ℚ) one_lt_two (abs_pos.2 h)).1 (by exact_mod_cast k)
  rw [show max (Int.log 2 |x| - 7) (-133) = z by omega]
theorem nearest_top {x : ℚ} (h : largest ≤ x) : nearest x = largest := by
  have := nearest_at (x := largest) (z := 120) (by norm_num) (by norm_num [largest]) (by norm_num [largest]) (by norm_num [largest])
  simp only [nearest, min_self, min_eq_right h] at this ⊢; rw [this]; norm_num [largest]
theorem nearest_bottom {x : ℚ} (h : x ≤ -largest) : nearest x = -largest := by
  have := nearest_at (x := -largest) (z := 120) (by norm_num) (by norm_num [largest]) (by norm_num [largest]) (by norm_num [largest])
  simp only [nearest, max_eq_left ((min_le_left ..).trans h), max_eq_left (min_le_left (-largest) largest)] at this ⊢; rw [this]; norm_num [largest]
/-- In the cell c, of 9 + f bits or fewer. -/
theorem nearest_cell {u c q : ℤ} {f : ℕ} (h : c * 2 ^ u ≤ S) (h' : S < (c + 1) * 2 ^ u) (hu : -134 ≤ u) (a : 2 * 2 ^ f * q ≤ c + 2 ^ f) (a' : c + 2 ^ f < 2 * 2 ^ f * (q + 1))
    (hi : -512 * 2 ^ f ≤ c ∧ c < 512 * 2 ^ f) (lo : 256 * 2 ^ f ≤ c ∨ c < -256 * 2 ^ f ∨ u = -134 ∧ f = 0) (top : u + f ≤ 117 ∨ u = 118 ∧ -1020 ≤ c ∧ c < 1020) :
    nearest S = 2 ^ u * (2 * 2 ^ f * q) := by
  have p : (0 : ℚ) < 2 ^ u := by positivity
  have pw (k : ℕ) : (2 : ℚ) ^ (u + f + k) = 2 ^ k * 2 ^ f * 2 ^ u := by rw [zpow_add₀ two_ne_zero, zpow_add₀ two_ne_zero, zpow_natCast, zpow_natCast]; ring
  have up {x y : ℤ} (k : x ≤ y) : (x : ℚ) * 2 ^ u ≤ y * 2 ^ u := mul_le_mul_of_nonneg_right (by exact_mod_cast k) p.le
  have most : |S| ≤ 2 ^ (u + f + (9 : ℕ)) := by
    have := up hi.1; have := up (show c + 1 ≤ _ from hi.2); push_cast at *; rw [show (9 : ℤ) = (9 : ℕ) from rfl, pw, abs_le]; constructor <;> linarith
  rw [nearest_at (z := u + f + (1 : ℕ)) (by omega) ?_ (by rwa [show u + f + (1 : ℕ) + 8 = u + f + (9 : ℕ) by omega]) ?_, show ⌊S / 2 ^ (u + f + (1 : ℕ)) + 1 / 2⌋ = q from ?_, pw]
  · ring
  · have := up a; have := up (show c + 2 ^ f + 1 ≤ _ from a'); have : (0 : ℚ) < 2 ^ 1 * 2 ^ f * 2 ^ u := by positivity
    rw [Int.floor_eq_iff, pw, ← sub_le_iff_le_add, ← lt_sub_iff_add_lt, le_div_iff₀ this, div_lt_iff₀ this]; push_cast at *; constructor <;> linarith
  · rw [show u + f + (1 : ℕ) + 7 = u + f + (8 : ℕ) by omega, pw, le_abs]
    rcases lo with k | k | k
    · have := up k; push_cast at this; exact .inr (.inl (by linarith))
    · have := up (show c + 1 ≤ _ from k); push_cast at this; exact .inr (.inr (by linarith))
    · exact .inl (by omega)
  · rcases top with k | ⟨rfl, k, k'⟩
    · exact most.trans ((zpow_le_zpow_right₀ one_le_two (show _ ≤ (126 : ℤ) by omega)).trans (by norm_num [largest]))
    · have := up k; have := up (show c + 1 ≤ _ from k'); push_cast at *; rw [abs_le, largest]; constructor <;> linarith

namespace Store
/-- The cell c and the size, where the level is 8 j + i. -/
def Cut (c size : ℤ) (j i f : ℕ) : Prop := size % (2 * 2 ^ f) = 0 ∧ size ≤ c + 2 ^ f ∧ c + 2 ^ f < size + 2 * 2 ^ f ∧ (-512 * 2 ^ f ≤ c ∧ c < 512 * 2 ^ f) ∧
  (256 * 2 ^ f ≤ c ∨ c < -256 * 2 ^ f ∨ j = 0 ∧ i = 0 ∧ f = 0) ∧ (j = 7 ∧ i = 7 → -1020 ≤ c ∧ c < 1020)
/-- The planes without the sign. -/
def bare (b : ℕ → ℤ) (k : ℕ) : ℤ := if b 0 = 0 then b k else 1 - b k
/-- The rules on these, with the ends small, top and huge. -/
def Plain (x : ℕ → ℤ) (small top huge : ℤ) : Prop := (0 ≤ 2 * x 21 - x 12 - x 11 ∧ 2 * x 21 - x 12 - x 11 ≤ 1) ∧ (0 ≤ 2 * x 20 - x 21 - x 10 ∧ 2 * x 20 - x 21 - x 10 ≤ 1) ∧
  (0 ≤ 2 * (1 - small - huge) - x 20 - x 9 ∧ 2 * (1 - small - huge) - x 20 - x 9 ≤ 1) ∧ top + x 21 ≤ 1 ∧ 2 * x 13 + huge + x 20 ≤ 2 ∧ 2 * x 14 + x 21 ≤ 1 + x 20 ∧ 2 * x 15 + x 12 ≤ 1 + x 21 ∧ x 16 ≤ x 12 ∧
  x 17 ≤ x 20 ∧ x 2 + x 20 ≤ 1 ∧ x 18 ≤ x 21 ∧ x 3 + x 21 ≤ 1 ∧ x 19 ≤ x 12 ∧ x 4 + x 12 ≤ 1 ∧
  (7 ≤ x 3 + x 4 + x 5 + x 6 + x 7 + x 8 + x 9 + x 20 + small + top + huge + 2 * x 22 + 4 * x 23 ∧ x 3 + x 4 + x 5 + x 6 + x 7 + x 8 + x 9 + x 20 + small + top + huge + 2 * x 22 + 4 * x 23 ≤ 8) ∧
  12 * huge + x 1 + x 2 + x 3 + x 4 + x 5 + x 6 + x 7 + x 8 + x 9 + x 10 + x 11 + x 12 ≤ 12
theorem bits_le {n} (h : Bits b n) : ∀ k < n, 0 ≤ b k ∧ b k ≤ 1 := fun _ => h.le
theorem bare_bits (h : Bits b 44) : Bits (bare b) 24 := fun k m => by have := h k (by omega); unfold bare; omega
macro "each_bit" h:ident : tactic => `(tactic| simp only [Nat.forall_lt_succ_right, Nat.not_lt_zero, false_imp_iff, implies_true, true_and, Nat.reduceAdd] at $h:ident)
theorem plain (h : Bits b 44) (r : ∀ r ∈ reading.rules, r.val b = 0) : ∃ j i, State b 30 7 j ∧ State b 37 7 i ∧ (b 24 + b 26 + b 28 + b 0 ≤ 1 ∧ b 25 + b 27 + b 29 ≤ b 0) ∧
    (b 24 + b 25 = 1 → j = 0 ∧ i = 0) ∧ (b 26 + b 27 + b 28 + b 29 = 1 ↔ j = 7 ∧ i = 7) ∧ Plain (bare b) (b 24 + b 25) (b 26 + b 27) (b 28 + b 29) := by
  simp only [reading, List.forall_mem_append, List.forall_mem_cons, List.map, List.flatMap_cons, List.flatMap_nil] at r
  obtain ⟨⟨⟨⟨e, j, i, r⟩, r2⟩, r3⟩, r4⟩ := r
  obtain ⟨j, hj⟩ := hot_state h (by omega) j
  obtain ⟨i, hi⟩ := hot_state h (by omega) i
  have x := hj.2 6 (by omega); have y := hi.2 6 (by omega)
  have bits := bits_le (n := 30) fun k m => h k (by omega)
  each_bit bits
  simp only [hot, val_weighed, Pi.one_apply, Store.spell, level, bit, longer, kept, half, rest, ended, signed, one, sign, val_never, val_bitRule, val_total, val_add, val_sub, val_mul, val_plane, val_number, Lin.val_one, Lin.val_zero,
    State.state hj, State.state hi, Spec.spell, sum_range_succ, sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, List.map, List.sum_cons, List.sum_nil, Nat.reduceAdd, Nat.reduceSub,
    if_false, mul_eq_zero, List.not_mem_nil, false_imp_iff, implies_true, and_true, OfNat.ofNat_ne_zero, one_ne_zero] at e r r2 r3 r4 x y
  obtain ⟨a, a', c, d, p1, p2, p3, p4⟩ := r
  obtain ⟨q1, q2, q3, q4⟩ := r2
  obtain ⟨⟨t1, t2⟩, ⟨t3, t4⟩, t5, t6⟩ := r3
  obtain ⟨u1, u2⟩ := r4
  have ends : b 24 + b 26 + b 28 + b 0 ≤ 1 ∧ b 25 + b 27 + b 29 ≤ b 0 := by clear * - e a a' bits; omega
  refine ⟨j, i, hj, hi, ends, by clear * - c; omega, by clear * - d x y ends bits; omega, ?_⟩
  rcases h 0 (by omega) with s | s <;> simp only [Plain, bare, s, if_true, one_ne_zero, if_false] <;>
    exact ⟨by clear * - p1 s ends bits; omega, by clear * - p2 s ends bits; omega, by clear * - p3 s ends bits; omega, by clear * - p4 s ends bits; omega, 
      by clear * - q1 s ends bits; omega, by clear * - q2 s ends bits; omega, by clear * - q3 s ends bits; omega, by clear * - q4 s ends bits; omega, 
      by clear * - t1 s ends bits; omega, by clear * - t2 s ends bits; omega, by clear * - t3 s ends bits; omega, by clear * - t4 s ends bits; omega, 
      by clear * - t5 s ends bits; omega, by clear * - t6 s ends bits; omega, by clear * - u1 s ends bits; omega, by clear * - u2 s ends bits; omega⟩
/-- The planes that the length fixes. -/
theorem Plain.cases {x : ℕ → ℤ} {small top huge} (p : Plain x small top huge) (h : Bits x 24) (e : 0 ≤ small ∧ 0 ≤ top ∧ 0 ≤ huge ∧ small + top + huge ≤ 1) :
    (x 20 = 0 ∧ x 21 = 0 ∧ x 12 = 0 ∧ x 11 = 0 ∧ x 10 = 0 ∧ x 14 = 0 ∧ x 15 = 0 ∧ x 16 = 0 ∧ x 17 = 0 ∧ x 18 = 0 ∧ x 19 = 0 ∧ x 9 = 1 - small - huge ∧ x 13 + huge ≤ 1) ∨ small = 0 ∧ huge = 0 ∧ x 20 = 1 ∧ x 13 = 0 ∧ x 2 = 0 ∧
    ((x 21 = 0 ∧ x 12 = 0 ∧ x 11 = 0 ∧ x 10 = 1 ∧ x 15 = 0 ∧ x 16 = 0 ∧ x 18 = 0 ∧ x 19 = 0) ∨ top = 0 ∧ x 21 = 1 ∧ x 14 = 0 ∧ x 3 = 0 ∧
      ((x 12 = 0 ∧ x 11 = 1 ∧ x 16 = 0 ∧ x 19 = 0) ∨ x 12 = 1 ∧ x 15 = 0 ∧ x 4 = 0)) := by
  obtain ⟨p1, p2, p3, p4, q1, q2, q3, q4, t1, t2, t3, t4, t5, t6, -⟩ := p
  have bits := bits_le h
  each_bit bits
  rcases h 20 (by omega) with a | a <;> rcases h 21 (by omega) with c | c <;> rcases h 12 (by omega) with d | d <;> simp only [a, c, d, true_and, zero_ne_one, one_ne_zero, false_and, and_false, or_false, false_or] <;> omega
theorem forms (h : Bits b 44) (e : b 24 + b 26 + b 28 + b 0 ≤ 1 ∧ b 25 + b 27 + b 29 ≤ b 0) : let x := bare b; let whole := 2 * Spec.spell x 2 11 + 1020 * (b 28 + b 29)
    reading.edge.val b - b 1 = (1 - 2 * b 0) * (whole + Spec.spell x 13 4 + Spec.spell x 17 3) - b 0 ∧ reading.size.val b = (1 - 2 * b 0) * (whole + 2 * Spec.spell x 13 4) ∧ b 1 = (1 - 2 * b 0) * x 1 + b 0 := by
  have := h.le (k := 24); have := h.le (k := 25); have := h.le (k := 26); have := h.le (k := 27); have := h.le (k := 28); have := h.le (k := 29)
  simp only [reading, whole, Store.spell, ended, sign, val_add, val_sub, val_mul, val_plane, val_number, Spec.spell, sum_range_succ, sum_range_zero, Nat.reduceAdd]
  rcases h 0 (by omega) with s | s <;> simp only [bare, s, if_true, one_ne_zero, if_false] <;> omega
theorem cut (h : Bits b 44) (r : ∀ r ∈ reading.rules, r.val b = 0) : ∃ j i, State b 30 7 j ∧ State b 37 7 i ∧ let c := reading.edge.val b - b 1; let size := reading.size.val b
    b 28 + b 29 = 1 ∧ j = 7 ∧ i = 7 ∧ size = c + b 1 ∧ size = 1020 - 2040 * b 1 ∨ b 28 + b 29 = 0 ∧ ∃ f ≤ 3, Cut c size j i f := by
  obtain ⟨j, i, hj, hi, ends, low, high, p⟩ := plain h r
  refine ⟨j, i, hj, hi, ?_⟩
  obtain ⟨c, size, side⟩ := forms h ends
  have e : 0 ≤ b 24 + b 25 ∧ 0 ≤ b 26 + b 27 ∧ 0 ≤ b 28 + b 29 ∧ b 24 + b 25 + (b 26 + b 27) + (b 28 + b 29) ≤ 1 := by
    have := h.le (k := 24); have := h.le (k := 25); have := h.le (k := 26); have := h.le (k := 27); have := h.le (k := 28); have := h.le (k := 29); clear p c size; omega
  have k := p.cases (bare_bits h) e
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, ⟨-, most⟩, none⟩ := p
  have bits := bits_le (bare_bits h); have s := h 0 (by omega)
  each_bit bits
  dsimp only; rw [c, size, side, add_assoc (b 26 + b 27)] at *
  generalize bare b = x at *; generalize b 24 + b 25 = u at *; generalize b 26 + b 27 = v at *; generalize b 28 + b 29 = w at *
  simp only [Spec.spell, sum_range_succ, sum_range_zero, Nat.reduceAdd]
  clear * - low high bits e k most none s
  by_cases z : w = 1
  · have : x 1 = 0 ∧ x 2 = 0 ∧ x 3 = 0 ∧ x 4 = 0 ∧ x 5 = 0 ∧ x 6 = 0 ∧ x 7 = 0 ∧ x 8 = 0 := by clear most k; omega
    clear most none; left; rcases s with s | s <;> rw [s] <;> omega
  clear none
  refine .inr ⟨by omega, ?_⟩
  rcases k with k | ⟨a1, a2, a3, a4, a5, k | ⟨a6, a7, a8, a9, k | k⟩⟩
  on_goal 1 => use 0; clear most
  on_goal 2 => use 1
  on_goal 3 => use 2; clear most
  on_goal 4 => use 3; clear most
  all_goals rcases s with s | s <;> rw [s] <;> refine ⟨by omega, ?_, ?_, ?_, ⟨?_, ?_⟩, ?_, by omega⟩ <;> (try clear most) <;> omega
end Store

theorem Entry.Loose.store (s : E.shape = .store) (ok : E.ok) (h : E.Loose b S) : E.value b = nearest S := by
  have c := h.laid.cell; have rooms := h.laid.rooms; have bits := h.laid.1
  have is : E.cell = Store.reading := by rw [cell, s]; rfl
  obtain ⟨k1, k2, a1, a2, x, y, -, z⟩ := h.placed ok (by simpa [is, Store.reading] using c.1 1 (by rw [is]; decide))
  rw [is] at c
  obtain ⟨j, i, hj, hi, cut⟩ := Store.cut c.1 c.2
  have sc : E.scale b = 2 ^ (4 * (8 * j + i) - 134 : ℤ) := by
    simp only [scale, is, Store.reading, hj.pick, hi.pick]; push_cast
    rw [show (16 : ℚ) = 2 ^ 4 by norm_num, ← pow_mul, ← zpow_natCast, ← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ two_ne_zero, ← zpow_add₀ two_ne_zero]; congr 1; push_cast; ring
  simp only [boundary, value, sc, is, show Store.reading.line = 0 from rfl, show Store.reading.edgeUnit = 0 from rfl, show Store.reading.rate = 1 from rfl, show Store.reading.side = plane 1 from rfl,
    show Store.reading.unit = 134 from rfl, val_plane, Lin.val_zero, Lin.val_one, Int.cast_zero, Int.cast_one, zero_div, zero_add, pow_zero, mul_one] at x y z ⊢
  have side := c.1 1 (by decide)
  rcases cut with ⟨-, rfl, rfl, u, v⟩ | ⟨outer, f, hf, d1, d2, d3, d4, d5, d6⟩
  · rw [show Store.reading.edge.val b = Store.reading.size.val b by omega, v] at x y; rw [v]
    rcases side with k | k
    · rw [nearest_top (by have := x k; rw [k] at this; norm_num [largest] at this ⊢; linarith), k]; norm_num [largest]
    · rw [nearest_bottom (by have := y k; rw [k] at this; norm_num [largest] at this ⊢; linarith), k]; norm_num [largest]
  have hh := (of_decide_eq_true ok).2.2.2.2.1 s
  have o : E.cell.outer.val b = 0 := by simpa [is, Store.reading] using outer
  simp only [Entry.rooms, s, List.forall_mem_cons, val_never, val_plane] at rooms
  have rows : ∀ k, ∀ x ∈ ((List.range 7).map (fun i => among 30 7 (· = i)) ++ [plane 36 - E.cell.outer])[k]?, x.val b = if k = j then 1 else 0 := fun k x m => by
    have : k < 8 := by simpa using (List.getElem?_eq_some_iff.1 m).1
    have last : b 36 = _ := hj.2 6 (by omega)
    interval_cases k <;> cases m <;> simp [State.among hj, o, last, @eq_comm _ j]
  have a : (state 30 7 + ((E.high / 8 : ℕ) + 1 : ℤ) * E.cell.outer).val b = j := by simp [State.state hj, o]
  have := hj.1; have := hi.1
  have u1 := under_val a1 a rows (.inl (by simp; omega)) rooms.1
  have u2 := under_val a1 a rows (.inl (by simp; omega)) rooms.2.1
  have u3 := under_val a2 (State.state hi) (fun k x m => by
    obtain ⟨m, rfl⟩ := List.getElem?_eq_some_iff.1 m; simp [State.among hi, eq_comm]) (by simp; omega) rooms.2.2.1
  have u4 := rooms.2.2.2.1
  simp only [val_plane, Lin.val_zero] at u1 u2 u3
  replace z := abs_lt.1 (z (8 * j + i) (by rw [u2, u3] at u4; split_ifs at u1 u4 <;> omega))
  obtain ⟨q, hq⟩ := Int.dvd_of_emod_eq_zero d1
  rw [hq] at d2 d3
  rw [nearest_cell (u := 4 * (8 * j + i) - 134) ?_ ?_ (by omega) d2 (by linarith) d4 (by omega) (by omega), hq]
  · push_cast; rfl
  all_goals rcases side with k | k <;> simp only [k, forall_const] at x y ⊢ <;> push_cast at * <;> linarith [z.1, z.2]
end KL.Bf16
