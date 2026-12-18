-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/Bf16Gate.lean: a loose gate holds the curve's value. -/
import KL.Bf16Decay
namespace KL.Bf16
open Spec Lin Finset
variable {b : ℕ → ℤ} {E : Entry} {S : ℚ}

theorem cellWidth_eq {unit x : ℚ} {k : ℕ} {c : ℤ} (h : ⌊x / (unit * 16 ^ k)⌋ = c) (hc : 256 ≤ c ∧ c < 4096 ∨ -4096 ≤ c ∧ c < -256) : cellWidth unit x = unit * 16 ^ k := by
  have := Int.floor_div_natCast (x / unit) (16 ^ k)
  rw [div_div, Nat.cast_pow, Nat.cast_ofNat, h, eq_comm, Int.ediv_eq_iff_of_pos (by positivity)] at this
  simp only [cellWidth]; generalize ⌊x / unit⌋ = n at *
  have p (m : ℕ) : 2 ^ (m + 4 * k) = 2 ^ m * (16 : ℕ) ^ k := by rw [pow_add, pow_mul]; rfl
  have q : (0 : ℤ) < (16 ^ k : ℕ) := by positivity
  have a : 2 ^ 8 * (16 ^ k : ℕ) ≤ max n (-1 - n) ∧ max n (-1 - n) < 2 ^ 12 * (16 ^ k : ℕ) := by
    rw [le_max_iff, max_lt_iff]; rcases hc with ⟨u, v⟩ | ⟨u, v⟩
    exacts [⟨.inl (by nlinarith), by nlinarith, by nlinarith⟩, ⟨.inr (by nlinarith), by nlinarith, by nlinarith⟩]
  have := (Nat.lt_size (m := 8 + 4 * k) (n := (max n (-1 - n)).toNat)).2 (by rw [p]; omega)
  have := (Nat.size_le (n := 12 + 4 * k) (m := (max n (-1 - n)).toNat)).2 (by rw [p]; omega)
  congr 2; omega
theorem segments_apart : ∀ s ∈ segments, -25345 ≤ s.start ∧ ∀ t ∈ segments, s = t ∨ s.start + s.length ≤ t.start ∨ t.start + t.length ≤ s.start := by decide +kernel
theorem straight_eq {s : Segment} (m : s ∈ segments) {x : ℤ} (h : 0 ≤ x ∧ x < s.length) : straight (s.start + x) = (s.root + x % 512 : ℤ) * s.slope / 2 ^ s.halvings := by
  unfold straight
  cases f : segments.find? _ with
  | none => exact absurd (by simp; omega) (List.find?_eq_none.1 f s m)
  | some t =>
    have := List.find?_some f; rw [decide_eq_true_eq] at this
    obtain rfl : s = t := ((segments_apart s m).2 t (List.mem_of_find?_eq_some f)).resolve_right (by omega)
    simp
theorem straight_zero {x : ℤ} (h : x < -25345) : straight x = 0 := by
  rw [straight, List.find?_eq_none.2 fun s m => by have := (segments_apart s m).1; simp; omega]; rfl

namespace Gate
def segment (j i : ℕ) : Segment := (piece j).segment (step i)
set_option synthInstance.maxSize 2000 in
theorem table : ∀ j < 50, 10 ≤ j → (∃ n ≤ 10, 64 * (piece j).width = 2 ^ n) ∧ (piece j).halvings ≤ 157 ∧ ∀ i < 22, 8 ≤ i → (piece j).has (step i).1 → let s := segment j i; let e := s.start + s.length
    s ∈ segments ∧ (e ≤ -1 ∨ 1 ≤ s.start) ∧ e ≤ 4097 ∧ if beside (piece j) then -129 ≤ s.start ∧ e ≤ 129 ∧ scales j * (step i).2 = 2 ^ 153 else e ≤ -129 ∨ 129 ≤ s.start := by decide +kernel
/-- What the entry rules say in the states j and i. -/
structure Facts (b : ℕ → ℤ) (j i : ℕ) : Prop where
  upper : State b 28 49 j
  lower : State b 77 21 i
  step : if j < 8 then i < 8 else if j < 10 then i = 0 else 8 ≤ i ∧ (piece j).has (step i).1
  sign : 4 ≤ j → b 14 = 0
  small : b 15 = 0 ∨ j = 0 ∧ i = 0
  ones : b 16 = b 15 * b 14
  tops : 2 * b 17 ≤ unequal.val b ∧ unequal.val b ≤ 2 * b 17 + 1
  low : let c := spell b 2 12 - 4096 * b 14; if j < 8 ∧ b 15 = 0 then 256 ≤ c ∧ c < 4096 ∨ -4096 ≤ c ∧ c < -256 else -256 * b 14 ≤ c ∧ c < 256 - 256 * b 14
  coarse : (j < 9 ∨ 10 ≤ j ∧ beside (piece j) → b 1 = 0) ∧ (j = 9 → b 1 = 1)
  fine : j < 8 ∨ 10 ≤ j ∧ beside (piece j) ∨ b 0 = 0 ∧ spell b 2 12 = 0
  offset : spell b 18 10 < if j < 10 then 1 else 64 * (piece j).width
theorem facts (h : Bits b 98) (r : ∀ r ∈ reading.rules, r.val b = 0) : ∃ j i, Facts b j i := by
  simp only [reading, List.forall_mem_append, List.forall_mem_cons, List.forall_mem_map, List.mem_range] at r
  obtain ⟨⟨⟨⟨j, i, r⟩, r2⟩, r3⟩, r4⟩ := r
  obtain ⟨j, hj⟩ := hot_state h (by omega) j
  obtain ⟨i, hi⟩ := hot_state h (by omega) i
  have un : unequal.val b = b 14 + (b 10 + b 11 + b 12 + b 13) - (if j < 8 then 1 else 0) + b 15 - 5 * b 16 := by simp [unequal, is, State.among hj, val_weighed, sum_range_succ]
  simp only [is, some, level, val_never, val_bitRule, val_add, val_sub, val_mul, val_plane, val_number, Lin.val_one, State.among hj, State.among hi, hj.pick, hi.pick, decide_eq_true_eq, mul_eq_zero] at r r2 r3 r4
  obtain ⟨a1, a2, -⟩ := r
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, -⟩ := r3
  have := hj.1; have := hi.1
  have step : if j < 8 then i < 8 else if j < 10 then i = 0 else 8 ≤ i ∧ (piece j).has (step i).1 := by
    by_cases k : i < 8
    · clear * - a1 a2 k; split_ifs at * <;> omega
    · have := r2 (i - 8) (by omega)
      rw [show 8 + (i - 8) = i by omega, if_pos rfl] at this
      have : 10 ≤ j ∧ (piece j).has (Gate.step i).1 := by by_contra n; simp [n] at this
      rw [if_neg (by omega), if_neg (by omega)]; exact ⟨by omega, this.2⟩
  have small : b 15 = 0 ∨ j = 0 ∧ i = 0 := c2.imp_right fun k => by clear * - k step; unfold levels at k; split_ifs at k step <;> omega
  have sp : spell b 2 12 = spell b 2 8 + 2 ^ 8 * spell b 10 4 := spell_add 8 4
  have sp' : spell b 10 4 = b 10 + 2 * b 11 + 4 * b 12 + 8 * b 13 := by simp [spell, sum_range_succ]
  have lo := h.spell 2 8
  have bits : ∀ k < 18, 0 ≤ b k ∧ b k ≤ 1 := fun k m => h.le (by omega)
  simp only [Nat.forall_lt_succ_right, Nat.not_lt_zero, false_imp_iff, implies_true, true_and] at bits
  refine ⟨j, i, hj, hi, step, by clear * - c1; omega, small, ?_, by clear * - c5; omega, ?_, ⟨fun k => c7.resolve_right ?_, by clear * - c8; omega⟩, ?_, ?_⟩
  · clear * - c3 c6 un bits small; rcases show b 15 = 0 ∨ b 15 = 1 by omega with k | k <;> rw [k] <;> omega
  · clear * - c1 c3 c4 c5 c6 un bits small sp sp' lo
    have : (b 14 = 0 ∧ spell b 10 4 = 0 ∨ b 14 = 1 ∧ spell b 10 4 = 15) ↔ ¬(j < 8 ∧ b 15 = 0) := by
      clear sp lo; rcases show b 14 = 0 ∨ b 14 = 1 by omega with k | k <;> rcases show b 15 = 0 ∨ b 15 = 1 by omega with k' | k' <;> omega
    have : 0 ≤ spell b 10 4 ∧ spell b 10 4 ≤ 15 ∧ (b 14 = 0 ∨ b 14 = 1) := by omega
    clear c1 c3 c4 c5 c6 un bits small sp'; dsimp only; split_ifs <;> omega
  · clear * - k; split_ifs <;> first | omega | (simp_all; omega)
  · by_cases k : 10 ≤ j ∧ beside (piece j); · exact .inr (.inl k)
    rw [if_neg k] at c9; refine or_left_comm.1 (.inr ?_); clear * - c4 c9 sp lo bits; omega
  · obtain ⟨n, m, is⟩ : ∃ n ≤ 10, (if j < 10 then 1 else 64 * (piece j).width) = 2 ^ n := by split_ifs; exacts [⟨0, by omega, rfl⟩, (table j (by omega) (by omega)).1]
    obtain ⟨d, e⟩ := Nat.exists_eq_add_of_le m
    have z : spell b (18 + n) d = 0 := sum_eq_zero fun k m => by
      rw [add_assoc, (r4 (n + k) (by have := mem_range.1 m; omega)).resolve_right, mul_zero]
      rw [if_neg, sub_zero]; exact one_ne_zero
      rintro ⟨u, v⟩; rw [if_neg (by omega)] at is; rw [is, Nat.pow_lt_pow_iff_right one_lt_two] at v; omega
    have := (h.spell 18 n).2
    rw [show spell b 18 10 = spell b 18 (n + d) by rw [e], spell_add, z, is]; simpa using this
end Gate
theorem floor_within {x w : ℚ} {c lo hi : ℤ} (pos : 0 < w) (h : ⌊x / w⌋ = c) : (lo ≤ c → lo * w ≤ x) ∧ (c < hi → x < hi * w) := by
  rw [← h, Int.le_floor, Int.floor_lt, le_div_iff₀ pos, div_lt_iff₀ pos]; exact ⟨id, id⟩
set_option exponentiation.threshold 300 in
open Gate in
theorem Entry.Loose.gate (s : E.shape = .gate) (ok : E.ok) (h : E.Loose b S) : E.value b = silu S := by
  have c := h.laid.cell; have rooms := h.laid.rooms
  have is : E.cell = Gate.reading := by rw [cell, s]; rfl
  rw [is] at c
  obtain ⟨j, i, hj, hi, step, sign, small, ones, -, low, coarse, fine, offset⟩ := facts c.1 c.2
  have b0 := c.1 0 (by decide); have b1 := c.1 1 (by decide); have b14 := c.1 14 (by decide); have b15 := c.1 15 (by decide)
  have o := c.1.spell 18 9 (by decide); have o' := c.1 27 (by decide); have o'' : spell b 18 10 = _ + _ * b 27 := spell_succ 9
  have side : E.cell.side.val b = b 0 + b 1 := by simp [is, reading]
  have bit : E.cell.side.val b = 0 ∨ E.cell.side.val b = 1 := by
    rw [side]; rcases fine with k | k | k; exacts [by have := coarse.1 (.inl (by omega)); omega, by have := coarse.1 (.inr k); omega, by omega]
  obtain ⟨k1, k2, p⟩ := h.placed ok bit
  have := hj.1; have := hi.1; have l2 := p.lower.1
  have near (m : j ≠ 8 ∧ j ≠ 9) : |S - E.boundary b| < 2 ^ (4 * (levels j + if i < 8 then (i : ℤ) else 0) - 144 : ℤ) := by
    have r := h.laid.1.spell E.room 6 (by simp [width, Entry.k1, is, reading])
    simp [Entry.rooms, s, is, reading, level, Gate.is, State.among hj, hj.pick, hi.pick, p.upper.pick, State.state p.lower, m] at rooms
    have : levels j ≤ 63 := by unfold levels; split_ifs <;> omega
    simpa [is, reading] using p.inside _ (by clear * - rooms this r l2; omega)
  have fl (m) {x : ℚ} {c : ℤ} := p.floor (x := x) (c := c) bit (near m)
  have up := p.above; have down := p.below
  simp only [value, boundary, scale, is, reading, Gate.low, Gate.high, Gate.is, Gate.some, val_add, val_sub, val_mul, val_plane, val_number, State.among hj, hj.pick, hi.pick, decide_eq_true_eq] at fl up down ⊢
  have l0 := (c.1.spell 2 12 (by decide)).1
  generalize spell b 2 12 = l at *
  clear near p rooms side bit c
  by_cases m : j < 8
  · rw [if_pos m] at step
    have z : b 1 = 0 := coarse.1 (.inl (by omega))
    have z' : spell b 18 9 = 0 ∧ spell b 18 10 = 0 := by rw [if_pos (by omega)] at offset; omega
    have w (u a : ℕ) : (2 : ℚ) ^ (4 * (8 * j + a + i : ℤ) - 144) = 2 ^ (32 * j) * 16 ^ i * 16 ^ a / 2 ^ 144 := by
      rw [show (16 : ℚ) = 2 ^ 4 by norm_num, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ two_ne_zero]; congr 1; push_cast; ring
    have one : (1 : ℚ) ≤ 16 ^ (8 * (j % 4) + i) := one_le_pow₀ (by norm_num)
    have most : (16 : ℚ) ^ (8 * (j % 4) + i) ≤ 16 ^ 31 := pow_le_pow_right₀ (by norm_num) (by omega)
    simp only [starts, roots, scales, levels, m, step, z, z', show j < 9 by omega, show ¬10 ≤ j by omega, show j ≠ 8 by omega, show j ≠ 9 by omega, if_true, if_false, false_and, true_and, and_true, ne_eq,
      not_false_iff, forall_const] at fl low ⊢
    by_cases m' : j < 4
    · have v : (2 : ℚ) ^ (4 * (8 * j + i : ℤ) - 144) = 1 / 2 ^ 144 * 16 ^ (8 * (j % 4) + i) := by
        have := w 0 0; rw [Nat.mod_eq_of_lt m', pow_add, pow_mul 16, show (16 : ℚ) ^ 8 = 2 ^ 32 by norm_num, ← pow_mul]; simp only [Nat.cast_zero, add_zero] at this; rw [this]; ring
      have e : ((2 : ℤ) ^ (32 * j + 25) : ℤ) / (2 : ℚ) ^ 180 * (16 ^ i : ℤ) = 1 / 2 ^ 155 * 16 ^ (8 * (j % 4) + i) := by
        rw [Nat.mod_eq_of_lt m', pow_add 16, pow_mul 16, show (16 : ℚ) ^ 8 = 2 ^ 32 by norm_num, ← pow_mul]; push_cast; ring
      simp only [m', show ¬4 ≤ j by omega, if_true, if_false, v, e] at fl ⊢
      have f := fl (x := S) (c := l - 4096 * b 14) (by push_cast; ring)
      have g (lo hi) := floor_within (lo := lo) (hi := hi) (by positivity) f
      rcases b15 with k | k
      · rw [if_pos k] at low
        have g1 := (g (-4096) 0).1 (by omega); have g2 := (g 0 4096).2 (by omega); push_cast at g1 g2
        have : -1 ≤ ⌊256 * S⌋ ∧ ⌊256 * S⌋ < 1 := by rw [Int.le_floor, Int.floor_lt]; push_cast; constructor <;> linarith
        rw [silu, if_neg, if_pos (by omega), cellWidth_eq f low, centre, f, ones, k]
        · push_cast; ring
        · rintro ⟨x, y⟩; rcases low with t | t
          · have := (g 256 0).1 t.1; push_cast at this; linarith
          · have := (g 0 (-256)).2 t.2; push_cast at this; linarith
      · obtain ⟨rfl, rfl⟩ := small.resolve_left (by omega)
        rw [if_neg (by omega)] at low
        have g1 := (g _ 0).1 low.1; have g2 := (g 0 _).2 low.2
        rw [show S / _ = 2 ^ 144 * S by norm_num; ring] at f
        rcases b14 with t | t <;> rw [t] at g1 g2 <;> norm_num at g1 g2
        · rw [silu, if_pos ⟨by linarith, by linarith⟩, if_neg (by linarith), f, ones, k, t]; push_cast; ring
        · rw [silu, if_pos ⟨by linarith, by linarith⟩, if_pos g2, f, ones, k, t]; push_cast; ring
    · obtain ⟨n, rfl⟩ : ∃ n, j = n + 4 := ⟨j - 4, by omega⟩
      have pw : (16 : ℚ) ^ (8 * ((n + 4) % 4) + i) = 2 ^ (32 * n) * 16 ^ i := by rw [show (n + 4) % 4 = n by omega, pow_add, pow_mul 16, show (16 : ℚ) ^ 8 = 2 ^ 32 by norm_num, ← pow_mul]
      have v : (2 : ℚ) ^ (4 * (8 * (n + 4 : ℕ) + 3 + i : ℤ) - 144) = 1 / 16 * 16 ^ (8 * ((n + 4) % 4) + i) := by have := w 0 3; rw [pw]; simp only [Nat.cast_ofNat] at this; rw [this]; ring
      have e : ((2 : ℤ) ^ (32 * (n + 4) + 37) : ℤ) / (2 : ℚ) ^ 180 * (16 ^ i : ℤ) = 1 / 2 ^ 15 * 16 ^ (8 * ((n + 4) % 4) + i) := by rw [pw]; push_cast; ring
      have k : b 15 = 0 := small.resolve_right (by omega)
      have t := sign (by omega)
      simp only [m', show 4 ≤ n + 4 by omega, if_true, if_false, v, e, ones, k, t] at fl low ⊢
      have f := fl (x := S - 1 / 256) (c := l) (by push_cast; ring)
      have g1 := (floor_within (lo := 256) (hi := 4096) (by positivity) f).imp (· (by omega)) (· (by omega)); push_cast at g1
      have : 4097 ≤ ⌊256 * S⌋ := by rw [Int.le_floor]; push_cast; linarith [g1.1]
      rw [silu, if_neg (fun x => by linarith [g1.1, x.2]), if_neg (by omega), if_neg (by omega), if_pos (by linarith [g1.2]), cellWidth_eq f (by omega), centre, f]
      push_cast; ring
  have k : b 15 = 0 := small.resolve_right (by omega)
  have t := sign (by omega)
  by_cases m' : j < 10
  · rw [if_neg m, if_pos m'] at step; rw [if_pos m'] at offset
    obtain ⟨z, rfl⟩ : b 0 = 0 ∧ l = 0 := by omega
    have z' : spell b 18 9 = 0 ∧ spell b 18 10 = 0 := by omega
    subst step
    obtain rfl | rfl : j = 8 ∨ j = 9 := by omega
    · have y := coarse.1 (.inl (by omega))
      norm_num [starts, roots, scales, z, z', y, k, t, ones] at up ⊢
      have : 4097 ≤ ⌊256 * S⌋ := by rw [Int.le_floor]; push_cast; linarith
      rw [silu, if_neg (fun x => by linarith [x.2]), if_neg (by omega), if_neg (by omega), if_neg (by linarith)]; norm_num
    · have y := coarse.2 rfl
      norm_num [starts, roots, scales, z, z', y, k, t, ones] at down ⊢
      have : ⌊256 * S⌋ < -25345 := by rw [Int.floor_lt]; push_cast; linarith
      rw [silu, if_neg (fun x => by linarith [x.1]), if_neg (by omega), if_pos (by omega), straight_zero this, mul_zero]
  rw [if_neg m, if_neg m'] at step; rw [if_neg m'] at offset
  obtain ⟨-, hv, tb⟩ := table j (by omega) (by omega)
  obtain ⟨mem, apart, top, mid⟩ := tb i (by omega) step.1 step.2
  have st := straight_eq mem (x := spell b 18 10) ⟨by omega, by exact_mod_cast offset⟩
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hv
  simp only [Gate.segment, Piece.segment, show spell b 18 10 % 512 = spell b 18 9 by omega] at st apart top mid
  have sc : (scales j : ℚ) / 2 ^ 180 = (piece j).slope / 2 ^ ((piece j).halvings + 6) / 2 ^ 17 := by
    simp only [scales, show ¬j < 4 by omega, m, show j ≠ 8 by omega, show j ≠ 9 by omega, if_false]
    rw [show 180 = d + ((piece j).halvings + 6) + 17 by omega, show 157 - (piece j).halvings = d by omega, pow_add, pow_add]; push_cast; field_simp
  simp only [starts, roots, levels, m, m', k, t, ones, show ¬i < 8 by omega, show ¬j < 4 by omega, show ¬j < 9 by omega, show 10 ≤ j by omega, show j ≠ 8 by omega, show j ≠ 9 by omega, if_true, if_false,
    false_and, true_and, and_false, ne_eq, not_false_iff, forall_const, false_or] at fl low fine coarse ⊢
  generalize (piece j).first + 64 * ((Gate.step i).1 : ℤ) = a at *
  have far (g : ⌊256 * S⌋ = a + spell b 18 10) : silu S = centre (if beside (piece j) then 1 / 2 ^ 16 else 1 / 2 ^ 8) S * straight (a + spell b 18 10) := by
    rw [silu, if_neg, if_neg (by omega), if_pos (by omega), g, if_congr (Q := beside (piece j)) (by split_ifs at mid with q <;> simp only [q, iff_true, iff_false, Bool.false_eq_true] <;> omega) rfl rfl]
    rintro ⟨x, y⟩
    have : -1 ≤ ⌊256 * S⌋ ∧ ⌊256 * S⌋ < 1 := by rw [Int.le_floor, Int.floor_lt]; push_cast; constructor <;> linarith
    omega
  by_cases q : beside (piece j)
  · simp only [q, if_true, forall_const] at *
    have e : (scales j : ℚ) * (Gate.step i).2 = 2 ^ 153 := by exact_mod_cast mid.2.2
    have f := fl (x := S) (c := 256 * (a + spell b 18 10) + l) (by rw [coarse.1]; push_cast; linear_combination (-(l + b 0) / 2 ^ 169 : ℚ) * e)
    have := Int.floor_div_natCast (S / 2 ^ (4 * (32 + 0) - 144 : ℤ)) 256
    rw [f, show S / _ / _ = 256 * S by push_cast; ring] at this
    rw [far (by omega), st, centre, show (1 / 2 ^ 16 : ℚ) = 2 ^ (4 * (32 + 0) - 144 : ℤ) by norm_num, f, sc]; push_cast; ring
  · simp only [q, Bool.false_eq_true, if_false, false_or] at *
    obtain ⟨z, rfl⟩ := fine
    have f := fl (x := S) (c := a + spell b 18 10) (by rw [z]; push_cast; ring)
    rw [far (by rw [← f]; congr 1; ring), st, centre, show (1 / 2 ^ 8 : ℚ) = 2 ^ (4 * (34 + 0) - 144 : ℤ) by norm_num, f, sc]; push_cast; ring
end KL.Bf16
