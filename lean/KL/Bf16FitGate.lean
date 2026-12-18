-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/Bf16FitGate.lean: each sum in range has a gate's cell. -/
import KL.Bf16FitStore
import KL.Bf16Gate
namespace KL.Bf16
open Spec Lin Finset
variable {b : ℕ → ℤ} {E : Entry} {S : ℚ} {j i : ℕ}
namespace Gate
theorem unequal_is (hj : State b 28 49 j) : unequal.val b = b 14 + (b 10 + b 11 + b 12 + b 13) - (if j < 8 then 1 else 0) + b 15 - 5 * b 16 := by simp [unequal, is, State.among hj, val_weighed, sum_range_succ]
theorem Facts.rules (F : Facts b j i) (h : Bits b 98) : ∀ r ∈ reading.rules, r.val b = 0 := by
  obtain ⟨hj, hi, step, sign, small, ones, tops, low, coarse, fine, offset⟩ := F
  have un := unequal_is hj; have lo := h.spell 2 8
  have sp : spell b 2 12 = spell b 2 8 + 2 ^ 8 * spell b 10 4 := spell_add 8 4
  have sp' : spell b 10 4 = b 10 + 2 * b 11 + 4 * b 12 + 8 * b 13 := by simp [spell, sum_range_succ]
  have bits := Store.bits_le (n := 18) fun k m => h k (by omega)
  each_bit bits
  replace ones : b 15 = 0 ∧ b 16 = 0 ∨ b 15 = 1 ∧ b 16 = b 14 := (h 15 (by omega)).imp (fun k => ⟨k, by simp [ones, k]⟩) fun k => ⟨k, by simp [ones, k]⟩
  simp only [reading, List.forall_mem_append, List.forall_mem_cons, List.forall_mem_map, List.mem_range, State.hot hj, State.hot hi,
    is, some, level, val_never, val_bitRule, val_add, val_sub, val_mul, val_plane, val_number, Lin.val_one, State.among hj, State.among hi, hj.pick, hi.pick, decide_eq_true_eq, mul_eq_zero] at low ⊢
  refine ⟨⟨⟨⟨trivial, trivial, by clear * - step; split_ifs at * <;> omega, by clear * - step; split_ifs at * <;> omega, nofun⟩, fun k m => ?_⟩, by clear * - sign; omega, small.imp_right (by rintro ⟨rfl, rfl⟩; rfl), by omega,
    by clear un tops; split_ifs at low <;> omega, by clear * - tops; omega, by clear tops; split_ifs at low <;> omega, ?_, by clear * - coarse; omega, ?_, nofun⟩, fun k m => ?_⟩
  · by_cases c : i = 8 + k; swap; · simp [c]
    subst c; split_ifs at step <;> first | omega | simp [step.2, show 10 ≤ j by omega]
  · by_cases k : j < 9 ∨ 10 ≤ j ∧ beside (piece j); exacts [.inl (coarse.1 k), .inr (by rw [not_or] at k; rw [if_neg k.2]; omega)]
  · by_cases k : 10 ≤ j ∧ beside (piece j) <;> simp only [k, if_true, if_false, false_or, and_self] at fine ⊢ <;> omega
  by_cases c : 10 ≤ j ∧ 2 ^ k < 64 * (piece j).width; · simp [c]
  have : spell b 18 10 < 2 ^ k := offset.trans_le (by have := Nat.two_pow_pos k; split_ifs <;> norm_cast; omega)
  exact .inl (by rw [h.bit_spell m, bit, Int.ediv_eq_zero_of_lt (h.spell 18 10).1 this]; rfl)
/-- The sides f and g, the fine cell c and the offset. -/
abbrev Coded (j i : ℕ) (f g c small off : ℤ) : Prop := (j ≤ 49 ∧ i ≤ 21) ∧ (0 ≤ f ∧ 0 ≤ g ∧ f + g ≤ 1) ∧ (4 ≤ j → 0 ≤ c) ∧ (small = 0 ∨ small = 1 ∧ j = 0 ∧ i = 0) ∧ (j = 9 → g = 1) ∧ (0 ≤ off ∧ off < 1024 ∧ (j < 10 → off = 0)) ∧
      (j < 8 ∧ i < 8 ∨ 8 ≤ j ∧ j < 10 ∧ i = 0 ∨ 10 ≤ j) ∧ (j < 8 ∧ small = 0 ∧ (256 ≤ c ∧ c < 4096 ∨ -4096 ≤ c ∧ c < -256) ∨ (8 ≤ j ∨ small = 1) ∧ -256 ≤ c ∧ c < 256) ∧ (j < 9 → g = 0) ∧ (j = 8 ∨ j = 9 → f = 0 ∧ c = 0)
abbrev Pieced (j i : ℕ) (f g c off : ℤ) : Prop := 10 ≤ j → (8 ≤ i ∧ (piece j).has (step i).1) ∧ off < 64 * (piece j).width ∧ if beside (piece j) then g = 0 else f = 0 ∧ c = 0
theorem cell_of {f g c small off : ℤ} (h : Coded j i f g c small off) (p : Pieced j i f g c off) :
    ∃ b, Bits b 98 ∧ Facts b j i ∧ b 0 = f ∧ b 1 = g ∧ spell b 2 12 = c + 4096 * b 14 ∧ spell b 18 10 = off := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h0⟩ := h
  obtain ⟨s, hs⟩ : ∃ s : ℤ, s = if c < 0 then 1 else 0 := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u, u = s + (bit c 8 + bit c 9 + bit c 10 + bit c 11) - (if j < 8 then 1 else 0) + small - 5 * (small * s) := ⟨_, rfl⟩
  let b k : ℤ := if k < 28 then pack [(1, f), (1, g), (12, c), (1, s), (1, small), (1, small * s), (1, u / 2), (10, off)] k else if k < 77 then (if k = 27 + j then 1 else 0) else if k = 76 + i then 1 else 0
  have hj : State b 28 49 j := ⟨h1.1, fun i m => by clear * - m; simp only [b]; split_ifs <;> omega⟩
  have l : spell b 2 12 = c % 2 ^ 12 := spell_bit c 12
  have o : spell b 18 10 = off := (spell_bit off 10).trans (by omega)
  have z : small * s = if small = 0 then 0 else s := by rcases h4 with k | k <;> simp [k]
  have : 0 ≤ u ∧ u ≤ 3 := by
    have p := (spell_add 8 4).symm.trans (spell_bit c 12); have q := (bit_bits c 12).spell 0 8; have r (k) := (bit_bits c 12).le (k := k)
    have := r 8; have := r 9; have := r 10; have := r 11
    rw [show spell (bit c) (0 + 8) 4 = bit c 8 + 2 * bit c 9 + 4 * bit c 10 + 8 * bit c 11 by simp [spell, sum_range_succ]] at p; clear l h1 h2 h5 h6 h7 h9 h0; omega
  have v : b 0 = f ∧ b 1 = g ∧ b 14 = s ∧ b 15 = small ∧ b 16 = small * s ∧ b 17 = u / 2 := by clear * - h2 h4 hs z this; simp [b, pack, bit]; omega
  have un : unequal.val b = u := by rw [unequal_is hj, v.2.2.1, v.2.2.2.1, v.2.2.2.2.1]; exact hu.symm
  have hi : State b 77 21 i := ⟨h1.2, fun i m => by clear * - m; simp only [b]; split_ifs <;> omega⟩
  have bits : Bits b 98 := fun k _ => by simp only [b]; split_ifs <;> simp [pack_bit]
  clear_value b; clear hu this z
  refine ⟨b, bits, ⟨hj, hi, ?_, by omega, by omega, by simp only [v], by omega, ?_, ⟨?_, by omega⟩, ?_, ?_⟩, v.1, v.2.1, by omega, o⟩
  · split_ifs; exacts [by omega, by omega, (p (by omega)).1]
  · dsimp only; split_ifs <;> omega
  · rintro (k | k); exacts [by omega, v.2.1.trans ((if_pos k.2).mp (p k.1).2.2)]
  · by_cases k : 10 ≤ j; swap; · omega
    have := (p k).2.2; split_ifs at this with c; exacts [.inr (.inl ⟨k, c⟩), by omega]
  · split_ifs; exacts [by omega, by have := (p (by omega)).2.1; omega]
theorem cover : ∀ q < 460, ∃ j < 50, 10 ≤ j ∧ (piece j).width ≤ 16 ∧ ((piece j).start < 0 ↔ q < 396) ∧ ∃ i < 22, (8 ≤ i ∧ (piece j).has (step i).1) ∧
    (piece j).start + (step i).1 + 396 ≤ (q : ℕ) ∧ q < (piece j).start + (step i).1 + (piece j).width + 396 := by decide +kernel
end Gate
set_option exponentiation.threshold 300 in
open Gate in
theorem Entry.gate_named (s : E.shape = .gate) (hh : 66 ≤ E.high) (w : |S| ≤ 2 ^ (8 - E.first)) : ∃ c, E.Named c S := by
  have is : E.cell = Gate.reading := by rw [cell, s]; rfl
  have fin (j i : ℕ) (f g c small off) (h : Coded j i f g c small off) (p : Pieced j i f g c off) (l : ℤ) (hl : l = levels j + if i < 8 then i else 0) (δ) (k : (f + g = 0 ∧ 0 ≤ δ ∨ f + g = 1 ∧ δ < 0) ∧ Within δ (if j = 8 ∨ j = 9 then 9 - E.first else 4 * l - 145))
      (e : δ = S - ((starts j + (if i < 8 then 0 else 64 * (step i).1) + off + g + if 4 ≤ j ∧ j < 9 then 1 else 0 : ℤ) / 2 ^ 8 +
        scales j * (if i < 8 then 16 ^ i else (step i).2 : ℤ) / 2 ^ 169 * (c + f + if j = 8 then 4096 else 0 : ℤ))) : ∃ c, E.Named c S := by
    obtain ⟨b, bits, F, b0, b1, lo, o⟩ := cell_of h p
    have β : S - E.boundary b = δ := by
      simp only [e, boundary, scale, is, reading, low, Gate.high, Gate.is, val_add, val_sub, val_mul, val_plane, val_number, State.among F.1, F.1.pick, F.2.pick, decide_eq_true_eq, b0, b1, lo, o]; push_cast; split_ifs <;> ring
    refine ⟨b, is ▸ bits, is ▸ F.rules bits, by simpa [β, is, reading, b0, b1] using k.1, ?_⟩
    simp only [β, is, reading, level, Gate.is, val_add, State.among F.1, F.1.pick, F.2.pick, decide_eq_true_eq]
    push_cast at hl; rw [← hl]; unfold levels at hl
    by_cases c : j = 8 ∨ j = 9; exacts [.inr ⟨by omega, .inl (by omega), k.2.mono (by omega)⟩, .inl ⟨by omega, by split_ifs at hl <;> omega, k.2.mono (by omega)⟩]
  have float (a : ℕ) (ha : a ≤ 1) (x) (hx : x = S - a / 2 ^ 8) (top : Within x (140 * a - 8)) (least : a = 1 → 16 ≤ x) : ∃ c, E.Named c S := by
    obtain ⟨k, p, q⟩ := exists_level x (140 * a - 136)
    have := q.imp_right top.lt
    replace q : k + a = 0 ∨ ¬Within x (140 * a - 136 + 4 * k) := by
      by_contra! c; obtain rfl := q.resolve_right (not_not.2 c.2); obtain rfl : a = 1 := by omega
      have := c.2.2; norm_num at this; linarith [least rfl]
    have p := (within_floor (u := 4 * (k + 35 * a) - 145) 13).1 (p.mono (by omega)); have q := q.imp_right fun q => mt (within_floor (u := 4 * (k + 35 * a) - 145) 9).2 fun w => q (w.mono (by omega))
    have z (c) : 0 ≤ ⌊x / 2 ^ (4 * (k + 35 * a) - 145 : ℤ)⌋ := Int.floor_nonneg.2 (div_nonneg (by linarith [least c]) (by positivity))
    generalize hn : ⌊x / 2 ^ (4 * (k + 35 * a) - 145 : ℤ)⌋ = n at *
    refine fin (4 * a + k / 8) (k % 8) (n % 2) 0 (n / 2) (if -512 ≤ n ∧ n < 512 then 1 else 0) 0 (by unfold Coded; omega) (fun _ => by omega) (k + 35 * a) (by unfold levels; split_ifs <;> omega) _
      (by rw [if_neg (by omega), add_zero]; exact in_half hn rfl) ?_
    have : (scales (4 * a + k / 8) : ℚ) = 2 ^ (32 * (k / 8) + 25 + 140 * a) := by unfold scales; split_ifs <;> first | omega | (push_cast; congr 1; omega)
    rw [hx, this, starts, if_pos (by omega), if_pos (by omega), if_pos (by omega : k % 8 < 8), if_neg (by omega : ¬_ = 8), show (if _ ∧ _ then 1 else 0 : ℤ) = a by omega, show n + n % 2 = 2 * (n / 2 + n % 2 + 0) by omega,
      show (4 * (k + 35 * a) - 145 : ℤ) = (32 * (k / 8) + 140 * a + 4 * (k % 8) : ℕ) - 145 by omega, zpow_sub₀ two_ne_zero, zpow_natCast, pow_add _ _ (4 * _), pow_mul _ 4]
    push_cast; ring
  by_cases a : 2 ^ 132 + 1 / 256 ≤ S
  · exact fin 8 0 0 0 0 0 0 (by simp [Coded]) (by simp [Pieced]) _ rfl (S - (2 ^ 132 + 1 / 256)) ⟨.inl ⟨rfl, by linarith⟩, .of_abs w (abs_le_abs (by linarith) (by linarith)) (by simp)⟩ (by norm_num [starts, scales])
  by_cases a' : S < -25345 / 256
  · exact fin 9 0 0 1 0 0 0 (by simp [Coded]) (by simp [Pieced]) _ rfl (S + 25345 / 256) ⟨.inr ⟨rfl, by linarith⟩, .of_abs w (abs_neg S ▸ abs_le_abs (by linarith) (by linarith)) (by simp)⟩ (by norm_num [starts, scales])
  by_cases c : 4097 / 256 ≤ S; · exact float 1 le_rfl _ rfl ⟨by norm_num; linarith, by norm_num; linarith⟩ fun _ => by norm_num; linarith
  by_cases c' : Within S (-8 + (0 : ℕ)); · exact float 0 zero_le_one S (by simp) c' nofun
  have y : -25345 ≤ ⌊S / 2 ^ (-8 : ℤ)⌋ ∧ ⌊S / 2 ^ (-8 : ℤ)⌋ < 4097 := by rw [Int.le_floor, Int.floor_lt]; norm_num; constructor <;> linarith
  have d (n : ℕ) : ⌊S / 2 ^ (-8 - n : ℤ)⌋ / (2 ^ n : ℕ) = ⌊S / 2 ^ (-8 : ℤ)⌋ := by rw [← Int.floor_div_natCast, zpow_sub₀ two_ne_zero, zpow_natCast]; congr 1; push_cast; field_simp
  rw [within_floor] at c'
  generalize ⌊S / 2 ^ (-8 : ℤ)⌋ = m at *
  obtain ⟨j, hj, j0, wd, sg, i, hi, has, u, v⟩ := cover ((m - (if m < 0 then -1 else 1)) / 64 + 396).toNat (by omega)
  have t := ((table j hj j0).2.2 i hi has.1 has.2).2.2.2
  have st : starts j = 64 * (piece j).start + if m < 0 then -1 else 1 := by unfold starts Piece.first; split_ifs <;> omega
  have lv : levels j + (if i < 8 then i else 0 : ℕ) = if beside (piece j) then 32 else 34 := by unfold levels; split_ifs <;> omega
  have d1 := d 1; have d9 := d 9
  by_cases q : beside (piece j) <;> simp only [q, if_true, if_false, Bool.false_eq_true] at t lv
  · generalize hn : ⌊S / 2 ^ (-8 - (9 : ℕ) : ℤ)⌋ = n at d9
    refine fin j i (n % 2) 0 (n / 2 % 256) 0 (m - starts j - 64 * (step i).1) (by unfold Coded; omega) (fun _ => ⟨has, by omega, by simp [q]⟩) _ lv.symm _ (by rw [if_neg (by omega), add_zero]; exact in_half hn rfl) ?_
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), ← Int.cast_mul, t.2.2, show n + n % 2 = 512 * m + 2 * (n / 2 % 256 + n % 2) by omega]; push_cast; ring
  generalize hn : ⌊S / 2 ^ (-8 - (1 : ℕ) : ℤ)⌋ = n at d1
  refine fin j i 0 (n % 2) 0 0 (m - starts j - 64 * (step i).1) (by unfold Coded; omega) (fun _ => ⟨has, by omega, by simp [q]⟩) _ lv.symm _ (by rw [if_neg (by omega), zero_add]; exact in_half hn rfl) ?_
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), show n + n % 2 = 2 * (m + n % 2) by omega]; push_cast; ring
end KL.Bf16
