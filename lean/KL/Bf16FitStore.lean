-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/Bf16FitStore.lean: each sum in range has a cell of a store and of a score. -/
import KL.Bf16Fit
import KL.Bf16Store
namespace KL.Bf16
open Spec Lin Finset
variable {b : ℕ → ℤ} {E : Entry} {S : ℚ} {j i : ℕ}

theorem Within.of_abs {x y : ℚ} {u v : ℤ} (h : |x| ≤ 2 ^ u) (s : |y| ≤ |x|) (l : u < v) : Within y v :=
  have := abs_lt.1 ((s.trans h).trans_lt (zpow_lt_zpow_right₀ one_lt_two l)); ⟨this.1.le, this.2⟩
namespace Store
theorem rules_of (h : Bits b 44) (hj : State b 30 7 j) (hi : State b 37 7 i) (ends : b 24 + b 26 + b 28 + b 0 ≤ 1 ∧ b 25 + b 27 + b 29 ≤ b 0) (low : b 24 + b 25 = 1 → j = 0 ∧ i = 0)
    (high : b 26 + b 27 + b 28 + b 29 = 1 ↔ j = 7 ∧ i = 7) (p : Plain (bare b) (b 24 + b 25) (b 26 + b 27) (b 28 + b 29)) : ∀ r ∈ reading.rules, r.val b = 0 := by
  have x := hj.2 6 (by omega); have y := hi.2 6 (by omega)
  have bits := bits_le (n := 30) fun k m => h k (by omega)
  each_bit bits
  simp only [reading, List.forall_mem_append, List.forall_mem_cons, List.map, List.flatMap_cons, List.flatMap_nil, State.hot hj, State.hot hi]
  simp only [hot, val_weighed, Pi.one_apply, Store.spell, level, bit, longer, kept, half, rest, ended, signed, one, sign, val_never, val_bitRule, val_total, val_add, val_sub, val_mul, val_plane, val_number, Lin.val_one, Lin.val_zero,
    State.state hj, State.state hi, Spec.spell, sum_range_succ, sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, List.map, List.sum_cons, List.sum_nil, Nat.reduceAdd, Nat.reduceSub,
    if_false, mul_eq_zero, List.not_mem_nil, false_imp_iff, implies_true, and_true, true_and, OfNat.ofNat_ne_zero, one_ne_zero] at x y ⊢
  refine ⟨⟨⟨⟨by clear p; omega, by clear p; omega, by clear p; omega, by clear p; omega, by clear p; omega, ?_⟩, ?_⟩, ?_⟩, ?_⟩ <;> clear x y low high <;>
    rcases h 0 (by omega) with s | s <;> simp only [Plain, bare, s, if_true, one_ne_zero, if_false] at p ⊢ <;> obtain ⟨p1, p2, p3, p4, q1, q2, q3, q4, t1, t2, t3, t4, t5, t6, u1, u2⟩ := p
  iterate 2 exact ⟨by clear * - p1; omega, by clear * - p2; omega, by clear * - p3 s ends bits; omega, by clear * - p4 s ends bits; omega⟩
  iterate 2 exact ⟨by clear * - q1 s ends bits; omega, by clear * - q2 p2 bits; omega, by clear * - q3 p1 bits; omega, by clear * - q4 bits; omega⟩
  iterate 2 clear * - t1 t2 t3 t4 t5 t6 bits; omega
  iterate 2 exact ⟨by clear * - u1 s ends bits; omega, by clear * - u2 s ends bits; omega⟩
instance {x a c d} : Decidable (Plain x a c d) := by unfold Plain; infer_instance
/-- The planes, without sign and side, of the size m. The end counts e. -/
def laid (m e k : ℕ) : ℕ := let f := if m < 512 then 0 else if m < 1024 then 1 else if m < 2048 then 2 else 3; let kept := m - m % (2 * 2 ^ f)
  if k < 13 then kept / 2 ^ (k - 1) else if k < 17 then (if k = 13 + f then m / 2 ^ f else 0) else if k < 20 then (if k < 17 + f then m / 2 ^ (k - 17) else 0) else if k < 22 then (if k < 20 + f then 1 else 0)
  else (8 - ((List.range 7).map fun i => kept / 2 ^ (i + 2) % 2).sum - min f 1 - e) / 2 ^ (k - 21)
def Laid (m e : ℕ) (x : ℕ → ℤ) : Prop := (if e = 0 then 256 ≤ m else m < 1020) → Plain x (if m < 256 then 1 else 0) (if m < 256 then 0 else e) 0 ∧ 2 * Spec.spell x 2 11 + Spec.spell x 13 4 + Spec.spell x 17 3 = m ∧ (m = 0 → Plain x 0 0 1)
instance {m e x} : Decidable (Laid m e x) := by unfold Laid; infer_instance
theorem laid_is : ∀ u < 64, ∀ v < 64, ∀ e < 2, Laid (64 * u + v) e fun k => (laid (64 * u + v) e k % 2 : ℕ) := by decide +kernel
theorem planes_of {m e t k s : ℕ} {y : ℤ} (hs : s ≤ 1 ∧ 0 ≤ y ∧ y ≤ 1) (h : t = 28 ∧ m = 0 ∧ y = 0 ∧ k = 63 ∧ e = 1 ∨ t = 24 ∧ m < 256 ∧ k = 0 ∧ e = 1 ∨ 256 ≤ m ∧ (t = 26 ∧ m < 1020 ∧ k = 63 ∧ e = 1 ∨ t = 30 ∧ m < 4096 ∧ k < 63 ∧ e = 0)) :
    ∃ b, Bits b 44 ∧ (∀ r ∈ reading.rules, r.val b = 0) ∧ State b 30 7 (k / 8) ∧ State b 37 7 (k % 8) ∧ b 28 + b 29 = (if t = 28 then 1 else 0) ∧
      b 1 = (1 - 2 * s) * y + s ∧ reading.edge.val b - b 1 = (1 - 2 * s) * (m + 1020 * (b 28 + b 29)) - s := by
  have p := laid_is (m / 64) (by omega) (m % 64) (by omega) e (by omega); rw [Nat.div_add_mod] at p
  replace p := p (by split_ifs <;> omega)
  let x i : ℤ := if i = 1 then y else (laid m e i % 2 : ℕ)
  let b i : ℤ := if i = 0 then s else if i < 24 then (if s = 0 then x i else 1 - x i) else if i < 30 then (if i = t + s then 1 else 0) else if i < 37 then (if i = 29 + k / 8 then 1 else 0) else if i = 36 + k % 8 then 1 else 0
  have w (i) : 0 ≤ x i ∧ x i ≤ 1 := by clear h; simp only [x]; omega
  have bits : Bits b 44 := fun i _ => by clear h; have := w i; simp only [b]; split_ifs <;> omega
  have hj : State b 30 7 (k / 8) := ⟨by omega, fun i _ => by clear h; simp only [b]; split_ifs <;> omega⟩
  have hi : State b 37 7 (k % 8) := ⟨by omega, fun i _ => by clear h; simp only [b]; split_ifs <;> omega⟩
  have v (i) (l : 0 < i ∧ i < 24) : bare b i = x i := by clear h; simp only [bare, b, if_true, l.1.ne', l.2, if_false]; omega
  have z : (b 24 + b 26 + b 28 + b 0 ≤ 1 ∧ b 25 + b 27 + b 29 ≤ b 0) ∧ b 24 + b 25 = (if t = 24 then 1 else 0) ∧ b 26 + b 27 = (if t = 26 then 1 else 0) ∧ b 28 + b 29 = (if t = 28 then 1 else 0) := by
    obtain rfl | rfl : s = 0 ∨ s = 1 := by omega
    all_goals rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨-, ⟨rfl, -⟩ | ⟨rfl, -⟩⟩ <;> simp [b]
  have f := forms bits z.1
  have sp (f n) (l : 0 < f ∧ f + n ≤ 24) : Spec.spell (bare b) f n = Spec.spell x f n := spell_congr fun k _ => v _ (by omega)
  have q : 2 * Spec.spell x 2 11 + Spec.spell x 13 4 + Spec.spell x 17 3 = m := p.2.1
  simp only [sp 2 11, sp 13 4, sp 17 3, v 1, Nat.reduceAdd, Nat.reduceLeDiff, Nat.reduceLT, and_self] at f
  refine ⟨b, bits, rules_of bits hj hi z.1 (by omega) (by omega) ?_, hj, hi, z.2.2.2, f.2.2, by rw [f.1, ← q, show b 0 = s from rfl]; ring⟩
  simp only [Plain, v, Nat.reduceLT, and_self, z.2]
  by_cases c : t = 28
  · obtain ⟨rfl, rfl, rfl, rfl⟩ : t = 28 ∧ m = 0 ∧ y = 0 ∧ e = 1 := by omega
    exact p.2.2 rfl
  rw [show (if t = 24 then 1 else 0 : ℤ) = if m < 256 then 1 else 0 by omega, show (if t = 26 then 1 else 0) = if m < 256 then 0 else (e : ℤ) by omega, if_neg c]
  obtain ⟨p1, p2, p3, p4, q1, q2, q3, q4, t1, t2, t3, t4, t5, t6, u1, -⟩ := p.1
  replace w : ∀ i < 13, x i ≤ 1 := fun i _ => (w i).2
  each_bit w; exact ⟨p1, p2, p3, p4, q1, q2, q3, q4, t1, t2, t3, t4, t5, t6, u1, by clear * - w; omega⟩
/-- Half cell n at the level k. -/
def Coded (n : ℤ) (k : ℕ) (huge : ℤ) : Prop := huge = 1 ∧ k = 63 ∧ (n = 2040 ∨ n = -2041) ∨ huge = 0 ∧ k ≤ 63 ∧ -8192 ≤ n ∧ n < 8192 ∧ (k = 0 ∨ 512 ≤ n ∨ n < -512) ∧ (k = 63 → -2040 ≤ n ∧ n < 2040)
theorem cell_of {n k huge} (h : Coded n k huge) : ∃ b, Bits b 44 ∧ (∀ r ∈ reading.rules, r.val b = 0) ∧ State b 30 7 (k / 8) ∧ State b 37 7 (k % 8) ∧ b 1 = n % 2 ∧ 2 * reading.edge.val b = n + b 1 ∧ b 28 + b 29 = huge := by
  unfold Coded at h
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = max n (-1 - n) / 2 - 1020 * huge := ⟨Int.toNat _, Int.toNat_of_nonneg (by omega)⟩
  obtain ⟨b, a1, a2, a3, a4, a⟩ := planes_of (m := m) (e := if m < 256 ∨ k = 63 then 1 else 0) (t := if huge = 1 then 28 else if m < 256 then 24 else if k = 63 then 26 else 30) (k := k) (s := if n < 0 then 1 else 0)
    (y := max n (-1 - n) % 2) (by split_ifs <;> omega) (by split_ifs <;> omega)
  exact ⟨b, a1, a2, a3, a4, by split_ifs at a <;> omega⟩
end Store
theorem Entry.store_named (s : E.shape = .store) (ok : E.ok) (w : |S| ≤ 2 ^ (8 - E.first)) : ∃ c, E.Named c S := by
  have is : E.cell = Store.reading := by rw [cell, s]; rfl
  have hh := (of_decide_eq_true ok).2.2.2.2.1 s
  have fin (n : ℤ) (k : ℕ) (huge : ℤ) (h : Store.Coded n k huge) (g : let δ := S - (n + n % 2 : ℤ) * 2 ^ (4 * k - 135 : ℤ); (n % 2 = 0 ∧ 0 ≤ δ ∨ n % 2 = 1 ∧ δ < 0) ∧ Within δ (if huge = 1 then 9 - E.first else 4 * k - 135)) : ∃ c, E.Named c S := by
    obtain ⟨b, bits, r, hj, hi, p, q, o⟩ := Store.cell_of h
    have β : E.boundary b = (n + n % 2 : ℤ) * 2 ^ (4 * k - 135 : ℤ) := by
      rw [← p, ← q]; simp only [boundary, scale, is]; generalize Store.reading.edge.val b = y; simp only [Store.reading, hj.pick, hi.pick, Lin.val_zero]; push_cast
      rw [show (16 : ℚ) = 2 ^ 4 by norm_num, ← pow_mul, show (4 * k - 135 : ℤ) = (32 * (k / 8) + 4 * (k % 8) : ℕ) - 135 by omega, zpow_sub₀ two_ne_zero, zpow_natCast]; ring
    have l : E.cell.level.val b = k ∧ E.cell.outer.val b = (huge) ∧ E.cell.side.val b = n % 2 ∧ E.cell.unit = 134 := by
      simp [is, Store.reading, Store.level, State.state hj, State.state hi, o, p]; omega
    refine ⟨b, is ▸ bits, is ▸ r, by rw [β, l.2.2.1]; exact g.1, ?_⟩
    simp only [l, β, Store.Coded] at h ⊢; split_ifs at g; exacts [.inr ⟨by omega, .inl (by omega), g.2⟩, .inl ⟨by omega, by omega, g.2.mono (by omega)⟩]
  by_cases a : 2040 * 2 ^ 117 ≤ S; · exact fin 2040 63 1 (by simp [Store.Coded]) ⟨.inl ⟨rfl, by norm_num; linarith⟩, .of_abs w (abs_le_abs (by norm_num) (by norm_num; linarith)) (by simp)⟩
  by_cases a' : S < -2040 * 2 ^ 117
  · exact fin (-2041) 63 1 (by simp [Store.Coded]) ⟨.inr ⟨rfl, by norm_num; linarith⟩, .of_abs w (abs_neg S ▸ abs_le_abs (by norm_num; linarith) (by norm_num)) (by simp)⟩
  obtain ⟨k, p, q⟩ := exists_level S (-126)
  have := q.imp_right (show Within S 128 from ⟨by norm_num; linarith, by norm_num; linarith⟩).lt
  refine fin ⌊S / 2 ^ (4 * k - 135 : ℤ)⌋ k 0 ?_ (in_half rfl rfl)
  have p := (within_floor (u := 4 * k - 135) 13).1 (p.mono (by omega)); have q := q.imp_right fun q => mt (within_floor (u := 4 * k - 135) 9).2 fun w => q (w.mono (by omega))
  refine .inr ⟨rfl, by omega, p.1, p.2, by omega, ?_⟩
  rintro rfl; rw [Int.le_floor, Int.floor_lt]; norm_num; constructor <;> linarith

theorem Entry.decay_named (s : E.shape = .decay) (w : |S| ≤ 2 ^ (8 - E.first)) (masked : Prop) [Decidable masked] (h : masked ∨ 0 ≤ S) : ∃ c, E.Named c S ∧ E.cell.masked.val c = if masked then 1 else 0 := by
  have is : E.cell = Decay.reading := by rw [cell, s]; rfl
  have fin (j i m : ℕ) (y : ℤ) (h : j ≤ 20 ∧ i ≤ 7 ∧ m < 256 ∧ (18 ≤ j → i = 0 ∧ m = 0 ∧ y = if j = 20 then 1 else 0) ∧ (masked ↔ 19 ≤ j)) (δ) (e : δ = S - (if j < 19 then 2048 * j + 256 * i + m + y else 0 : ℤ) / 2 ^ 8)
      (g : (y = 0 ∧ 0 ≤ δ ∨ y = 1 ∧ δ < 0) ∧ Within δ (if 18 ≤ j then 9 - E.first else -9)) : ∃ c, E.Named c S ∧ E.cell.masked.val c = if masked then 1 else 0 := by
    let b k : ℤ := if k = 0 then y else if k < 19 then (wires m).getD k 0 else if k < 39 then (if k = 18 + j then 1 else 0) else if k = 38 + i then 1 else 0
    have hj : State b 19 20 j := ⟨h.1, fun i _ => by simp only [b]; omega⟩
    have hi : State b 39 7 i := ⟨h.2.1, fun i _ => by simp only [b]; omega⟩
    have p := (show ∀ m < 256, let x := ((wires (m : ℕ)).getD · 0); (∀ k < 19, x k = 0 ∨ x k = 1) ∧ spell x 1 8 = m ∧ ∀ r ∈ Decay.reading.rules.drop 5, r.val x = 0 by decide +kernel) m h.2.2.1
    have v (k) (l : 0 < k ∧ k < 19) : b k = (wires m).getD k 0 := by simp only [b, l.1.ne', l.2, if_true, if_false]
    have n : spell b 1 8 = m := (spell_congr fun k _ => v _ (by omega)).trans p.2.1
    have b0 : b 0 = y := rfl
    have x : b 36 = _ := hj.2 17 (by omega); have x' : b 37 = _ := hj.2 18 (by omega); have z : b 38 = _ := hj.2 19 (by omega)
    have β : S - E.boundary b = δ := by
      simp only [e, boundary, is, Decay.reading, val_add, val_sub, val_mul, val_plane, val_number, hj.pick, State.state hi, n, b0, z, Lin.val_zero, Int.cast_zero, mul_zero, zero_mul, add_zero]; congr 3; omega
    refine ⟨b, ⟨fun k _ => by have := p.1 k; have := g.1.imp (·.1) (·.1); simp only [b] at *; omega, fun r c => ?_, by simpa [β, is, Decay.reading, b0] using g.1, ?_⟩, by simp [is, Decay.reading, State.among hj, h]⟩
    · rw [is] at c; obtain c | c := List.mem_append.1 c; swap
      · exact (never_congr fun q k x y => v _ ((show ∀ r ∈ Decay.reading.rules.drop 5, ∀ q ∈ r, ∀ x ∈ q.1.ks ++ q.2.ks, 0 < x.1 ∧ x.1 < 19 by decide +kernel) r c q k x y)).trans (p.2.2 r c)
      clear ‹r ∈ Decay.reading.rules›; revert r; simp only [List.forall_mem_cons, State.hot hj, State.hot hi, val_never, val_add, val_sub, val_plane, Lin.val_one, State.among hj, show (number 39 7).val b = _ from hi.weighed _, val_number, n, x, x', z, b0, mul_eq_zero, decide_eq_true_eq]
      exact ⟨trivial, trivial, by omega, by omega, by omega, nofun⟩
    simp only [β, is, Decay.reading, State.among hj, decide_eq_true_eq, Lin.val_zero]; split_ifs at g ⊢; exacts [.inr ⟨rfl, .inr (by omega), g.2⟩, .inl ⟨rfl, by omega, g.2⟩]
  by_cases m : masked
  · by_cases a : 0 ≤ S; exacts [fin 19 0 0 0 (by simp [m]) S (by simp) ⟨.inl ⟨rfl, a⟩, .of_abs w le_rfl (by simp)⟩, fin 20 0 0 1 (by simp [m]) S (by simp) ⟨.inr ⟨rfl, not_le.1 a⟩, .of_abs w le_rfl (by simp)⟩]
  replace h := h.resolve_left m
  by_cases a : 144 ≤ S; · exact fin 18 0 0 0 (by simp [m]) (S - 144) (by norm_num) ⟨.inl ⟨rfl, by linarith⟩, .of_abs w (abs_le_abs (by linarith) (by linarith)) (by simp)⟩
  obtain ⟨n, e⟩ := Int.eq_ofNat_of_zero_le (Int.floor_nonneg.2 (show 0 ≤ S / 2 ^ (-9 : ℤ) by positivity))
  have : (n : ℤ) < 73728 := e ▸ Int.floor_lt.2 (by norm_num; linarith)
  refine fin (n / 4096) (n / 512 % 8) (n % 512 / 2) (n % 2) (by simp only [m, false_iff]; omega) _ ?_ (by rw [if_neg (by omega)]; exact in_half e rfl)
  rw [if_pos (by omega), show (n + n % 2 : ℤ) = 2 * (2048 * (n / 4096 : ℕ) + 256 * (n / 512 % 8 : ℕ) + (n % 512 / 2 : ℕ) + n % 2) by omega, Int.cast_mul]; norm_num; ring
end KL.Bf16
