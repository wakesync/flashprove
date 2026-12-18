-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/MixFit.lean: each sum in range has a cell of a square, a sigmoid, a sign and a count. -/
import KL.Bf16FitGate
import KL.MixCells
namespace KL.Bf16.Entry
open Spec Lin Finset
variable {E : Entry} {S : ℚ}
theorem either_named (s : E.shape = .either) (w : Within S (9 - E.first)) : E.Named (fun _ => if S < 0 then 1 else 0) S := by
  have this (b) : E.boundary b = 0 := by simp [boundary, cell, s, Shape.reading]
  exact ⟨fun _ _ => by omega, by simp [cell, s, Shape.reading], by simpa [this, cell, s, Shape.reading] using le_or_gt .., by simpa [this, cell, s, Shape.reading]⟩
theorem whole_named (s : E.shape = .whole) (w : Within S 14) : ∃ c, E.Named c S := by
  have is : E.cell = Count.reading := by rw [cell, s]; rfl
  have r := (within_floor (u := -2) 16).1 w
  generalize hn : ⌊S / 2 ^ (-2 : ℤ)⌋ = n at r
  obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ n / 32768 % 4 by omega)
  let b k : ℤ := if k < 2 then bit n k else if k < 15 then bit (n / 4) (k - 2) else if k = 14 + j then 1 else 0
  have st : State b 15 3 j := ⟨by omega, fun k _ => by simp only [b]; split_ifs <;> omega⟩
  have sp : spell b 2 13 = n / 4 % 2 ^ 13 := (spell_congr (first' := 0) fun k m => by simp only [b]; rw [if_neg (by omega), if_pos (by omega)]; simp).trans (spell_bit _ 13)
  have b0 : b 0 = n % 2 := by simp [b, bit]
  have b1 : b 1 = n / 2 % 2 := by simp [b, bit]
  have g := in_half hn b0
  rw [show (n + b 0 : ℤ) * (2 : ℚ) ^ (-2 : ℤ) = E.boundary b by
    rw [show n + b 0 = 2 * Count.reading.line.val b by simp only [Count.reading, Count.floor, val_add, val_mul, val_plane, val_number, st.pick, sp, b0, b1]; omega]
    simp only [boundary, is, show Count.reading.edge = 0 from rfl, show Count.reading.lineUnit = 1 from rfl, Lin.val_zero]; push_cast; ring] at g
  exact ⟨b, fun k _ => by simp only [b]; split_ifs <;> first | exact bit_bits _ _ _ (Nat.lt_succ_self _) | simp, is ▸ List.forall_mem_singleton.2 (State.hot st), by simpa [is, Count.reading] using g.1, .inl (by simpa [is, Count.reading] using g.2)⟩
open Logistic in
theorem logistic_named (s : E.shape = .logistic) (w : |S| ≤ 2 ^ (8 - E.first)) : ∃ c, E.Named c S := by
  have is : E.cell = reading := by rw [cell, s]; rfl
  have e := ends
  have fin (j : ℕ) (l : j ≤ most) (m y : ℤ) (h : (0 ≤ m ∧ m < (knot j).width) ∧ (j = 0 → y = 1) ∧ (j = most → y = 0)) (δ) (d : δ = S - ((knot j).start + m + y : ℤ) / 2 ^ 13)
      (g : (y = 0 ∧ 0 ≤ δ ∨ y = 1 ∧ δ < 0) ∧ Within δ (if j = 0 ∨ j = most then 9 - E.first else -14)) : ∃ c, E.Named c S := by
    let b k : ℤ := if k = 0 then y else if k < 15 then bit m (k - 1) else if k = 14 + j then 1 else 0
    have st : State b 15 most j := ⟨l, fun k _ => by simp only [b]; split_ifs <;> omega⟩
    obtain ⟨k, hk, wd⟩ := widths j l
    have := Nat.pow_le_pow_right two_pos hk
    have sp : spell b 1 14 = m := (spell_congr (first' := 0) fun k m => by simp only [b]; rw [if_neg (by omega), if_pos (by omega)]; simp).trans ((spell_bit m 14).trans (by omega))
    have bits : Bits b (15 + most) := fun k _ => by simp only [b]; split_ifs <;> first | exact bit_bits _ _ _ (Nat.lt_succ_self _) | exact g.1.imp And.left And.left | simp
    have β : S - E.boundary b = δ := by simp [d, boundary, is, reading, of, st.pick, sp, b]
    refine ⟨b, is ▸ bits, is ▸ (rules_iff bits st).2 ⟨h.2.1, h.2.2, sp ▸ h.1.2⟩, by simpa [β, is, reading, b] using g.1, ?_⟩
    simp only [β, is, reading, State.among st, decide_eq_true_eq, Lin.val_zero]; split_ifs at g ⊢; exacts [.inr ⟨rfl, .inr (by omega), g.2⟩, .inl ⟨rfl, by omega, g.2⟩]
  by_cases a : S < -88
  · exact fin 0 (Nat.zero_le _) 0 1 ⟨by omega, fun _ => rfl, nofun⟩ (S + 88) (by rw [e.1]; norm_num) ⟨.inr ⟨rfl, by linarith⟩, .of_abs w (abs_neg S ▸ abs_le_abs (by linarith) (by linarith)) (by simp)⟩
  by_cases a' : 18 ≤ S
  · exact fin most le_rfl 0 0 ⟨by omega, nofun, fun _ => rfl⟩ (S - 18) (by rw [e.2.2.1]; norm_num) ⟨.inl ⟨rfl, by linarith⟩, .of_abs w (abs_le_abs (by linarith) (by linarith)) (by simp)⟩
  have y : -1441792 ≤ ⌊S / 2 ^ (-14 : ℤ)⌋ ∧ ⌊S / 2 ^ (-14 : ℤ)⌋ < 294912 := by rw [Int.le_floor, Int.floor_lt]; norm_num; constructor <;> linarith
  generalize hn : ⌊S / 2 ^ (-14 : ℤ)⌋ = n at y
  obtain ⟨j, l, h⟩ := cover (c := n / 2) (by omega)
  have : j ≠ 0 ∧ j ≠ most := by constructor <;> rintro rfl <;> omega
  refine fin j l (n / 2 - (knot j).start) (n % 2) (by omega) _ ?_ (by rw [if_neg (by omega)]; exact in_half hn rfl)
  rw [show n + n % 2 = 2 * ((knot j).start + (n / 2 - (knot j).start) + n % 2) by omega, Int.cast_mul]; norm_num; ring
theorem square_named (s : E.shape = .square) (ok : E.ok) (w : Within S (9 - E.first)) : ∃ c, E.Named c S := by
  have is : E.cell = Square.reading := by rw [cell, s]; rfl
  have hh := (of_decide_eq_true ok).2.2.1.2.1 s
  have fin (n : ℤ) (k : ℕ) (h : n = -1 ∧ k = 0 ∨ n = 4096 ∧ k = 6 ∨ 0 ≤ n ∧ n < 4096 ∧ k ≤ 6 ∧ (k = 0 ∨ 256 ≤ n)) (g : let δ := S - (n + n % 2 : ℤ) * 2 ^ (4 * k - 21 : ℤ)
      (n % 2 = 0 ∧ 0 ≤ δ ∨ n % 2 = 1 ∧ δ < 0) ∧ Within δ (if n = -1 ∨ n = 4096 then 9 - E.first else 4 * k - 21)) : ∃ c, E.Named c S := by
    let x := bit (max (n / 2) 0)
    let b i : ℤ := if i = 0 then n % 2 else if i < 12 then x (i - 1) else if (if i < 16 then i = 12 ∧ 3 ≤ x 7 + x 8 + x 9 + x 10 ∨ i = 13 ∧ 0 ≤ n ∧ n < 256 ∨ i = 14 ∧ n = -1 ∨ i = 15 ∧ n = 4096 else i = 15 + k) then 1 else 0
    have sp : spell b 1 11 = max (n / 2) 0 % 2 ^ 11 := (spell_congr (first' := 0) fun k m => by simp only [b]; rw [if_neg (by omega), if_pos (by omega)]; simp [x]).trans (spell_bit _ 11)
    have v : b 0 = n % 2 ∧ (b 13 = if 0 ≤ n ∧ n < 256 then 1 else 0) ∧ (b 14 = if n = -1 then 1 else 0) ∧ b 15 = if n = 4096 then 1 else 0 := by simp [b]
    have F : Square.Facts b k := ⟨⟨by omega, fun i _ => by clear h v sp; interval_cases i <;> simp [b] <;> omega⟩,
      by simp only [sp, v]; clear v sp; rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | h; exacts [by decide, by decide, if c : n < 256 then .inr (.inl (by omega)) else .inl (by omega)], by simp [b]⟩
    have bits : Bits b 22 := fun k _ => by clear h v sp; simp only [b]; split_ifs <;> first | exact bit_bits _ _ _ (Nat.lt_succ_self _) | omega
    have β : E.boundary b = (n + n % 2 : ℤ) * 2 ^ (4 * k - 21 : ℤ) := by
      rw [show n + n % 2 = 2 * Square.reading.edge.val b by simp only [Square.reading, val_add, val_sub, val_mul, val_plane, val_number, sp, v]; clear v sp; omega]
      simp only [boundary, scale, is]; generalize Square.reading.edge.val b = y; simp only [Square.reading, F.lower.pick, Lin.val_zero, Lin.val_one]; push_cast
      rw [zpow_sub₀ two_ne_zero, zpow_mul, zpow_natCast]; ring
    refine ⟨b, is ▸ bits, is ▸ (Square.rules_iff bits F.lower).2 F, by simpa only [β, is, Square.reading, val_plane, v] using g.1, ?_⟩
    simp only [β, is, Square.reading, val_add, val_mul, val_plane, State.state F.lower, v]
    clear v sp; split_ifs at g; exacts [.inr ⟨by omega, .inr (by omega), g.2⟩, .inl ⟨by omega, by omega, g.2.mono (by omega)⟩]
  by_cases a : S < 0; · exact fin (-1) 0 (by simp) ⟨.inr ⟨rfl, by simpa⟩, by simpa⟩
  by_cases a' : 2 ^ 15 ≤ S; · exact fin 4096 6 (by simp) ⟨.inl ⟨rfl, by norm_num; linarith⟩, (neg_nonpos.2 (by positivity)).trans (by norm_num; linarith), lt_trans (by norm_num) w.2⟩
  obtain ⟨k, p, q⟩ := exists_level S (-13)
  have := q.imp_right (show Within S 15 from ⟨by norm_num; linarith, by norm_num; linarith⟩).lt
  have p := (within_floor (u := 4 * k - 21) 12).1 (p.mono (by omega)); have q := q.imp_right fun q => mt (within_floor (u := 4 * k - 21) 8).2 fun w => q (w.mono (by omega))
  have : 0 ≤ ⌊S / 2 ^ (4 * k - 21 : ℤ)⌋ := Int.floor_nonneg.2 (div_nonneg (not_lt.1 a) (by positivity))
  exact fin ⌊S / 2 ^ (4 * k - 21 : ℤ)⌋ k (by omega) (by rw [if_neg (by omega)]; exact in_half rfl rfl)
theorem floor_named (s : E.shape = .floor) (ok : E.ok) (w : |S| ≤ 2 ^ (8 - E.first)) : ∃ c, E.Named c S := by
  have is : E.cell = Floor.reading := by rw [cell, s]; rfl
  have hh := (of_decide_eq_true ok).2.2.1.2.2.2.2 s
  have fin (n : ℤ) (k : ℕ) (huge : ℤ) (h : 26 ≤ k ∧ Store.Coded n (if k = 26 then 0 else k) huge) (g : let δ := S - (n + n % 2 : ℤ) * 2 ^ (4 * k - 135 : ℤ); (n % 2 = 0 ∧ 0 ≤ δ ∨ n % 2 = 1 ∧ δ < 0) ∧ Within δ (if huge = 1 then 9 - E.first else 4 * k - 135)) : ∃ c, E.Named c S := by
    obtain ⟨a, bits, r, hj, hi, p, q, o⟩ := Store.cell_of h.2
    let b x := if k = 26 ∧ (x = 32 ∨ x = 38) then 1 else a x
    have x : a 32 = _ := hj.2 2 (by omega); have y : a 38 = _ := hi.2 1 (by omega)
    have lo (z) (m : z < 44) : Floor.low b z = a z := by
      by_cases e : k = 26 <;> simp only [Floor.low, b, e, if_true, if_false, true_and, false_and, true_or, or_true, and_true] at hj hi x y ⊢; swap; · exact if_neg (by clear * - x y e; split_ifs at x y <;> omega)
      split_ifs with c d; rotate_left; exacts [by omega, rfl, if d : z < 37 then (Nat.add_sub_cancel' c ▸ hj.2 (z - 30) (by omega) :).symm else (Nat.add_sub_cancel' (not_lt.1 d) ▸ hi.2 (z - 37) (by omega) :).symm]
    replace bits : Bits b 44 := fun x m => by have := bits x m; simp only [b]; omega
    replace hj : State b 30 7 (k / 8) := ⟨by have := hj.1; split_ifs at this <;> omega, fun x m => by have := hj.2 x m; simp only [b]; split_ifs at this ⊢ <;> first | omega | contradiction⟩
    replace hi : State b 37 7 (k % 8) := ⟨by omega, fun x m => by have := hi.2 x m; simp only [b]; split_ifs at this ⊢ <;> first | omega | contradiction⟩
    replace r := (Floor.rules_iff hj hi).2 ⟨by omega, fun x m => (never_congr fun q k x y => lo _ (Shape.store.inside.1 _ m q k x y)).trans (r x m)⟩
    rw [← val_congr fun x m => lo _ (Shape.store.inside.2 Store.reading.edge (by simp [Shape.reading]) x m), Floor.low_val _] at q
    simp only [← lo, Floor.low_at, Nat.reduceLT] at p q o
    clear_value b; clear lo x y
    have β : E.boundary b = (n + n % 2 : ℤ) * 2 ^ (4 * k - 135 : ℤ) := by
      rw [← p, ← q]; simp only [boundary, scale, is, Floor.reading]; generalize Store.reading.edge.val b = y; simp only [Store.reading, hj.pick, hi.pick, Lin.val_zero]; push_cast
      rw [show (16 : ℚ) = 2 ^ 4 by norm_num, ← pow_mul, show (4 * k - 135 : ℤ) = (32 * (k / 8) + 4 * (k % 8) : ℕ) - 135 by omega, zpow_sub₀ two_ne_zero, zpow_natCast]; ring
    have l : E.cell.level.val b = k ∧ E.cell.outer.val b = (huge) ∧ E.cell.side.val b = n % 2 ∧ E.cell.unit = 134 := by
      simp [is, Floor.reading, Store.reading, Store.level, State.state hj, State.state hi, o, p]; omega
    refine ⟨b, is ▸ bits, is ▸ r, by rw [β, l.2.2.1]; exact g.1, ?_⟩
    simp only [l, β, Store.Coded] at h ⊢; split_ifs at g; exacts [.inr ⟨by omega, .inl (by have := (h.2.resolve_right (by omega)).2.1; split at this <;> omega), g.2⟩, .inl ⟨by omega, by split_ifs at h <;> omega, g.2.mono (by omega)⟩]
  by_cases a : 2040 * 2 ^ 117 ≤ S; · exact fin 2040 63 1 (by simp [Store.Coded]) ⟨.inl ⟨rfl, by norm_num; linarith⟩, .of_abs w (abs_le_abs (by norm_num) (by norm_num; linarith)) (by simp)⟩
  by_cases a' : S < -2040 * 2 ^ 117
  · exact fin (-2041) 63 1 (by simp [Store.Coded]) ⟨.inr ⟨rfl, by norm_num; linarith⟩, .of_abs w (abs_neg S ▸ abs_le_abs (by norm_num; linarith) (by norm_num)) (by simp)⟩
  obtain ⟨k, p, q⟩ := exists_level S (-22)
  have := q.imp_right (show Within S 128 from ⟨by norm_num; linarith, by norm_num; linarith⟩).lt
  refine fin ⌊S / 2 ^ (4 * (k + 26 : ℕ) - 135 : ℤ)⌋ (k + 26) 0 ⟨by omega, ?_⟩ (in_half rfl rfl)
  have p := (within_floor (u := 4 * (k + 26 : ℕ) - 135) 13).1 (p.mono (by omega)); have q := q.imp_right fun q => mt (within_floor (u := 4 * (k + 26 : ℕ) - 135) 9).2 fun w => q (w.mono (by omega))
  refine .inr ⟨rfl, by split <;> omega, p.1, p.2, by split <;> omega, fun e => ?_⟩
  obtain rfl : k = 37 := by split at e <;> omega
  rw [Int.le_floor, Int.floor_lt]; norm_num; constructor <;> linarith

end KL.Bf16.Entry
