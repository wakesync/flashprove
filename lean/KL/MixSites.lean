-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/MixSites.lean: what the sites of squares, sigmoids, signs, floors and roundings give, and the sizes of their values. -/
import KL.Bf16Fill
import KL.Bf16Plates
namespace KL.Bf16
open Spec Lin
variable {c : Site} {x : Dy} {L : World} {e : Env} (h : (c.rules x).At L e) (m : c.entry ∈ entries)
include h m
theorem squared (k : c.entry.shape = .square ∧ c.first + c.entry.width ≤ c.width := by exact ⟨rfl, le_rfl⟩) : c.value.val L e = square (x.val L e) := by
  have z := (List.forall_mem_append.1 h.exact.zero).2
  simp only [Site.parts, k.1, Site.scaled, Site.is, List.forall_mem_cons, Dy.val_sub, Dy.val_mul, Dy.val_whole, Dy.val_two, Site.val_form, sub_eq_zero] at z
  rw [← (Site.loose (entries_ok _ m).1 k.2 h).1.square k.1 (entries_ok _ m).1, Entry.squared]; simp only [z, zpow_neg, zpow_ofNat, div_eq_mul_inv]
theorem scored (k : c.entry.shape = .logistic ∧ c.first + c.entry.width ≤ c.width := by exact ⟨rfl, le_rfl⟩) : c.value.val L e = logistic (x.val L e) :=
  have ok := (entries_ok _ m).1; have l := Site.loose ok k.2 h; (l.2.2.1 (by simp [Site.outs, k.1])).trans (l.1.logistic k.1 ok)
theorem floored (k : c.entry.shape = .floor ∧ c.first + c.entry.width ≤ c.width := by exact ⟨rfl, le_rfl⟩) : c.value.val L e = blunt (x.val L e) :=
  have ok := (entries_ok _ m).1; have l := Site.loose ok k.2 h; (l.2.2.1 (by simp [Site.outs, k.1])).trans (l.1.floor k.1 ok)
theorem signed (k : c.entry.shape = .either ∧ c.first + c.entry.width ≤ c.width := by exact ⟨rfl, le_rfl⟩) :
    ((c.form (plane 0)).val L e = if x.val L e < 0 then 1 else 0) ∧ (c.form c.entry.zero).val L e = if x.val L e = 0 then 1 else 0 := by
  simpa using (Site.loose (entries_ok _ m).1 k.2 h).1.either k.1 (entries_ok _ m).1
theorem rounded (k : c.entry.shape = .whole ∧ c.first + c.entry.width ≤ c.width := by exact ⟨rfl, le_rfl⟩) : let S := x.val L e; Within S 14 ∧ (c.part "size").val L e = ⌊S + 1 / 2⌋ ∧
    ((c.part "highest").val L e = 0 ∧ Within S 13 ∨ (c.part "highest").val L e = 1 ∧ ¬Within S 13) := by
  have z := (List.forall_mem_append.1 h.exact.zero).2
  simp only [Site.parts, k.1, Site.is, List.forall_mem_cons, Dy.val_sub, Dy.val_whole, Site.val_form, sub_eq_zero] at z
  simpa only [z, Int.cast_inj, Int.cast_eq_zero, Int.cast_eq_one] using (Site.loose (entries_ok _ m).1 k.2 h).1.whole k.1 (entries_ok _ m).1
omit h m
theorem blunt_short (y) : Short (blunt y) := by
  unfold blunt; split_ifs with a; swap; · exact nearest_short _
  have := Int.floor_le (2 ^ 29 * y + 1 / 2); have := Int.lt_floor_add_one (2 ^ 29 * y + 1 / 2); generalize ⌊2 ^ 29 * y + 1 / 2⌋ = r at *
  exact ⟨.mono ⟨_, rfl⟩, abs_le.2 ⟨by linarith [a.1], by linarith [a.2]⟩⟩
theorem square_is (y) : Grid 42 (square y) ∧ 0 ≤ square y ∧ square y ≤ 2 ^ 30 := by
  have k {z : ℚ} (g : Grid 21 z) (l : 0 ≤ z ∧ z ≤ 2 ^ 15) : Grid 42 (z ^ 2) ∧ 0 ≤ z ^ 2 ∧ z ^ 2 ≤ 2 ^ 30 := ⟨sq z ▸ g.mul g, sq_nonneg _, (pow_le_pow_left₀ l.1 l.2 2).trans_eq (by norm_num)⟩
  unfold square; split_ifs with a b d
  · exact k ⟨0, by simp⟩ (by simp)
  · exact k (.mono ⟨_, rfl⟩) ⟨div_nonneg (Int.cast_nonneg (Int.floor_nonneg.2 (by linarith))) (by positivity), by have := Int.floor_le (2 ^ 20 * y); generalize ⌊2 ^ 20 * y⌋ = r at *; linarith⟩
  swap; · exact k (.mono (p := 0) ⟨32760, by norm_num⟩) (by norm_num)
  obtain ⟨n, p, q⟩ := exists_level y (-13)
  have := q.imp_right (show Within y 15 from ⟨by norm_num; linarith, by norm_num; linarith⟩).lt
  replace q : ¬Within y (-13 + 4 * n) := q.elim (by rintro rfl w; exact b (w.2.trans_eq (by norm_num))) id
  have p := (within_floor (u := 4 * n - 21) 12).1 (p.mono (by omega)); have q := mt (within_floor (u := 4 * n - 21) 8).2 fun w => q (w.mono (by omega))
  rw [show (2 : ℚ) ^ (4 * n - 21 : ℤ) = 1 / 2 ^ 21 * 16 ^ n by rw [zpow_sub₀ two_ne_zero, zpow_mul, zpow_natCast]; norm_num; ring] at p q
  have f := half_floor y (2 * (1 / 2 ^ 21 * 16 ^ n)); have z : 0 ≤ ⌊y / (2 * (1 / 2 ^ 21 * 16 ^ n))⌋ := Int.floor_nonneg.2 (div_nonneg (not_lt.1 a) (by positivity))
  rw [mul_div_cancel_left₀ _ two_ne_zero] at f
  rw [cellWidth_eq (k := n) rfl (by omega), centre]
  generalize ⌊y / (2 * _)⌋ = r at *
  have : (r : ℚ) ≤ 2047 := by exact_mod_cast (by omega)
  have := mul_le_mul (add_le_add_left this (1 / 2)) (pow_le_pow_right₀ (show (1 : ℚ) ≤ 16 by norm_num) (show n ≤ 6 by omega)) (by positivity) (by norm_num)
  exact k ⟨(2 * r + 1) * 16 ^ n, by push_cast; ring⟩ ⟨by positivity, by linarith⟩
end KL.Bf16
