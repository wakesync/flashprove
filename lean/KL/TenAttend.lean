-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/TenAttend.lean: k and v are forced (after IntsAttend). -/
import KL.TenDeviceRules
namespace KL.Ten
open Finset Function Spec
open Nemotron hiding cell
open Ints hiding keys keys_laid abs_gap coarse_far
variable {W W' : World} {e : Env} {B : Batch} {a s t i : ℕ} {D : Data} {v : Value}

theorem keys_laid (ok : v.ok) {K n y x} (h : (keys B i K n v y x).own.At W e) {b} (hb : b = planes W ⟨.cell, i, "keys"⟩ (vals e (tok B K))) : Bits b (n + v.shift + v.bits + v.excess + 1) ∧ ∃ Z, prime ∣ x.val W e - Z ∧ |Z| ≤ 2 ^ 60 ∧
    spell b (n + v.shift) v.bits = v.code Z ∧ Z + 2 ^ (v.shift - 1) = spell b n v.shift + 2 ^ v.shift * (spell b (n + v.shift) v.bits + 2 ^ (v.bits - v.top) * signed b (n + v.shift + v.bits) v.excess - 2 ^ (v.bits - 1)) := by
  have o := of_decide_eq_true ok
  obtain ⟨r, z⟩ := tab_at h
  have T := clamp_top r (zero_cons.1 (zero_cons.1 z).2).2
  values [← hb] at r z T
  have c := spell_add (b := b) (first := n + v.shift) (v.bits - v.top) v.top
  rw [Nat.sub_add_cancel (by omega)] at c
  refine ⟨r, _ - 2 ^ (v.shift - 1), by convert z.2.1 using 1; rw [← sub_add, sub_add_eq_add_sub], ?_, ?_, sub_add_cancel ..⟩
  · have p {k m} (h : k ≤ m) : |(2 : ℤ) ^ k| ≤ 2 ^ m := (abs_of_pos (two_pow_pos _)).trans_le (two_pow_le h)
    have q {x y A B : ℤ} (h : |x| ≤ A) (h' : |y| ≤ B) : |x - y| ≤ A + B := (abs_sub ..).trans (add_le_add h h')
    exact (q (abs_add_le' ((r.abs_spell _ _).trans (two_pow_le o.2.1)) (abs_mul_le (p o.2.1) (q (abs_add_le' ((r.abs_spell _ _).trans (two_pow_le o.2.2.2.1))
      (abs_mul_le (p (m := 16) (by omega)) ((abs_signed r).trans (two_pow_le o.2.2.2.2.2)))) (p (m := 16) (by omega))))) (p (m := 20) (by omega))).trans (by norm_num)
  · rw [Value.code, Ints.round, sub_add_cancel, r.floor rfl, clamp_eq (r.spell (n + v.shift) _) T (by rw [← c]; ring), ← c]
theorem keys_forced (ok : v.ok) {K n y x} (h : (keys B i K n v y x).own.At W e) (hn : n ≤ 31) (hy : |y.val W e| ≤ 2 ^ 126) (hv : |x.val W e| ≤ 2 ^ 126) :
    W ⟨.cell, i, "k"⟩ (vals e (tok B K)) = round (y.val W e) n ∧ spell (planes W ⟨.cell, i, "keys"⟩ (vals e (tok B K))) (n + v.shift) v.bits = v.code (x.val W e) := by
  obtain ⟨-, Z, z, z', c, -⟩ := keys_laid ok h rfl
  rw [abs_le] at hv z'
  rw [sub_eq_zero.1 (zero_of_le z (by omega) (by omega))]
  exact ⟨rounded_forced (tab_at h).1 (whole_at h (.head _)) (by omega) (h.zero _ (.head _)) hy, c⟩
theorem Value.code_range (ok : v.ok) (x) : 0 ≤ v.code x ∧ v.code x < 2 ^ v.bits := Nat.sub_add_cancel (of_decide_eq_true ok).2.2.2.2.1 ▸ clamp_range ..
theorem Value.abs_of (ok : v.ok) (x) : |v.of x| ≤ 2 ^ (v.bits - 1) ∧ |v.of x| ≤ 2 ^ 15 := by
  have o := of_decide_eq_true ok; have := code_range ok x; have := two_pow_le (n := v.bits - 1) (m := 15) (by omega)
  have : (2 : ℤ) ^ v.bits = 2 ^ (v.bits - 1) * 2 := by rw [← pow_succ, Nat.sub_add_cancel o.2.2.1]
  simp only [Value.of, abs_le]; omega
theorem keys_one (ok : v.ok) {K n y x Format} (hn : n ≤ 31) (hy : ∀ u ∈ y.names ++ x.names, u ∉ (keys B i K n v y x).cell.table :: (keys B i K n v y x).inner) : (keys B i K n v y x).One D Format := by
  intro W W' e _ _ _ _ same h h' k hk
  by_cases c : k < n
  · exact rounded_one (tab_at h).1 (whole_at h (.head _)) (tab_at h').1 (whole_at h' (.head _)) (by omega) (h.zero _ (.head _)) (h'.zero _ (.head _))
      (y.val_congr e fun x m => same x (hy x (by simp [m]))) c
  obtain ⟨r, Z, z, z1, z2, z3⟩ := keys_laid ok h rfl
  obtain ⟨r', Y, y, y1, y2, y3⟩ := keys_laid ok h' rfl
  rw [x.val_congr e fun x m => same x (hy x (by simp [m]))] at y
  rw [abs_le] at z1 y1
  obtain rfl : Y = Z := by have := zero_of_le (z.sub y) (by omega) (by omega); omega
  values [keys, tab] at hk ⊢
  have u := split_inj (y3.symm.trans z3) (r.spell n _) (r'.spell n _)
  by_cases k < n + v.shift
  · exact r.inj r' u.1 (by omega) (by omega)
  by_cases k < n + v.shift + v.bits
  · exact r.inj r' (y2.trans z2.symm) (by omega) (by omega)
  · exact signed_inj r r' (mul_left_cancel₀ (two_pow_pos (v.bits - v.top)).ne' (by linarith [u.2])) (by omega) (by omega)
end KL.Ten
