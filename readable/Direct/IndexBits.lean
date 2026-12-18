-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- eq as a product over digits, and sums that pick one entry. -/
import Protocol.Planes
import KL.Sums
namespace Readable
open Finset
variable {R κ : Type} [CommRing R] (val : κ → R)
/-- eqAtV for any coins. -/
def eqBy (r : List κ) (i : ℕ) : R := (r.mapIdx fun b k => if i / 2 ^ b % 2 = 1 then val k else 1 - val k).prod
@[simp] theorem eqBy_nil (i) : eqBy val [] i = 1 := rfl
theorem eqBy_cons (k r i) : eqBy val (k :: r) i = (if i % 2 = 1 then val k else 1 - val k) * eqBy val r (i / 2) := by
  simp [eqBy, List.mapIdx_cons, pow_succ', Nat.div_div_eq_div_mul]
theorem eqBy_cut (n) : ∀ r i, eqBy val r i = eqBy val (r.take n) (i % 2 ^ n) * eqBy val (r.drop n) (i / 2 ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rintro (_ | ⟨k, r⟩) i; · simp
    rw [List.take_succ_cons, List.drop_succ_cons, eqBy_cons, eqBy_cons, ih r, pow_succ', Nat.mod_mul_right_mod,
      Nat.mod_mul_right_div_self, Nat.div_div_eq_div_mul, mul_assoc]
theorem eqBy_split {n l} (r h) (lt : l < 2 ^ n) : eqBy val r (2 ^ n * h + l) = eqBy val (r.take n) l * eqBy val (r.drop n) h := by
  rw [eqBy_cut val n, Nat.mul_add_mod, Nat.mod_eq_of_lt lt, Nat.mul_add_div (by omega), Nat.div_eq_of_lt lt, add_zero]
theorem eqBy_append {r : List κ} {l} (r' h) (lt : l < 2 ^ r.length) :
    eqBy val (r ++ r') (2 ^ r.length * h + l) = eqBy val r l * eqBy val r' h := by simp [eqBy_split val _ _ lt]
theorem eqBy_total : ∀ r : List κ, ∑ i ∈ range (2 ^ r.length), eqBy val r i = 1
  | [] => by simp
  | k :: r => by
    rw [List.length_cons, pow_succ, KL.sum_range_mul, ← eqBy_total r]
    refine sum_congr rfl fun i _ => ?_
    simp [sum_range_succ, eqBy_cons, show (2 * i + 1) / 2 = i by omega]; ring
@[simp] theorem starts_nil (a) : starts [] a = [] := rfl
@[simp] theorem starts_cons (n l a) : starts (n :: l) a = a :: starts l (a + n) := by cases l <;> simp [starts]
@[simp] theorem starts_length (l a) : (starts l a).length = l.length := by simp [starts]
/-- eq of a number is the product of eq of its digits. -/
theorem eqBy_digits (r : List κ) (i) : ∀ (bits : List ℕ) low, eqBy val (r.drop low) (i / 2 ^ low) =
    ((bits.zip (starts bits low)).map fun q => eqBy val ((r.drop q.2).take q.1) (i / 2 ^ q.2 % 2 ^ q.1)).prod *
      eqBy val (r.drop (low + bits.sum)) (i / 2 ^ (low + bits.sum))
  | [], _ => by simp
  | n :: bits, low => by
    rw [eqBy_cut val n, List.drop_drop, Nat.div_div_eq_div_mul, ← pow_add, eqBy_digits r i bits]; simp [mul_assoc, add_assoc]
theorem digitBits_sum (n) {count} (h : 0 < count) : (digitBits n count).sum = n := by
  have := Nat.mod_lt n h
  rw [digitBits, ← sum_range_eq_list, sum_add_distrib, sum_const, card_range, ← card_filter,
    show filter (· < n % count) (range count) = range (n % count) by ext; simp; omega, card_range]
  exact Nat.div_add_mod ..
where sum_range_eq_list {f : ℕ → ℕ} {n} : ∑ i ∈ range n, f i = ((List.range n).map f).sum := rfl
@[simp] theorem log2_pow (n) : log2 (2 ^ n) = n := Nat.clog_pow 2 n one_lt_two
theorem le_log2 (n) : n ≤ 2 ^ log2 n := Nat.le_pow_clog one_lt_two n
theorem log2_mul (n) {m} (h : 0 < m) : log2 (2 ^ n * m) = n + log2 m := by
  refine le_antisymm ((Nat.clog_le_iff_le_pow one_lt_two).2 (pow_add 2 n _ ▸ Nat.mul_le_mul_left _ (le_log2 m))) ?_
  have a : n ≤ log2 (2 ^ n * m) := (log2_pow n).symm.trans_le (Nat.clog_mono_right _ (Nat.le_mul_of_pos_right _ h))
  obtain ⟨d, e⟩ := Nat.exists_eq_add_of_le a
  have := le_log2 (2 ^ n * m)
  rw [e, pow_add] at this; rw [e]
  exact Nat.add_le_add_left ((Nat.clog_le_iff_le_pow one_lt_two).2 (Nat.le_of_mul_le_mul_left this (by positivity))) _
theorem sum_same {n a} (h : a < n) (f : ℕ → R) : ∑ i ∈ range n, (if i = a then 1 else 0) * f i = f a := by simp [h]
theorem sum_same' {n a} (h : a < n) (f : ℕ → R) : ∑ i ∈ range n, (if a = i then 1 else 0) * f i = f a := by simp [h]
end Readable
