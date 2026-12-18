-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The test of advice, on numbers. -/
import Direct.Match
import Direct.Slab
import Direct.World
import KL.ExactKit
noncomputable section
namespace Readable.Direct
open Finset Polynomial
variable {R ι : Type} [CommRing R] {n : ℕ}
theorem sum_lowBits (n w : ℕ) : ∑ b ∈ range w, (2 : R) ^ b * (if n.testBit b then 1 else 0) = (n % 2 ^ w : ℕ) := by
  induction w with
  | zero => simp [Nat.mod_one]
  | succ w ih => rw [Nat.mod_pow_succ, sum_range_succ, ih, ← Nat.toNat_testBit]; cases n.testBit w <;> simp
theorem exists_bits {x : ℕ → F} : ∀ {w}, (∀ k < w, Bit (x k)) → ∃ n < 2 ^ w, ∀ k < w, x k = if n.testBit k then 1 else 0
  | 0, _ => ⟨0, one_pos, nofun⟩
  | w + 1, h => by
    obtain ⟨n, lt, e⟩ := exists_bits (x := (x <| · + 1)) (w := w) fun k m => h (k + 1) (by omega)
    obtain z | z := h 0 (by omega) <;> [use 2 * n; use 2 * n + 1] <;> refine ⟨by omega, ?_⟩ <;> rintro (_ | k) m <;>
      simp [z, Nat.testBit_succ, Nat.mul_add_div] <;> exact e k (by omega)
/-- The digits of 16 bits. -/
def dig (n : ℕ) : ℕ[X] := ∑ d ∈ range 8, X ^ d * C (n / 2 ^ (16 * d) % 2 ^ 16)
theorem dig_at (Y : R) : aeval Y (dig n) = ∑ d ∈ range 8, Y ^ d * (n / 2 ^ (16 * d) % 2 ^ 16 : ℕ) := by simp [dig, -Nat.reducePow]
theorem dig_bits (Y : R) (h : n < 2 ^ 126) : ∑ k ∈ range 126, Y ^ (k / 16) * 2 ^ (k % 16) * (if n.testBit k then 1 else 0) =
    aeval Y (dig n) := by
  have top k (le : 126 ≤ k) := Nat.testBit_lt_two_pow (h.trans_le (Nat.pow_le_pow_right two_pos le))
  trans ∑ k ∈ range (8 * 16), Y ^ (k / 16) * 2 ^ (k % 16) * (if n.testBit k then 1 else 0)
  · rw [sum_range_succ _ 127, sum_range_succ _ 126, top 126 le_rfl, top 127 (by omega)]; simp
  rw [sum_digits, dig_at]
  refine sum_congr rfl fun d _ => ?_
  rw [← sum_lowBits, mul_sum]
  refine sum_congr rfl fun i m => ?_
  have := mem_range.1 m
  rw [show (16 * d + i) / 16 = d by omega, show (16 * d + i) % 16 = i by omega, Nat.testBit_div_two_pow, add_comm, mul_assoc]
theorem dig_base (h : n < 2 ^ 126) : aeval (2 ^ 16 : R) (dig n) = n := by
  rw [← dig_bits _ h, ← Nat.mod_eq_of_lt h, ← sum_lowBits, Nat.mod_eq_of_lt h]
  exact sum_congr rfl fun k _ => by rw [← pow_mul, ← pow_add, Nat.div_add_mod]
theorem dig_small : (dig n).natDegree ≤ 7 ∧ (dig n).eval 1 ≤ 2 ^ 19 := by
  refine ⟨natDegree_sum_le_of_forall_le _ _ fun d m => (natDegree_mul_C_le ..).trans ((natDegree_X_pow_le d).trans
      (by simp at m; omega)), ?_⟩
  simp only [dig, eval_finsetSum, eval_mul, eval_pow, eval_X, eval_C, one_pow, one_mul]
  exact (sum_le_card_nsmul _ _ (2 ^ 16) fun _ _ => (Nat.mod_lt _ (by omega)).le).trans (by simp)
variable (E : Finset ι) (u v w x : ι → ℕ)
/-- The polynomial S. -/
def testSum : ℕ[X] := ∑ e ∈ E, dig (u e) * dig (v e) * dig (w e) * dig (x e)
theorem testSum_degree : (testSum E u v w x).natDegree < 29 := Nat.lt_succ_of_le <| natDegree_sum_le_of_forall_le _ _ fun _ _ =>
  natDegree_mul_le_of_le (natDegree_mul_le_of_le (natDegree_mul_le_of_le dig_small.1 dig_small.1) dig_small.1) dig_small.1
theorem testSum_at (Y : R) : ∑ k ∈ range 29, Y ^ k * (testSum E u v w x).coeff k =
    ∑ e ∈ E, aeval Y (dig (u e)) * aeval Y (dig (v e)) * aeval Y (dig (w e)) * aeval Y (dig (x e)) := by
  simp only [← map_mul, ← map_sum]; rw [← testSum, aeval_eq_sum_range' (testSum_degree ..)]; simp [mul_comm]
theorem testSum_small (few : #E ≤ 2 ^ 48) (k) : (((testSum E u v w x).coeff k : ℕ) : F).valMinAbs = (testSum E u v w x).coeff k
    := by
  have : (testSum E u v w x).coeff k ≤ 2 ^ 48 * (2 ^ 19 * 2 ^ 19 * 2 ^ 19 * 2 ^ 19) := calc
    _ ≤ (testSum E u v w x).eval 1 := by
      rw [eval_eq_sum_range' (n := k + 29) (by have := testSum_degree E u v w x; omega)]
      simpa using single_le_sum (f := (testSum E u v w x).coeff) (fun _ _ => zero_le) (mem_range.2 (by omega))
    _ ≤ _ := by
      simp only [testSum, eval_finsetSum, eval_mul]
      exact (sum_le_card_nsmul _ _ _ fun _ _ => by gcongr <;> exact dig_small.2).trans (Nat.mul_le_mul_right _ few)
  rw [← Int.cast_natCast (R := ZMod prime), KL.RulesKit.least_cast (by omega) (by omega)]
/-- Both forms agree, and the first is right modulo q. -/
theorem first_form {q a b t y o : ℕ} (range : 2 ^ 125 ≤ q ∧ q < 2 ^ 126) (small : a < 2 ^ 126 ∧ b < 2 ^ 125 ∧ t ≤ 1 ∧ y < q ∧ o
    < 2 ^ 126)
    (both : (a : F) - b - (q - 2 ^ 125) * t - o = 0) (late : ((y + o : ℕ) : ZMod q) = a) : a = y + o := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le range.1
  have le : d * t ≤ d := mul_le_of_le_one_right' small.2.2.1
  obtain rfl : a = b + d * t + o := ((ZMod.natCast_eq_natCast_iff ..).1 (show (a : F) = (b + d * t + o : ℕ) by
    push_cast at both ⊢; linear_combination both)).eq_of_lt_of_lt (by unfold prime; omega) (by unfold prime; omega)
  rw [(Nat.ModEq.add_right_cancel' o ((ZMod.natCast_eq_natCast_iff ..).1 late)).eq_of_lt_of_lt small.2.2.2.1 (by omega)]
end Readable.Direct
