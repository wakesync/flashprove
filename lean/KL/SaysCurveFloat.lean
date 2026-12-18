-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/SaysCurveFloat.lean: the bf16 router's sigmoid and Mamba's powers of two follow their words. -/
import KL.SaysCurveStep
import KL.Bf16F
set_option compiler.extract_closed false
namespace KL.Says
open Bf16 Super
/-- Steps from the highest down; the one before begins where the sigmoid is at most h. -/
def stepsOk (h : ℤ) : List (ℤ × ℕ) → Bool
  | [] => shareSpan 133 0 0 h
  | s :: l => shareSpan 133 (Bf16.coded s.2) (sigmoidLow (2 ^ 20) s.1) h && stepsOk (sigmoidHigh (2 ^ 20) s.1) l
theorem steps_near {t : ℚ} : ∀ {l h}, stepsOk h l → 2 ^ 30 * (1 / (1 + Real.exp (-t))) ≤ h → |(((l.find? fun s => s.1 ≤ 2 ^ 20 * t).elim 0 (Bf16.coded ·.2 / 2 ^ 133) : ℚ) : ℝ) - 1 / (1 + Real.exp (-t))| ≤ 1 / 128
  | [], _, k, b => by simpa using share_span k (by push_cast; positivity) b
  | s :: l, _, k, b => by
    obtain ⟨k, k'⟩ := Bool.and_eq_true_iff.1 k
    by_cases c : s.1 ≤ 2 ^ 20 * t
    · rw [List.find?_cons_of_pos (by simpa using c)]; simpa using share_span k (low_le (by rw [div_le_iff₀' (by positivity)]; exact_mod_cast c)) b
    · rw [List.find?_cons_of_neg (by simpa using c)]; exact steps_near k' (le_high (by rw [le_div_iff₀' (by positivity)]; exact_mod_cast (not_le.1 c).le))
/-- One octave, on cells of 2 ^ g, where 1 is 2 ^ bits. -/
def octaveOk (D : Doubling) (g bits : ℕ) : Bool := (List.range (2 ^ (22 - g))).all fun y => let a : ℤ := 2 ^ g * y; let v : ℤ := 2 ^ 36 * D.within a
  v ≤ 2 ^ bits * 65 * twoBy (under 6051101) a ∧ (2 ^ bits * 63 : ℤ) * twoBy (above 6051102) (a + 2 ^ g) ≤ v
theorem octave_near {D g bits} {first : ℤ} {n : ℕ} (h : octaveOk D g bits) (hg : g ≤ 22) (cells : ∀ x : ℤ, D.within x = D.within (2 ^ g * (x % 2 ^ 22 / 2 ^ g))) (P : ∀ o < n, D.octaves.piece (first + (o : ℕ)) = o + 1) (x : ℤ) (lo : 0 ≤ x) (hi : x < n * 2 ^ 22) :
    |(D.value (first * 2 ^ 22 + x) / 2 ^ bits - 2 ^ (x / 2 ^ 22 : ℝ) : ℝ)| ≤ 2 ^ (x / 2 ^ 22 : ℝ) / 64 := by
  obtain ⟨o, ho⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ x / 2 ^ 22 by omega); have z := Spec.two_pow_pos g
  obtain ⟨y, hy⟩ := Int.eq_ofNat_of_zero_le (Int.ediv_nonneg (show 0 ≤ x % 2 ^ 22 by omega) z.le)
  have a := Int.mul_ediv_add_emod (x % 2 ^ 22) (2 ^ g); have b := Int.emod_nonneg (x % 2 ^ 22) z.ne'; have c := Int.emod_lt_of_pos (x % 2 ^ 22) z
  have k := of_decide_eq_true (List.all_eq_true.1 h y (List.mem_range.2 (by zify; rw [← hy, Int.ediv_lt_iff_lt_mul z, ← pow_add, Nat.sub_add_cancel hg]; omega)))
  rw [hy] at a; have t := two_between (a := 2 ^ g * y) (x := x % 2 ^ 22) (b := 2 ^ g * y + 2 ^ g); have p := t.1 (by omega); have q := t.2 (by omega)
  rw [Doubling.value, show (first * 2 ^ 22 + x) / 2 ^ 22 = first + o by omega, P o (by omega), cells, show (first * 2 ^ 22 + x) % 2 ^ 22 = x % 2 ^ 22 by omega, hy, pow_succ, Int.mul_ediv_cancel _ two_ne_zero,
    show (x / 2 ^ 22 : ℝ) = o + (x % 2 ^ 22 : ℤ) / 2 ^ 22 by field_simp; exact_mod_cast (by omega), Real.rpow_add two_pos, Real.rpow_natCast]
  rw [← Int.cast_le (R := ℝ), ← Int.cast_le (R := ℝ)] at k; simp only [Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_natCast] at k ⊢
  have u : 0 < (2 : ℝ) ^ bits := by positivity
  rw [mul_div_assoc, ← mul_sub, abs_mul, abs_of_pos (by positivity), mul_div_assoc]; gcongr
  rw [abs_le, le_sub_iff_add_le, sub_le_iff_le_add, le_div_iff₀ u, div_le_iff₀ u]; constructor <;> nlinarith [k.1, k.2]
/-- From its first octave on, over so many. -/
def Doubles (D : Doubling) (first : ℤ) (n bits : ℕ) : Prop := ∀ x : ℤ, 0 ≤ x → x < n * 2 ^ 22 → |(D.value (first * 2 ^ 22 + x) / 2 ^ bits - 2 ^ (x / 2 ^ 22 : ℝ) : ℝ)| ≤ 2 ^ (x / 2 ^ 22 : ℝ) / 64
def walkOk (_ : Unit) : Bool := octaveOk weighing 11 11 && octaveOk gaining 10 12
theorem walk_of (h : walkOk ()) : Doubles weighing (-6) 24 11 ∧ Doubles gaining 0 30 12 := by
  refine (Bool.and_eq_true_iff.1 h).imp (octave_near · (by omega) (fun x => ?_) (by decide +kernel)) (octave_near · (by omega) (fun x => ?_) (by decide +kernel)) <;>
    exact congrArg₂ (fun a b => List.getD _ (Int.toNat a) 0 + b) (by simp only [weighing, gaining]; omega) (by simp only [weighing, gaining]; omega)
def floatsOk (_ : Unit) : Bool := stepsOk (2 ^ 30) sigmoidSteps.reverse
theorem floats_of (h : floatsOk ()) (t : ℚ) : |Bf16.sigmoid t - 1 / (1 + Real.exp (-t))| ≤ 1 / 128 := by
  rw [floatsOk] at h; exact steps_near h (by have := Real.exp_pos (-t); push_cast; rw [mul_one_div, div_le_iff₀ (by positivity)]; linarith)
attribute [irreducible] floatsOk
end KL.Says
