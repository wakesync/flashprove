-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/SaysNearWalk.lean: Mamba's walk carries each step times the decays since. -/
import KL.SaysCurveFloat
import KL.SuperFillWalk
set_option compiler.extract_closed false
namespace KL.Says
open Finset Super
/-- What t reads of j, times t's gain, is 2 ^ z, where z counts j's height and t's lift less the decays after j. It misses by a 31st and by five steps of the gain, which is at least 2 ^ floor and turns level at 2 ^ 30. -/
def Walks : Prop := ∀ floor k j t, 0 ≤ floor → j ≤ t → let own := walk floor k t; let level := own.depth / 16 + (k t).lift
  floor * 2 ^ 22 ≤ level ∧ (level < 30 * 2 ^ 22 → ∃ z : ℤ, |16 * z - (16 * ((k j).height + (k t).lift) - ∑ i ∈ Ioc j t, (k i).decay)| < 16 ∧
    |(own.reads (walk floor k j) * (gaining.value level / 2 ^ 12) - 2 ^ (z / 2 ^ 22 : ℝ) : ℝ)| ≤ 2 ^ (z / 2 ^ 22 : ℝ) / 31 + 5 * 2 ^ (level / 2 ^ 22 : ℝ))
/-- The exponents that heights and lifts get back are those of the factors on B and C. -/
def Shortens : Prop := ∀ i < 48, |(Shorter.factor i / 2 ^ 15 * 2 ^ (Shorter.exponent i / 2 ^ 22 : ℝ) - 1 : ℝ)| ≤ 1 / 128
def shorterOk (_ : Unit) : Bool := ∀ i < 48, let f := Shorter.factor i; let x := Shorter.exponent i; 0 ≤ f ∧ 127 * 2 ^ 38 ≤ f * twoBy (under 6051101) x ∧ f * twoBy (above 6051102) x ≤ 129 * 2 ^ 38
theorem shortens (h : shorterOk ()) : Shortens := fun i hi => by
  have k := of_decide_eq_true h i hi
  have t := two_is (Shorter.exponent i)
  simp only [← Int.cast_le (R := ℝ)] at k; push_cast at k
  rw [abs_le]; constructor <;> nlinarith [mul_le_mul_of_nonneg_left t.1 k.1, mul_le_mul_of_nonneg_left t.2 k.1]
theorem depth_is (f k) {j t} (h : j ≤ t) : (walk f k j).depth - 2 ^ 29 * (walk f k j).bucket = (walk f k t).depth - 2 ^ 29 * (walk f k t).bucket + ∑ i ∈ Ioc j t, (k i).decay := by
  induction t, h using Nat.le_induction with
  | base => simp
  | succ t h ih => rw [sum_Ioc_succ_top h, ih]; simp only [walk, Words.next]; ring
theorem weight_near (h : Doubles weighing (-6) 24 11) {a : ℤ} (hi : a < 18 * 2 ^ 22) : let p := (2 : ℝ) ^ (a / 2 ^ 22 : ℝ); |weighing.value a / 2 ^ 17 - p| ≤ p / 64 + 1 ∧ p ≤ 2 ^ 18 := by
  have up {n : ℕ} (c : a ≤ n * 2 ^ 22) : (2 : ℝ) ^ (a / 2 ^ 22 : ℝ) ≤ 2 ^ n := (Real.rpow_le_rpow_of_exponent_le one_le_two (by rw [div_le_iff₀ (by positivity)]; exact_mod_cast c)).trans_eq (Real.rpow_natCast ..)
  refine ⟨?_, up hi.le⟩
  have p : 0 < (2 : ℝ) ^ (a / 2 ^ 22 : ℝ) := by positivity
  by_cases lo : a < -6 * 2 ^ 22
  · have := weighing.value_le a _ 0 (weighing.within_le a 0 4089) fun j h c => lt_of_lt_of_le (by omega) ((show ∀ j ≤ 24, 0 < j → -6 ≤ weighing.octaves.start j by decide +kernel) j h c)
    have := up (n := 0) (by omega)
    rw [show weighing.value a = 0 by omega, abs_le]; constructor <;> simp at * <;> linarith
  have := h (a + 6 * 2 ^ 22) (by omega) (by omega)
  rw [show -6 * 2 ^ 22 + (a + 6 * 2 ^ 22) = a by ring, show (((a + 6 * 2 ^ 22 : ℤ) : ℝ) / 2 ^ 22) = a / 2 ^ 22 + (6 : ℕ) by push_cast; ring, Real.rpow_add two_pos, Real.rpow_natCast, abs_le] at this
  rw [abs_le]; constructor <;> linarith [this.1, this.2]
theorem walks (h : Doubles weighing (-6) 24 11 ∧ Doubles gaining 0 30 12) : Walks := fun f k j t hf hj => by
  intro own level
  have l : f ≤ level / 2 ^ 22 := (walk_total f k t).2.2
  refine ⟨by omega, fun hi => ?_⟩
  obtain ⟨n, hn⟩ := Int.le.dest (walk_mono f k hj); have d := depth_is f k hj
  have g := h.2 level (by omega) hi; rw [zero_mul, zero_add] at g
  generalize e : (k j).height - (walk f k j).depth / 16 = a
  have s : a < 18 * 2 ^ 22 ∧ |2 ^ 17 * (walk f k j).near - weighing.value a| ≤ 2 ^ 17 ∧ |2 ^ 25 * (walk f k j).far - weighing.value a| ≤ 2 ^ 25 := by
    have J : (prior f k j).jump f (k j) = max _ (max _ _) := rfl
    rw [walk_eq] at e ⊢; simp only [Words.next, abs_le] at e ⊢; rw [e]; omega
  obtain ⟨v, m⟩ := weight_near h.1 s.1
  refine ⟨a + level - 2 ^ 25 * n, by simp only [level, own, abs_lt]; omega, ?_⟩
  rw [show (((a + level - 2 ^ 25 * n : ℤ) : ℝ) / 2 ^ 22) = a / 2 ^ 22 - (8 * n : ℕ) + level / 2 ^ 22 by push_cast; ring, Real.rpow_add two_pos, Real.rpow_sub two_pos, Real.rpow_natCast]
  have p0 : 0 < (2 : ℝ) ^ (a / 2 ^ 22 : ℝ) := by positivity
  have q0 : 0 < (2 : ℝ) ^ (level / 2 ^ 22 : ℝ) := by positivity
  have r : |(own.reads (walk f k j) : ℝ) - 2 ^ (a / 2 ^ 22 : ℝ) / 2 ^ (8 * n)| ≤ 2 ^ (a / 2 ^ 22 : ℝ) / 2 ^ (8 * n) / 64 + 4 := by
    simp only [abs_le] at s v ⊢; simp only [← Int.cast_le (R := ℝ)] at s; push_cast at s; change _ = own.bucket at hn
    rcases n with _ | _ | n
    · rw [Words.reads, if_pos (by omega)]; constructor <;> simp <;> linarith [s.2.1.1, s.2.1.2, v.1, v.2]
    · rw [Words.reads, if_neg (by omega), if_pos (by omega)]; constructor <;> norm_num <;> linarith [s.2.2.1, s.2.2.2, v.1, v.2]
    have : (2 : ℝ) ^ (a / 2 ^ 22 : ℝ) / 2 ^ (8 * (n + 1 + 1)) ≤ 2 ^ 18 / 2 ^ 16 := by gcongr; exacts [one_le_two, by omega]
    have : 0 < (2 : ℝ) ^ (a / 2 ^ 22 : ℝ) / 2 ^ (8 * (n + 1 + 1)) := by positivity
    rw [Words.reads, if_neg (by omega), if_neg (by omega)]; constructor <;> simp only [Int.cast_zero] <;> linarith
  have p1 : 0 < (2 : ℝ) ^ (a / 2 ^ 22 : ℝ) / 2 ^ (8 * n) := by positivity
  generalize (2 : ℝ) ^ (a / 2 ^ 22 : ℝ) / 2 ^ (8 * n) = p, (2 : ℝ) ^ (level / 2 ^ 22 : ℝ) = q, (own.reads _ : ℝ) = x, (gaining.value level / 2 ^ 12 : ℝ) = y at *
  have u : |y| ≤ q * (65 / 64) := by rw [abs_le] at *; constructor <;> linarith [g.1, g.2]
  rw [show x * y - p * q = (x - p) * y + p * (y - q) by ring]
  refine (abs_add_le ..).trans ?_; rw [abs_mul, abs_mul, abs_of_pos p1]
  nlinarith [mul_le_mul r u (abs_nonneg _) (by positivity), mul_le_mul_of_nonneg_left g p1.le, mul_pos p1 q0]
attribute [irreducible] shorterOk
end KL.Says
