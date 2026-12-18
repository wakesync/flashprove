-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
FaceProof/IdealNoiseTable.lean: what noise_isGumbel says of plainNoise, for the table's value at every 32-bit number, and at a temperature.
-/
import Face.IdealNoise
import FaceProof.NoiseGumbel

set_option autoImplicit false

namespace FlashProve.IdealNoise
open NoiseTable

/-- The number below 2^31 to which noiseOfNumber folds w. -/
def fold (w : ℕ) : ℕ := if w < 2 ^ 31 then w else 2 ^ 32 - 1 - w

theorem fold_lt (w : ℕ) : fold w < 2 ^ 31 := by
  unfold fold
  split <;> omega

theorem noiseOfNumber_isGumbel (bits w : ℕ) (few : bits ≤ 48) :
    let x := fold w
    let value : ℝ := noiseOfNumber bits w / 2 ^ bits
    if x ≤ 2 ^ 31 - 2 ^ 19 then |value - gumbelValue ((max x 1 : ℕ) / 2 ^ 31)| ≤ 1 / 2 ^ 9 + 1 / 2 ^ bits
      else value ≤ 3 / 2 := by
  intro x value
  have below : x < 2 ^ 31 := fold_lt w
  let fromEnd (k : ℕ) := if x < 2 ^ 30 then k else 2 ^ 31 - 1 - k
  let unit := 2 ^ (bitLength (fromEnd x) - 11)
  let least := fromEnd x / unit * unit
  obtain ⟨m1, m2⟩ := mean_cut few (gumbel (fromEnd least)) (gumbel (fromEnd (least + unit - 1)))
  have e : value = ((gumbel (fromEnd least) + gumbel (fromEnd (least + unit - 1))) / 2 / 2 ^ (48 - bits) : ℕ) / 2 ^ bits := rfl
  rw [← e] at m1 m2
  obtain ⟨c1, c2, c3⟩ : least ≤ fromEnd x ∧ fromEnd x < least + unit ∧ 2 ^ 10 * (unit - 1) ≤ fromEnd x := cell (fromEnd x)
  clear_value least unit value
  have f : ∀ k, x < 2 ^ 30 ∧ fromEnd k = k ∨ 2 ^ 30 ≤ x ∧ fromEnd k = 2 ^ 31 - 1 - k := fun k => by
    simp only [fromEnd]
    split <;> omega
  have f0 := f x
  have f1 := f least
  have f2 := f (least + unit - 1)
  clear_value fromEnd x
  generalize fromEnd x = k at *
  generalize fromEnd least = y at *
  generalize fromEnd (least + unit - 1) = z at *
  split
  · rename_i range
    have a := end_near (y := y) (d := k - least) range (by omega) (by omega)
    have b := end_near (y := z) (d := least + unit - 1 - k) range (by omega) (by omega)
    have sum : 2 ^ 10 * (k - least + (least + unit - 1 - k)) ≤ max x 1 ∧
        2 ^ 10 * (k - least + (least + unit - 1 - k)) + max x 1 ≤ 2 ^ 31 := by omega
    have x1 : (1 : ℝ) ≤ (max x 1 : ℕ) := by exact_mod_cast le_max_right x 1
    have xh : ((max x 1 : ℕ) : ℝ) < 2 ^ 31 := by exact_mod_cast (by omega : max x 1 < 2 ^ 31)
    dsimp only at a b
    generalize k - least = d at *
    generalize least + unit - 1 - k = d' at *
    have s1 : (2 : ℝ) ^ 10 * (d + d') ≤ (max x 1 : ℕ) := by exact_mod_cast sum.1
    have s2 : (2 : ℝ) ^ 10 * (d + d') + (max x 1 : ℕ) ≤ 2 ^ 31 := by exact_mod_cast sum.2
    generalize hU : ((max x 1 : ℕ) : ℝ) / 2 ^ 31 = U at *
    have U0 : 0 < U := by linarith
    have V0 : 0 < 1 - U := by linarith
    have width : (d : ℝ) / 2 ^ 31 / (U * (1 - U)) + d' / 2 ^ 31 / (U * (1 - U)) ≤ 2 / 2 ^ 10 := by
      rw [← add_div, div_le_iff₀ (by positivity)]
      have h1 : (d : ℝ) / 2 ^ 31 + d' / 2 ^ 31 ≤ U / 2 ^ 10 := by linarith
      have h2 : (d : ℝ) / 2 ^ 31 + d' / 2 ^ 31 ≤ (1 - U) / 2 ^ 10 := by linarith
      rcases le_total U (1 / 2) with h | h <;> nlinarith
    obtain ⟨a1, a2⟩ := abs_le.1 a
    obtain ⟨b1, b2⟩ := abs_le.1 b
    have : (0 : ℝ) < 1 / 2 ^ bits := by positivity
    rw [abs_le]
    constructor <;> linarith
  · have a := end_small (y := y) (by omega) (by omega)
    have b := end_small (y := z) (by omega) (by omega)
    linarith

/-- At the temperature t / 256: rounding down after the product costs one more unit. -/
theorem noiseAtTemperature_isGumbel (bits t w : ℕ) (few : bits ≤ 48) :
    let x := fold w
    let temperature : ℝ := t / 256
    let value : ℝ := (noiseOfNumber bits w * t / 256 : ℕ) / 2 ^ bits
    if x ≤ 2 ^ 31 - 2 ^ 19 then
        |value - temperature * gumbelValue ((max x 1 : ℕ) / 2 ^ 31)| ≤ temperature * (1 / 2 ^ 9 + 1 / 2 ^ bits) + 1 / 2 ^ bits
      else value ≤ temperature * (3 / 2) := by
  intro x temperature value
  have near := noiseOfNumber_isGumbel bits w few
  have T0 : 0 ≤ temperature := by positivity
  have B0 : (0 : ℝ) < 2 ^ bits := by positivity
  have e : value = ((noiseOfNumber bits w * t / 256 : ℕ) : ℝ) / 2 ^ bits := rfl
  generalize noiseOfNumber bits w = p at e near
  have under : ((p * t / 256 : ℕ) : ℝ) ≤ temperature * p := by
    have : ((p * t / 256 : ℕ) : ℝ) ≤ ((p * t : ℕ) : ℝ) / (256 : ℕ) := Nat.cast_div_le
    simp only [temperature]; push_cast at this ⊢; linarith
  have over : temperature * p < ((p * t / 256 : ℕ) : ℝ) + 1 := by
    have h : p * t < 256 * (p * t / 256 + 1) := Nat.lt_mul_div_succ _ (by decide)
    have : ((p * t : ℕ) : ℝ) < ((256 * (p * t / 256 + 1) : ℕ) : ℝ) := by exact_mod_cast h
    simp only [temperature]; push_cast at this ⊢; linarith
  generalize ((p * t / 256 : ℕ) : ℝ) = f at e under over
  have v1 : value ≤ temperature * (p / 2 ^ bits) := by
    rw [e, ← mul_div_assoc]; exact div_le_div_of_nonneg_right under B0.le
  have v2 : temperature * (p / 2 ^ bits) - 1 / 2 ^ bits ≤ value := by
    rw [e, ← mul_div_assoc, ← sub_div]; exact div_le_div_of_nonneg_right (by linarith) B0.le
  clear_value value temperature
  dsimp only at near
  split
  · rename_i range
    rw [if_pos range] at near
    obtain ⟨n1, n2⟩ := abs_le.1 near
    have m1 := mul_le_mul_of_nonneg_left n1 T0
    have m2 := mul_le_mul_of_nonneg_left n2 T0
    have : (0 : ℝ) < 1 / 2 ^ bits := by positivity
    rw [abs_le]
    constructor <;> linarith
  · rename_i range
    rw [if_neg range] at near
    exact v1.trans (mul_le_mul_of_nonneg_left near T0)

end FlashProve.IdealNoise
