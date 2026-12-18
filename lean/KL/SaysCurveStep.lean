-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/SaysCurveStep.lean: the step's logarithm and the decay of functions/super follow softplus and a power of two. -/
import KL.SaysCurveSuper
set_option compiler.extract_closed false
namespace KL.Says
open Spec Super Nemotron Finset

/-- Bounds on 2^(x / 2^22), in units of 2^-30. -/
def twoBy (f : ℕ → ℕ) (x : ℤ) : ℕ := let o := (x / 2 ^ 22 + 1).toNat; 2 ^ o * f (2 ^ 22 * o - x).toNat
theorem two_is (x : ℤ) : twoBy (under 6051101) x ≤ 2 ^ 30 * (2 : ℝ) ^ (x / 2 ^ 22 : ℝ) ∧ 2 ^ 30 * (2 : ℝ) ^ (x / 2 ^ 22 : ℝ) ≤ twoBy (above 6051102) x := by
  unfold twoBy; dsimp only
  obtain ⟨o, ho⟩ : ∃ o, (x / 2 ^ 22 + 1).toNat = o := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u, (2 ^ 22 * o - x : ℤ).toNat = u := ⟨_, rfl⟩
  have e : (x : ℝ) = 2 ^ 22 * o - u := by exact_mod_cast (by omega : x = 2 ^ 22 * o - u)
  have a := Real.log_two_gt_d9; have b := Real.log_two_lt_d9; have : (0 : ℝ) ≤ u := u.cast_nonneg
  rw [ho, hu, show (x / 2 ^ 22 : ℝ) = o + -(u / 2 ^ 22) by rw [e]; ring, Real.rpow_add two_pos, Real.rpow_natCast, Real.rpow_def_of_pos two_pos, mul_neg, mul_left_comm]
  push_cast
  exact ⟨mul_le_mul_of_nonneg_left (under_le (by push_cast; nlinarith)) (by positivity), mul_le_mul_of_nonneg_left (le_above (by push_cast; nlinarith)) (by positivity)⟩
theorem two_between {a x b : ℤ} : (a ≤ x → twoBy (under 6051101) a ≤ 2 ^ 30 * (2 : ℝ) ^ (x / 2 ^ 22 : ℝ)) ∧ (x ≤ b → 2 ^ 30 * (2 : ℝ) ^ (x / 2 ^ 22 : ℝ) ≤ twoBy (above 6051102) b) :=
  ⟨fun h => (two_is a).1.trans (by gcongr; norm_num), fun h => le_trans (by gcongr; norm_num) (two_is b).2⟩
attribute [irreducible] twoBy
def decayOk (_ : Unit) : Bool := decide (twoBy (above 6051102) (-17 * 2 ^ 22) ≤ 2 ^ 14) && (List.range 11776).all fun y => let a : ℤ := 8192 * (y - 8704); let v := decaying.value a
  2 ^ 10 * v ≤ 65 * twoBy (under 6051101) a + 2 ^ 20 ∧ 63 * twoBy (above 6051102) (a + 8191) ≤ 2 ^ 10 * v + 2 ^ 20
theorem decay_of (h : decayOk ()) : IsDoubling 26 decaying.value (6 * 2 ^ 22 - 1) := fun x hx => by
  simp only [decayOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  have p : 0 < (2 : ℝ) ^ (x / 2 ^ 22 : ℝ) := by positivity
  rw [abs_le]; by_cases l : x < -17 * 2 ^ 22
  · have : decaying.octaves.piece (x / 2 ^ 22) = 0 := Nat.le_zero.1 ((greatest_le (b := -18) (by omega)).trans (by decide +kernel))
    have a := (two_between (a := 0)).2 l.le; have b : (twoBy (above 6051102) (-17 * 2 ^ 22) : ℝ) ≤ 2 ^ 14 := by exact_mod_cast h.1
    rw [Doubling.value, this, show (2 : ℤ) ^ 0 / 2 = 0 from rfl, zero_mul, Int.cast_zero, zero_div]; generalize (2 : ℝ) ^ (x / 2 ^ 22 : ℝ) = y at *; constructor <;> linarith
  have h := h.2 (x / 8192 + 8704).toNat (by omega)
  rw [show (8192 * (((x / 8192 + 8704).toNat : ℤ) - 8704)) = 8192 * (x / 8192) by omega] at h
  have e : decaying.value (8192 * (x / 8192)) = decaying.value x := by
    unfold Doubling.value Doubling.within
    rw [show decaying.coarse = 5 from rfl, show decaying.read = 4 from rfl, show 8192 * (x / 8192) / 2 ^ 22 = x / 2 ^ 22 by omega, show 8192 * (x / 8192) / 2 ^ (22 - 5) = x / 2 ^ (22 - 5) by omega,
      show 8192 * (x / 8192) % 2 ^ (22 - 5) / 2 ^ (22 - 5 - 4) = x % 2 ^ (22 - 5) / 2 ^ (22 - 5 - 4) by omega]
  have t := two_between (a := 8192 * (x / 8192)) (x := x) (b := 8192 * (x / 8192) + 8191)
  have a := t.1 (by omega); have b := t.2 (by omega)
  rw [e, ← Int.cast_le (R := ℝ), ← Int.cast_le (R := ℝ)] at h; push_cast at h
  constructor <;> linarith [h.1, h.2]

/-- -log (1 - x / 2^30), less or more its error. -/
def series (x : ℤ) (sign : ℚ) : ℚ := let y : ℚ := x / 2 ^ 30; ∑ i ∈ range 10, y ^ (i + 1) / (i + 1) + sign * 4 * |y| ^ 11
theorem series_is {x : ℤ} (h : |x| ≤ 3 * 2 ^ 28) {t : ℝ} : (x ≤ 2 ^ 30 * (1 / (1 + Real.exp (-t))) → series x (-1) ≤ Real.log (1 + Real.exp t)) ∧
    (2 ^ 30 * (1 / (1 + Real.exp (-t))) ≤ x → Real.log (1 + Real.exp t) ≤ series x 1) := by
  have h : |(x / 2 ^ 30 : ℝ)| ≤ 3 / 4 := by
    have : |(x : ℝ)| ≤ 3 * 2 ^ 28 := by exact_mod_cast h
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 30)]; linarith
  have b := (Real.abs_log_sub_add_sum_range_le (h.trans_lt (by norm_num)) 10).trans (div_le_div_of_nonneg_left (c := 1 / 4) (by positivity) (by norm_num) (by linarith))
  have p := Real.exp_pos t; have l := le_abs_self (x / 2 ^ 30 : ℝ)
  have e : Real.log (1 + Real.exp t) = -Real.log (1 / (1 + Real.exp t)) := by rw [one_div, Real.log_inv, neg_neg]
  rw [turned, neg_neg, e, abs_le] at *; simp only [series]; push_cast
  exact ⟨fun k => by have := Real.log_le_log (by positivity) (by linarith : 1 / (1 + Real.exp t) ≤ 1 - x / 2 ^ 30); linarith [b.2],
    fun k => by have := Real.log_le_log (by linarith) (by linarith : 1 - x / 2 ^ 30 ≤ 1 / (1 + Real.exp t)); linarith [b.1]⟩
def stepSpan (lo hi : ℤ) (l h : ℚ) : Bool := twoBy (above 6051102) hi ≤ 33 * 2 ^ 25 * l + 2 ^ 14 ∧ 31 * 2 ^ 25 * h ≤ twoBy (under 6051101) lo + 2 ^ 14
theorem step_span {lo hi v : ℤ} {l h : ℚ} {e : ℝ} (s : stepSpan lo hi l h) (i : lo ≤ v ∧ v ≤ hi) (a : l ≤ e) (b : e ≤ h) : |2 ^ (v / 2 ^ 22 : ℝ) - e| ≤ e / 32 + 1 / 2 ^ 16 := by
  have s := of_decide_eq_true s; rw [← Rat.cast_le (K := ℝ), ← Rat.cast_le (K := ℝ)] at s; push_cast at s
  have t := two_between (a := lo) (x := v) (b := hi); have := t.1 i.1; have := t.2 i.2
  rw [abs_le]; constructor <;> linarith [s.1, s.2]
/-- Softplus at t is t + softplus at -t. -/
def stepPart (a b : ℤ) : Bool := let turn := 0 ≤ a; let l := sigmoidLow (2 ^ 18) (if turn then -b else a); let h := sigmoidHigh (2 ^ 18) (if turn then -a else b)
  decide (|l| ≤ 3 * 2 ^ 28 ∧ |h| ≤ 3 * 2 ^ 28) && ends logStep (stepSpan · · ((if turn then (a : ℚ) / 2 ^ 18 else 0) + series l (-1)) ((if turn then (b : ℚ) / 2 ^ 18 else 0) + series h 1)) a b
def stepOk (_ : Unit) : Bool := let v := logStep.value (-2 ^ 25); let h := sigmoidHigh (2 ^ 18) (-2 ^ 25)
  decide (|h| ≤ 3 * 2 ^ 28) && stepSpan v v 0 (series h 1) && parts stepPart 20 (-2 ^ 25) (2 ^ 25 - 1)
theorem step_of (h : stepOk ()) : IsLogSoftplus logStep.value (2 ^ 25 - 1) := by
  simp only [stepOk, Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨(2 ^ 18 : ℕ), by norm_num, by norm_num, fun x hx => ?_⟩
  have m {a b : ℤ} (h : a ≤ b) : (a : ℝ) / (2 ^ 18 : ℕ) ≤ b / (2 ^ 18 : ℕ) := by gcongr
  have p := Real.exp_pos (x / (2 ^ 18 : ℕ))
  by_cases l : x ≤ -2 ^ 25
  · rw [level (.inl ⟨l, by decide +kernel⟩) (by decide +kernel)]
    exact step_span h.1.2 ⟨le_rfl, le_rfl⟩ (by rw [Rat.cast_zero]; exact Real.log_nonneg (by linarith)) ((series_is h.1.1).2 (le_high (m l)))
  obtain ⟨a, b, i, t⟩ := part_of (x := x) _ _ _ h.2 (by omega) (by omega)
  simp only [stepPart, Bool.and_eq_true, decide_eq_true_eq] at t
  obtain ⟨lo, hi, j, s⟩ := ends_of t.2 i.2.1 i.2.2
  have u := t.1; have x1 := m i.2.1; have x2 := m i.2.2
  split_ifs at s u
  · have e : Real.log (1 + Real.exp (x / (2 ^ 18 : ℕ))) = x / (2 ^ 18 : ℕ) + Real.log (1 + Real.exp (-(x / (2 ^ 18 : ℕ)))) := by
      nth_rw 2 [← Real.log_exp (x / (2 ^ 18 : ℕ))]; rw [← Real.log_mul p.ne' (by positivity), mul_add, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero, add_comm]
    have y1 := (series_is u.1).1 (low_le (t := -(x / (2 ^ 18 : ℕ))) (by rw [Int.cast_neg, neg_div]; linarith))
    have y2 := (series_is u.2).2 (le_high (t := -(x / (2 ^ 18 : ℕ))) (by rw [Int.cast_neg, neg_div]; linarith))
    refine step_span s j ?_ ?_ <;> rw [e] <;> push_cast at x1 x2 y1 y2 ⊢ <;> linarith
  · exact step_span s j (by rw [zero_add]; exact (series_is u.1).1 (low_le x1)) (by rw [zero_add]; exact (series_is u.2).2 (le_high x2))
def superOk (_ : Unit) : Bool := scoreOk () && fallingOk () && silusOk () && stepOk () && decayOk ()
end KL.Says
