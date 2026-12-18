-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/SaysCurveTurn.lean: a check that tables of integers are a rotation's. -/
import KL.SaysCurve
namespace KL.Says
open Complex
/-- A complex number and a bound on its error, in units of 1 / one. -/
structure Turn where
  (re im err : ℤ)
def one : ℤ := 2 ^ 128
theorem one_pos : (0 : ℝ) < one := by unfold one; positivity
def Turn.Near (u : Turn) (a : ℝ) : Prop := ‖(u.re + u.im * I : ℂ) - one * exp (a * I)‖ ≤ u.err
def Turn.mul (u w : Turn) : Turn := ⟨(u.re * w.re - u.im * w.im) / one, (u.re * w.im + u.im * w.re) / one, u.err + w.err + u.err * w.err / one + 3⟩
theorem div_near (x : ℤ) : (x : ℝ) / one - 1 ≤ (x / one : ℤ) ∧ ((x / one : ℤ) : ℝ) ≤ x / one := by
  have p : (0 : ℤ) < one := by exact_mod_cast one_pos
  have a : ((x / one * one : ℤ) : ℝ) ≤ x := by exact_mod_cast Int.ediv_mul_le x p.ne'
  have b : (x : ℝ) < ((x / one + 1) * one : ℤ) := by exact_mod_cast Int.lt_ediv_add_one_mul_self x p
  push_cast at a b
  exact ⟨by rw [sub_le_iff_le_add, div_le_iff₀ one_pos]; exact b.le, (le_div_iff₀ one_pos).2 a⟩
theorem Turn.Near.mul {u w : Turn} {a b : ℝ} (h : u.Near a) (k : w.Near b) : (u.mul w).Near (a + b) := by
  have p := one_pos; have z : (one : ℂ) ≠ 0 := by exact_mod_cast p.ne'
  unfold Near at *
  set x : ℂ := u.re + u.im * I - one * exp (a * I); set y : ℂ := w.re + w.im * I - one * exp (b * I)
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = (u.mul w).re - ((u.re * w.re - u.im * w.im : ℤ) : ℝ) / one := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = (u.mul w).im - ((u.re * w.im + u.im * w.re : ℤ) : ℝ) / one := ⟨_, rfl⟩
  have e : ((u.mul w).re + (u.mul w).im * I : ℂ) - one * exp (((a + b : ℝ) : ℂ) * I) = r + s * I + (x * exp (b * I) + y * exp (a * I) + x * y / one) := by
    rw [hr, hs, ofReal_add, add_mul, exp_add]; simp only [x, y]; push_cast; field_simp; ring_nf; rw [I_sq]; ring
  have r1 : |r| ≤ 1 := by have := div_near (u.re * w.re - u.im * w.im); rw [hr, abs_le]; simp only [Turn.mul]; constructor <;> linarith
  have s1 : |s| ≤ 1 := by have := div_near (u.re * w.im + u.im * w.re); rw [hs, abs_le]; simp only [Turn.mul]; constructor <;> linarith
  have m : ‖x * y / one‖ ≤ u.err * w.err / one := by
    rw [norm_div, norm_mul, norm_intCast, abs_of_pos p]; gcongr; exact (norm_nonneg _).trans h
  have d := (div_near (u.err * w.err)).1
  have n1 : ‖(r + s * I : ℂ)‖ ≤ 2 := (norm_add_le _ _).trans (by simp only [norm_mul, norm_real, norm_I, Real.norm_eq_abs]; linarith)
  have n2 := norm_add₃_le (a := x * exp (b * I)) (b := y * exp (a * I)) (c := x * y / one)
  rw [norm_mul, norm_mul, norm_exp_ofReal_mul_I, norm_exp_ofReal_mul_I] at n2
  rw [e]; refine (norm_add_le _ _).trans ?_
  simp only [Turn.mul]; push_cast at d ⊢; linarith
def Turn.squared (u : Turn) : ℕ → Turn | 0 => u | k + 1 => (u.mul u).squared k
theorem Turn.Near.squared {k} : ∀ {u : Turn} {a : ℝ}, u.Near a → (u.squared k).Near (2 ^ k * a) := by
  induction k with
  | zero => intro u a h; simpa using! h
  | succ k ih => intro u a h; have := ih (h.mul h); rwa [show 2 ^ k * (a + a) = 2 ^ (k + 1) * a by ring] at this
/-- The turn by an angle of at most 1, from its value in units of 2^-80. -/
def Turn.of (m : ℕ) : Turn := (⟨one - m * m / 2 ^ 129, m, 4⟩ : Turn).squared 48
theorem small {m : ℕ} {a : ℝ} (h : m ≤ 2 ^ 80 * a ∧ 2 ^ 80 * a ≤ m + 1) (l : a ≤ 1) : (Turn.of m).Near a := by
  have m0 : (0 : ℝ) ≤ m := m.cast_nonneg; have a0 : 0 ≤ a := by nlinarith
  have b : ‖((a / 2 ^ 48 : ℝ) : ℂ) * I‖ ≤ 1 / 2 ^ 48 := by rw [norm_mul, norm_I, norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_one]; gcongr
  have c := exp_bound (b.trans (by norm_num)) (n := 3) (by decide)
  obtain ⟨k, hk⟩ : ∃ k : ℤ, k = m * m / 2 ^ 129 := ⟨_, rfl⟩
  have k1 : (k : ℝ) * 2 ^ 129 ≤ m * m ∧ (m : ℝ) * m < (k + 1) * 2 ^ 129 := by
    have : k * 2 ^ 129 ≤ m * m ∧ (m : ℤ) * m < (k + 1) * 2 ^ 129 := by omega
    exact_mod_cast this
  have n : (⟨one - k, m, 4⟩ : Turn).Near (a / 2 ^ 48) := by
    have e : (((one - k : ℤ) : ℂ) + ((m : ℤ) : ℂ) * I) - one * exp (((a / 2 ^ 48 : ℝ) : ℂ) * I) = ((2 ^ 31 * a ^ 2 - k : ℝ) : ℂ) + ((m - 2 ^ 80 * a : ℝ) : ℂ) * I -
        2 ^ 128 * (exp (((a / 2 ^ 48 : ℝ) : ℂ) * I) - ∑ j ∈ Finset.range 3, (((a / 2 ^ 48 : ℝ) : ℂ) * I) ^ j / j.factorial) := by
      simp only [one, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, mul_pow, I_sq]; push_cast; ring
    unfold Turn.Near; dsimp only; rw [e]; refine (norm_sub_le _ _).trans ((add_le_add_left (norm_add_le _ _) _).trans ?_)
    have u : |m - 2 ^ 80 * a| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    have v : |2 ^ 31 * a ^ 2 - k| ≤ 2 := by rw [abs_le]; constructor <;> nlinarith
    have d := c.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) b 3) (by positivity))
    rw [norm_mul, norm_mul, norm_I, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs, norm_pow, norm_ofNat]; generalize ‖(_ : ℂ)‖ = N at d ⊢
    generalize |2 ^ 31 * a ^ 2 - k| = M at v ⊢; generalize |m - 2 ^ 80 * a| = M' at u ⊢; norm_num [Nat.factorial] at d ⊢; linarith
  have := n.squared (k := 48); rwa [mul_div_cancel₀ _ (by positivity), hk] at this
theorem angle_near {base p m : ℕ} (b : 1 ≤ base) (h : m ^ 64 * base ^ p ≤ (2 ^ 80) ^ 64 ∧ (2 ^ 80) ^ 64 ≤ (m + 1) ^ 64 * base ^ p) :
    (Turn.of m).Near ((base : ℝ) ^ (-(p : ℝ) / (64 : ℕ))) := by
  have b1 : (1 : ℝ) ≤ base := by exact_mod_cast b
  have q : (0 : ℝ) < base ^ p := by positivity
  have e (T : ℝ) : (T * (base : ℝ) ^ (-(p : ℝ) / (64 : ℕ))) ^ 64 = T ^ 64 / base ^ p := by
    rw [mul_pow, ← Real.rpow_natCast _ 64, ← Real.rpow_natCast (_ ^ _) 64, ← Real.rpow_mul (by linarith), div_mul_cancel₀ _ (by norm_num), Real.rpow_neg (by linarith), Real.rpow_natCast, Real.rpow_natCast, div_eq_mul_inv]
  generalize hT : 2 ^ 80 = T at h
  have t : (2 : ℝ) ^ 80 = T := by exact_mod_cast hT
  refine small ⟨?_, ?_⟩ (Real.rpow_le_one_of_one_le_of_nonpos b1 (by rw [neg_div]; exact neg_nonpos.2 (by positivity))) <;> rw [t] <;>
    refine le_of_pow_le_pow_left₀ (n := 64) (by simp) (by positivity) ?_ <;> rw [e]
  · rw [le_div_iff₀ q]; exact_mod_cast h.1
  · rw [div_le_iff₀ q]; exact_mod_cast h.2
def column (A : ℤ) (cos sin : ℕ → ℤ) (z : Turn) : ℕ → ℕ → Turn → Bool
  | 0, _, _ => true
  | n + 1, t, w => decide (2 * (|cos t * one - A * w.re| + A * w.err) < one ∧ 2 * (|sin t * one - A * w.im| + A * w.err) < one) && column A cos sin z n (t + 1) (w.mul z)
theorem round_of_near {c : ℤ} {y : ℝ} (h : |c - y| < 1 / 2) : c = round y := by
  have := abs_lt.1 h; exact (round_eq_iff.2 ⟨by linarith, by linarith⟩).symm
theorem part {A c x e : ℤ} {y : ℝ} (a : 0 ≤ A) (h : 2 * (|c * one - A * x| + A * e) < one) (k : |x - one * y| ≤ e) : c = round (A * y) := by
  have p := one_pos; have a : (0 : ℝ) ≤ A := by exact_mod_cast a
  have h : 2 * (|(c : ℝ) * one - A * x| + A * e) < one := by exact_mod_cast h
  have := abs_add_le ((c : ℝ) * one - A * x) (A * (x - one * y))
  rw [show (c : ℝ) * one - A * x + A * (x - one * y) = (c - A * y) * one by ring, abs_mul, abs_mul, abs_of_pos p, abs_of_nonneg a] at this
  exact round_of_near (lt_of_mul_lt_mul_right (by nlinarith) p.le)
theorem column_of {A cos sin z} {a : ℝ} (p : 0 ≤ A) (hz : Turn.Near z a) : ∀ n (t : ℕ) w, Turn.Near w (t * a) → column A cos sin z n t w → ∀ r, t ≤ r → r < t + n →
    cos r = round (A * Real.cos (r * a)) ∧ sin r = round (A * Real.sin (r * a))
  | 0, _, _, _, _, _, _, _ => by omega
  | n + 1, t, w, hw, h, r, l, u => by
    simp only [column, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases l.eq_or_lt with rfl | l
    · exact ⟨part p h.1.1 (le_trans (by simp [-ofReal_mul, exp_ofReal_mul_I_re]) ((abs_re_le_norm _).trans hw)), part p h.1.2 (le_trans (by simp [-ofReal_mul, exp_ofReal_mul_I_im]) ((abs_im_le_norm _).trans hw))⟩
    · exact column_of p hz n (t + 1) _ (by have := hw.mul hz; rwa [show t * a + a = (t + 1 : ℕ) * a by push_cast; ring] at this) h.2 r l (by omega)
def rotaryOk (base : ℕ) (cos sin : Array ℤ) : Bool := let A := cos.getD 0 0
  decide (1 ≤ base ∧ 512 ≤ A) && (List.range 64).all fun p => let m := Nat.sqrt^[6] ((2 ^ 80) ^ 64 / base ^ p)
    decide (m ^ 64 * base ^ p ≤ (2 ^ 80) ^ 64 ∧ (2 ^ 80) ^ 64 ≤ (m + 1) ^ 64 * base ^ p) &&
      column A (fun t => cos.getD (64 * t + p) 0) (fun t => sin.getD (64 * t + p) 0) (Turn.of m) (cos.size / 64) 0 ⟨one, 0, 0⟩
theorem rotary_of {base : ℕ} {cos sin : Array ℤ} (h : rotaryOk base cos sin) :
    IsRotary base (cos.size / 64) 64 (fun t p => cos.getD (64 * t + p) 0) (fun t p => sin.getD (64 * t + p) 0) := by
  simp only [rotaryOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  exact ⟨_, h.1.2, fun t ht p hp => column_of (by omega) (angle_near h.1.1 (h.2 p hp).1) _ 0 _ (by simp [Turn.Near]) (h.2 p hp).2 t t.zero_le (by omega)⟩
end KL.Says
