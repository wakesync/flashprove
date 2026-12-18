-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/SaysFixBall.lean: real numbers as terms, each with a rational number and a bound on its distance. -/
import KL.SaysCurveTurn
namespace KL.Says
open Real Finset
inductive Re | num (q : ℚ) | pi | add (x y : Re) | mul (x y : Re) | inv (x : Re) | max (x y : Re) | floor (x : Re) | log (x : Re) | fall (base : ℚ) (a b : ℕ)
namespace Re
noncomputable def val : Re → ℝ
  | num q => q | pi => π | add x y => x.val + y.val | mul x y => x.val * y.val | inv x => x.val⁻¹ | max x y => Max.max x.val y.val | floor x => ⌊x.val⌋ | log x => Real.log x.val
  | fall q a b => (q : ℝ) ^ (-(a : ℝ) / b)
def short (c r : ℚ) : ℚ × ℚ := let u : ℚ := 2 ^ 128; (⌊c * u⌋ / u, (⌈r * u⌉ + 1) / u)
def series (x : ℚ) : ℚ := ∑ i ∈ range 90, x ^ (i + 1) / (i + 1)
/-- Untrusted: the largest number of so many bits more that passes. -/
def most (ok : ℕ → Bool) : ℕ → ℕ → ℕ | 0, m => m | n + 1, m => most ok n (if ok (m + 2 ^ n) then m + 2 ^ n else m)
def octave (a : ℚ) : ℤ := let k : ℤ := a.num.natAbs.log2 - a.den.log2; if 3 * 2 ^ k ≤ 4 * a then k else k - 1
def ball : Re → Option (ℚ × ℚ)
  | num q => some (q, 0)
  | pi => some (3.14159265358979323846264338327950288, 1 / 10 ^ 20)
  | add x y => x.ball.bind fun a => y.ball.map fun b => (a.1 + b.1, a.2 + b.2)
  | mul x y => x.ball.bind fun a => y.ball.map fun b => short (a.1 * b.1) (|a.1| * b.2 + a.2 * (|b.1| + b.2))
  | inv x => x.ball.bind fun a => if a.2 < a.1 then some (short a.1⁻¹ (a.2 / (a.1 * (a.1 - a.2)))) else none
  | max x y => x.ball.bind fun a => y.ball.map fun b => (Max.max a.1 b.1, Max.max a.2 b.2)
  | floor x => x.ball.bind fun a => if ⌊a.1 - a.2⌋ = ⌊a.1 + a.2⌋ then some (⌊a.1 - a.2⌋, 0) else none
  | log x => x.ball.bind fun a => let k := octave a.1; let y := 1 - 2 ^ k / a.1
    if a.2 < a.1 ∧ |y| ≤ 1 / 2 then some (short (k * series (1 / 2) + series y) ((|k| + 1) / 2 ^ 90 + a.2 / (a.1 - a.2))) else none
  | fall q a b => let p := q ^ a; let t := (2 ^ 100) ^ b * p.den; let m := most (· ^ b * p.num.natAbs ≤ t) 101 0
    if 0 < q ∧ 0 < b ∧ (m / 2 ^ 100) ^ b * p ≤ 1 ∧ 1 ≤ ((m + 1) / 2 ^ 100) ^ b * p then some (m / 2 ^ 100, 1 / 2 ^ 100) else none
theorem short_ok {x : ℝ} {c r : ℚ} (h : |x - c| ≤ r) : |x - (short c r).1| ≤ (short c r).2 := by
  have := Int.floor_le ((c : ℝ) * 2 ^ (128 : ℕ)); have := Int.lt_floor_add_one ((c : ℝ) * 2 ^ (128 : ℕ)); have := Int.le_ceil ((r : ℝ) * 2 ^ (128 : ℕ))
  simp only [short, abs_le, ← Rat.floor_cast (α := ℝ), ← Rat.ceil_cast (α := ℝ)] at h ⊢; push_cast; generalize ((⌊(c : ℝ) * _⌋ : ℤ) : ℝ) = a, ((⌈(r : ℝ) * _⌉ : ℤ) : ℝ) = b at *; constructor <;> linarith [h.1, h.2]
theorem series_ok {y : ℚ} (h : |y| ≤ 1 / 2) : |series y + Real.log (1 - y)| ≤ 1 / 2 ^ 90 := by
  have h : |(y : ℝ)| ≤ 1 / 2 := by simpa using (Rat.cast_le (K := ℝ)).2 h
  rw [series]; push_cast
  exact (abs_log_sub_add_sum_range_le (by linarith) 90).trans ((div_le_div₀ (by positivity) (pow_le_pow_left₀ (abs_nonneg _) h _) one_half_pos (by linarith)).trans (by norm_num))
theorem ball_ok : ∀ (x : Re) {a}, x.ball = some a → |x.val - a.1| ≤ a.2
  | num q, _, rfl => by simp [val]
  | pi, _, rfl => by have := pi_gt_d20; have := pi_lt_d20; rw [val, abs_le]; push_cast; constructor <;> linarith
  | add x y, _, h | max x y, _, h | mul x y, _, h => by
    simp only [ball, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨a, u, b, v, rfl⟩ := h
    have u := x.ball_ok u; have v := y.ball_ok v
    first
    | refine short_ok ?_; push_cast
      rw [val, show x.val * y.val - a.1 * b.1 = a.1 * (y.val - b.1) + (x.val - a.1) * (b.1 + (y.val - b.1)) by ring]
      refine (abs_add_le ..).trans (add_le_add ?_ ?_) <;> rw [abs_mul] <;> gcongr
      exacts [(abs_nonneg _).trans u, (abs_add_le ..).trans (by linarith)]
    | rw [val]; push_cast; exact (abs_max_sub_max_le_max ..).trans (max_le_max u v)
    | rw [val, abs_le] at *; push_cast; constructor <;> linarith [u.1, u.2, v.1, v.2]
  | inv x, _, h => by
    simp only [ball, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq, ← Rat.cast_lt (K := ℝ)] at h
    obtain ⟨a, u, c, rfl⟩ := h
    have u := x.ball_ok u; have z := (abs_nonneg _).trans u; have w := abs_le.1 u
    refine short_ok ?_; push_cast
    rw [val, inv_sub_inv (by linarith) (by linarith), abs_div, abs_sub_comm, abs_of_pos (a := _ * _) (mul_pos (by linarith) (by linarith)), mul_comm]
    gcongr; exacts [mul_pos (by linarith) (by linarith), by linarith, by linarith]
  | floor x, _, h => by
    simp only [ball, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq, ← Rat.floor_cast (α := ℝ)] at h
    obtain ⟨a, u, c, rfl⟩ := h
    have u := abs_le.1 (x.ball_ok u)
    push_cast at c ⊢
    rw [val, le_antisymm (c ▸ Int.floor_mono (by linarith) : ⌊x.val⌋ ≤ ⌊(a.1 : ℝ) - a.2⌋) (Int.floor_mono (by linarith))]; simp
  | log x, _, h => by
    simp only [ball, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq, ← Rat.cast_lt (K := ℝ)] at h
    obtain ⟨a, u, ⟨c, y⟩, rfl⟩ := h
    generalize octave _ = k at y
    have u := x.ball_ok u; have z := (abs_nonneg _).trans u; have w := abs_le.1 u
    have p : (0 : ℝ) < a.1 := by linarith
    have one (s t : ℝ) (m : a.1 - a.2 ≤ s) (n : a.1 - a.2 ≤ t) (d : s - t ≤ a.2) : Real.log s - Real.log t ≤ a.2 / (a.1 - a.2) := by
      rw [← log_div (by linarith) (by linarith)]
      refine (log_le_sub_one_of_pos (div_pos (by linarith) (by linarith))).trans ?_
      rw [div_sub_one (by linarith)]; gcongr
    have e := series_ok y; have f := mul_le_mul_of_nonneg_left (series_ok (y := 1 / 2) (by norm_num [abs_le])) (abs_nonneg (k : ℝ))
    push_cast at e f
    rw [sub_sub_cancel, log_div (by positivity) p.ne', log_zpow] at e
    rw [← abs_mul, show (1 : ℝ) - 1 / 2 = 2⁻¹ by norm_num, log_inv] at f
    have g := one x.val a.1 (by linarith) (by linarith) w.2; have i := one a.1 x.val (by linarith) (by linarith) (by linarith)
    refine short_ok ?_; push_cast
    rw [val, abs_le] at *; constructor <;> linarith [e.1, e.2, f.1, f.2]
  | fall q a b, _, h => by
    simp only [ball, Option.ite_none_right_eq_some, Option.some.injEq, ← Rat.cast_lt (K := ℝ), ← Rat.cast_le (K := ℝ)] at h
    obtain ⟨⟨p, k, u, v⟩, rfl⟩ := h
    generalize most .. = m at *
    push_cast at *
    have e : ((q : ℝ) ^ (-(a : ℝ) / b)) ^ b = 1 / q ^ a := by
      rw [← rpow_natCast _ b, ← rpow_mul p.le, div_mul_cancel₀ _ (by positivity), rpow_neg p.le, rpow_natCast, one_div]
    have u := le_of_pow_le_pow_left₀ k.ne' (by positivity) (((le_div_iff₀ (by positivity)).2 u).trans_eq e.symm)
    have v := le_of_pow_le_pow_left₀ k.ne' (by positivity) (e.trans_le ((div_le_iff₀ (by positivity)).2 v))
    rw [val, abs_le]; constructor <;> linarith
instance : Add Re := ⟨add⟩
instance : Mul Re := ⟨mul⟩
instance : Sub Re := ⟨fun x y => x + num (-1) * y⟩
instance : Div Re := ⟨fun x y => x * y.inv⟩
def min (x y : Re) : Re := x + y - x.max y
def ceil (x : Re) : Re := num (-1) * (num (-1) * x).floor
variable (x y : Re)
@[simp] theorem val_add : (x + y).val = x.val + y.val := rfl
@[simp] theorem val_mul : (x * y).val = x.val * y.val := rfl
@[simp] theorem val_sub : (x - y).val = x.val - y.val := by simp [show x - y = x + num (-1) * y from rfl, val, sub_eq_add_neg]
@[simp] theorem val_div : (x / y).val = x.val / y.val := rfl
@[simp] theorem val_min : (x.min y).val = Min.min x.val y.val := by rw [min, val_sub, val_add, ← min_add_max]; exact add_sub_cancel_right ..
@[simp] theorem val_ceil : x.ceil.val = ⌈x.val⌉ := by simp [ceil, val, Int.floor_neg]
/-- In units of 2 ^ -100, within 2 ^ -52 and from 0 to the top. -/
def fixed (top : ℚ) : Option ℤ := x.ball.bind fun a => if a.2 ≤ 1 / 2 ^ 53 ∧ |a.1| + a.2 ≤ top then some ⌊a.1 * 2 ^ 100⌋ else none
theorem fixed_ok {x : Re} {top m} (h : x.fixed top = some m) : |m - 2 ^ 100 * x.val| ≤ 2 ^ 48 ∧ |x.val| ≤ top := by
  simp only [fixed, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq, ← Rat.cast_le (K := ℝ), ← Rat.floor_cast (α := ℝ)] at h
  obtain ⟨a, u, c, rfl⟩ := h
  have u := abs_le.1 (x.ball_ok u); have := Int.floor_le ((a.1 : ℝ) * 2 ^ 100); have := Int.lt_floor_add_one ((a.1 : ℝ) * 2 ^ 100); have := le_abs_self (a.1 : ℝ); have := neg_abs_le (a.1 : ℝ)
  push_cast at c ⊢; simp only [abs_le (a := _ - _), abs_le (a := x.val)]; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [c.1, c.2]
end Re
open Complex in
/-- The turn by an angle of at most 2. -/
theorem fine {m : ℤ} {a : ℝ} (h : |m - 2 ^ 100 * a| ≤ 2 ^ 48) (l : |a| ≤ 2) : let n := m / 2 ^ 20; ((⟨one - n * n / 2 / one, n, 2 ^ 36⟩ : Turn).squared 48).Near a := by
  intro n
  have b : ‖((a / 2 ^ 48 : ℝ) : ℂ) * I‖ ≤ 2 / 2 ^ 48 := by rw [norm_mul, norm_I, norm_real, Real.norm_eq_abs, abs_div, mul_one, abs_of_pos (a := (2 : ℝ) ^ 48) (by positivity)]; gcongr
  have c := (norm_exp_sub_one_sub_id_le (b.trans (by norm_num))).trans (pow_le_pow_left₀ (norm_nonneg _) b 2)
  have k : |n - 2 ^ 80 * a| ≤ 2 ^ 29 := by
    have : (n : ℝ) * 2 ^ 20 ≤ m ∧ (m : ℝ) ≤ n * 2 ^ 20 + 2 ^ 20 := by norm_cast; omega
    rw [abs_le] at *; constructor <;> linarith [h.1, h.2]
  have s : |((n * n / 2 / one : ℤ) : ℝ)| ≤ 2 ^ 35 := by
    have : |n| ≤ 2 ^ 82 := by rw [← Int.cast_le (R := ℝ)]; push_cast; rw [abs_le] at *; constructor <;> linarith [k.1, k.2]
    have := abs_mul_abs_self n ▸ mul_self_le_mul_self (abs_nonneg n) this; have := mul_self_nonneg n
    norm_cast; rw [abs_le, one]; omega
  generalize n * n / 2 / one = d at s
  have t : (⟨one - d, n, 2 ^ 36⟩ : Turn).Near (a / 2 ^ 48) := by
    have e : ((one - d : ℤ) + (n : ℂ) * I : ℂ) - one * exp (((a / 2 ^ 48 : ℝ) : ℂ) * I) = ((n - 2 ^ 80 * a : ℝ) : ℂ) * I - (d : ℝ) - 2 ^ 128 * (exp (((a / 2 ^ 48 : ℝ) : ℂ) * I) - 1 - ((a / 2 ^ 48 : ℝ) : ℂ) * I) := by
      simp only [one]; push_cast; ring
    unfold Turn.Near; dsimp only; rw [e]; refine (norm_sub_le _ _).trans ((add_le_add_left (norm_sub_le _ _) _).trans ?_)
    rw [norm_mul, norm_mul, norm_I, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs, norm_pow, Complex.norm_ofNat]; generalize ‖(_ : ℂ)‖ = N at c ⊢; norm_num at c k s ⊢; linarith
  have := t.squared (k := 48); rwa [mul_div_cancel₀ _ (by positivity)] at this
end KL.Says
