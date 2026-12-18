-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/TurnNumbers.lean: the numbers in tables of turns: real numbers rounded to 16 bits, and how they are computed. -/
import KL.SaysFixBall
namespace KL.Says.Fix
open Finset Complex

/-- The binary places that a number of this size loses. -/
noncomputable def lost (y : ℝ) : ℕ := ⌊|y|⌋₊.log2 - 15
/-- The nearest integer with at most 16 significant bits. -/
noncomputable def sixteen (y : ℝ) : ℤ := ⌊y / 2 ^ lost y + 1 / 2⌋ * 2 ^ lost y
/-- **The number for x**: the nearest multiple of 2 ^ -52 with at most 16 significant bits. -/
noncomputable def rounded (x : ℝ) : ℚ := sixteen (2 ^ 52 * x) / 2 ^ 52

theorem lost_le (y : ℝ) : |y| < 2 ^ (lost y + 16) ∧ (0 < lost y → 2 ^ (lost y + 15) ≤ |y|) := by
  have a : ⌊|y|⌋₊ < 2 ^ (lost y + 16) := (Nat.lt_log2_self).trans_le (Nat.pow_le_pow_right two_pos (by unfold lost; omega))
  refine ⟨by exact_mod_cast (Nat.floor_lt (abs_nonneg y)).1 a, fun h => ?_⟩
  have n : ⌊|y|⌋₊ ≠ 0 := fun e => by simp [lost, e] at h
  have b := Nat.log2_self_le n
  rw [show ⌊|y|⌋₊.log2 = lost y + 15 by unfold lost at *; omega] at b
  exact_mod_cast (Nat.le_floor_iff (abs_nonneg y)).1 b
theorem sixteen_grid (y : ℝ) (n : ℤ) : (y ≤ n * 2 ^ lost y → sixteen y ≤ n * 2 ^ lost y) ∧ (n * 2 ^ lost y ≤ y → n * 2 ^ lost y ≤ sixteen y) := by
  have p : (0 : ℝ) < 2 ^ lost y := by positivity
  refine ⟨fun h => mul_le_mul_of_nonneg_right (Int.lt_add_one_iff.1 (Int.floor_lt.2 ?_)) (by positivity), fun h => mul_le_mul_of_nonneg_right (Int.le_floor.2 ?_) (by positivity)⟩
  · have := (div_le_iff₀ p).2 h; push_cast; linarith
  · have := (le_div_iff₀ p).2 h; linarith
theorem sixteen_mono {x y : ℝ} (h : x ≤ y) : sixteen x ≤ sixteen y := by
  have grid (z : ℝ) (k : ℕ) (s : ℤ) (l : lost z ≤ k) : (z ≤ s * 2 ^ k → sixteen z ≤ s * 2 ^ k) ∧ (s * 2 ^ k ≤ z → s * 2 ^ k ≤ sixteen z) := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le l
    simpa only [add_comm (lost z), pow_add, mul_assoc, Int.cast_mul, Int.cast_pow, Int.cast_ofNat] using sixteen_grid z (s * 2 ^ j)
  have up {a b : ℝ} (l : lost a < lost b) : |a| < 2 ^ (lost b + 15) ∧ 2 ^ (lost b + 15) ≤ |b| :=
    ⟨(lost_le a).1.trans_le (pow_le_pow_right₀ one_le_two (by omega)), (lost_le b).2 (by omega)⟩
  rcases lt_trichotomy (lost x) (lost y) with l | l | l
  · obtain ⟨a, b⟩ := up l; rw [abs_lt] at a; rw [le_abs] at b
    exact ((grid x (lost y + 15) 1 (by omega)).1 (by push_cast; linarith)).trans ((grid y _ 1 (by omega)).2 (by push_cast; rcases b with b | b <;> linarith))
  · unfold sixteen; rw [l]; exact mul_le_mul_of_nonneg_right (Int.floor_mono (by gcongr)) (by positivity)
  · obtain ⟨a, b⟩ := up l; rw [abs_lt] at a; rw [le_abs] at b
    exact ((grid x (lost x + 15) (-1) (by omega)).1 (by push_cast; rcases b with b | b <;> linarith)).trans ((grid y _ (-1) (by omega)).2 (by push_cast; linarith))

theorem rounded_zero : rounded 0 = 0 := by simp [rounded, sixteen, lost]; norm_num
theorem rounded_one : rounded 1 = 1 := by
  have g := sixteen_grid (2 ^ 52 * 1) (2 ^ 15); have l : lost (2 ^ 52 * 1) = 37 := by
    rw [lost, show |(2 : ℝ) ^ 52 * 1| = ((2 ^ 52 : ℕ) : ℝ) by norm_num, Nat.floor_natCast, Nat.log2_two_pow]
  rw [l] at g; rw [rounded, le_antisymm (g.1 (by norm_num)) (g.2 (by norm_num))]; norm_num

/-! ## In integers -/
/-- The same for n / 2 ^ 204. -/
def quick (n : ℤ) : ℤ := let s := (n.natAbs >>> 204).log2 - 15; ((n + n + 1 <<< (204 + s)) >>> (205 + s)) <<< s
theorem quick_eq (n : ℤ) : quick n = sixteen (n / 2 ^ 204) := by
  have l : lost (n / 2 ^ 204) = (n.natAbs >>> 204).log2 - 15 := by
    rw [lost, abs_div, abs_of_pos (a := (2 : ℝ) ^ 204) (by positivity), ← Int.cast_abs, ← Nat.cast_natAbs, Nat.shiftRight_eq_div_pow, ← Nat.floor_div_eq_div (K := ℝ), Nat.cast_pow, Nat.cast_ofNat]
  rw [quick, sixteen, l]; generalize _ - 15 = s
  rw [Int.shiftLeft_eq, Int.shiftRight_eq_div_pow, Nat.one_shiftLeft, ← Int.floor_intCast (R := ℝ) (_ + _), ← Int.floor_div_natCast]
  congr 2; push_cast; rw [pow_add, pow_add]; field_simp; ring
/-- The number for all reals within r of c, in units of 2 ^ -256. -/
def sure (c r : ℤ) : Option ℤ := let a := quick (c - r); if a = quick (c + r) ∧ |a| ≤ 2 ^ 55 then some a else none
theorem sure_ok {c r n : ℤ} {x : ℝ} (h : sure c r = some n) (k : |c - 2 ^ 256 * x| ≤ (r : ℝ)) : rounded x = n / 2 ^ 52 ∧ |n| ≤ 2 ^ 55 := by
  obtain ⟨⟨e, s⟩, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 h
  rw [abs_le] at k
  have a : quick (c - r) ≤ sixteen (2 ^ 52 * x) := quick_eq _ ▸ sixteen_mono (by rw [div_le_iff₀ (by positivity)]; push_cast; linarith)
  have b : sixteen (2 ^ 52 * x) ≤ quick (c + r) := quick_eq _ ▸ sixteen_mono (by rw [le_div_iff₀ (by positivity)]; push_cast; linarith)
  exact ⟨by rw [rounded, le_antisymm (e ▸ b) a], s⟩
/-- A term in units of 2 ^ -bits, and the error. -/
def scaled (bits : ℕ) (x : Re) : Option (ℤ × ℤ) := x.ball.map fun a => (⌊a.1 * 2 ^ bits⌋, ⌈a.2 * 2 ^ bits⌉ + 1)
theorem scaled_ok {bits x a} (h : scaled bits x = some a) : |a.1 - 2 ^ bits * x.val| ≤ a.2 := by
  obtain ⟨b, u, rfl⟩ := Option.map_eq_some_iff.1 h
  have u := abs_le.1 (x.ball_ok u); have p : (0 : ℝ) < 2 ^ bits := by positivity
  have := Int.floor_le ((b.1 : ℝ) * 2 ^ bits); have := Int.lt_floor_add_one ((b.1 : ℝ) * 2 ^ bits); have := Int.le_ceil ((b.2 : ℝ) * 2 ^ bits)
  simp only [← Rat.floor_cast (α := ℝ), ← Rat.ceil_cast (α := ℝ)]; push_cast; rw [abs_le]; constructor <;> nlinarith [u.1, u.2]
def numberOf (x : Re) : Option ℤ := (scaled 256 x).bind fun a => sure a.1 a.2
theorem number_ok {x n} (h : numberOf x = some n) : rounded x.val = n / 2 ^ 52 ∧ |n| ≤ 2 ^ 55 := let ⟨_, a, b⟩ := Option.bind_eq_some_iff.1 h; sure_ok b (scaled_ok a)

/-! ## Turns -/
def taylor (x : ℚ) (k : ℕ) : ℚ := ∑ m ∈ range 36, (if m % 4 = k then 1 else if m % 4 = k + 2 then -1 else 0) * x ^ m / m.factorial
theorem taylor_near {x : ℚ} (h : |x| ≤ 1) : ‖(taylor x 0 + taylor x 1 * I : ℂ) - exp ((x : ℝ) * I)‖ ≤ 1 / 2 ^ 128 := by
  have n : ‖((x : ℝ) * I : ℂ)‖ ≤ 1 := by rw [norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs]; exact_mod_cast h
  have := exp_bound n (n := 36) (by omega)
  rw [norm_sub_rev, show (taylor x 0 + taylor x 1 * I : ℂ) = ∑ m ∈ range 36, ((x : ℝ) * I : ℂ) ^ m / m.factorial from ?_]
  · exact this.trans ((mul_le_mul_of_nonneg_right (pow_le_one₀ (norm_nonneg _) n) (by positivity)).trans (by norm_num [Nat.factorial]))
  simp only [taylor]; push_cast; rw [sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun m _ => ?_
  rw [mul_pow, I_pow_eq_pow_mod]
  have : m % 4 < 4 := Nat.mod_lt _ (by omega)
  generalize m % 4 = k at *; interval_cases k <;> simp [pow_succ] <;> ring
/-- The turn by an angle of at most 2. -/
def spin (angle : Re) : Option Turn := angle.ball.bind fun a => if |a.1| ≤ 2 then let z : Turn := ⟨⌊taylor (a.1 / 2) 0 * 2 ^ 128⌋, ⌊taylor (a.1 / 2) 1 * 2 ^ 128⌋, ⌈a.2 * 2 ^ 127⌉ + 3⟩; some (z.mul z) else none
theorem spin_ok {x z} (h : spin x = some z) : z.Near x.val := by
  obtain ⟨a, u, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨s, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 h
  have u := x.ball_ok u; have t := taylor_near (x := a.1 / 2) (by rw [abs_div, abs_two]; linarith)
  rw [← add_halves x.val]; refine (fun n => Turn.Near.mul n n) ?_
  have d : ‖exp (((a.1 / 2 : ℚ) : ℝ) * I) - exp ((x.val / 2 : ℝ) * I)‖ ≤ a.2 / 2 := by
    rw [show exp (((a.1 / 2 : ℚ) : ℝ) * I) - exp ((x.val / 2 : ℝ) * I) = exp ((x.val / 2 : ℝ) * I) * (exp (I * (a.1 / 2 - x.val / 2 : ℝ)) - 1) by rw [mul_sub, ← exp_add]; push_cast; ring_nf, norm_mul, norm_exp_ofReal_mul_I, one_mul]
    exact Real.norm_exp_I_mul_ofReal_sub_one_le.trans (by rw [Real.norm_eq_abs, ← sub_div, abs_div, abs_two, abs_sub_comm]; linarith)
  have f (y : ℚ) : |(⌊y * 2 ^ 128⌋ : ℝ) - 2 ^ 128 * y| ≤ 1 := by
    have := Int.floor_le ((y : ℝ) * 2 ^ 128); have := Int.lt_floor_add_one ((y : ℝ) * 2 ^ 128)
    rw [← Rat.floor_cast (α := ℝ)]; push_cast; rw [abs_le]; constructor <;> linarith
  have c := Int.le_ceil ((a.2 : ℝ) * 2 ^ 127)
  unfold Turn.Near; simp only [one, ← Rat.ceil_cast (α := ℝ)]
  have f0 := f (taylor (a.1 / 2) 0); have f1 := f (taylor (a.1 / 2) 1)
  generalize taylor _ 0 = C, taylor _ 1 = S, exp (_ * I) = E at *; generalize exp (_ * I) = F, ⌊C * _⌋ = i, ⌊S * _⌋ = j at *
  rw [show (i + j * I : ℂ) - ((2 ^ 128 : ℤ) : ℂ) * F = (i - 2 ^ 128 * C : ℝ) + (j - 2 ^ 128 * S : ℝ) * I + 2 ^ 128 * ((C + S * I - E) + (E - F)) by push_cast; ring]
  refine norm_add₃_le.trans ?_
  simp only [norm_mul, norm_real, norm_I, norm_pow, norm_ofNat, Real.norm_eq_abs]
  push_cast at c ⊢; linarith [norm_add_le (C + S * I - E) (E - F)]
/-- Cosine and sine times the gain, for n further positions. -/
def column (g e : ℤ) (z : Turn) : ℕ → Turn → Array ℤ → Option (Array ℤ)
  | 0, _, a => some a
  | n + 1, w, a => let r := |g| * w.err + e * one; match sure (g * w.re) r, sure (g * w.im) r with
    | some x, some y => column g e z n (w.mul z) ((a.push x).push y) | _, _ => none
theorem column_ok {g e : ℤ} {z} {θ γ : ℝ} (hz : Turn.Near z θ) (hg : |g - 2 ^ 128 * γ| ≤ (e : ℝ)) : ∀ n (t : ℕ) w a b, Turn.Near w (t * θ) → a.size = 2 * t → column g e z n w a = some b →
    (∀ i < a.size, b.getD i 0 = a.getD i 0) ∧ ∀ u, t ≤ u → u < t + n → ∀ k < 2, rounded (γ * if k = 0 then Real.cos (u * θ) else Real.sin (u * θ)) = b.getD (2 * u + k) 0 / 2 ^ 52 ∧ |b.getD (2 * u + k) 0| ≤ 2 ^ 55
  | 0, _, _, _, _, _, _, h => by cases h; exact ⟨fun _ _ => rfl, by omega⟩
  | n + 1, t, w, a, b, hw, s, h => by
    rw [column] at h; split at h; swap; cases h
    rename_i x y hx hy
    obtain ⟨old, new⟩ := column_ok hz hg n (t + 1) _ _ b (by have := hw.mul hz; rwa [show t * θ + θ = (t + 1 : ℕ) * θ by push_cast; ring] at this) (by simp; omega) h
    simp only [Array.size_push] at old
    refine ⟨fun i l => (old i (by omega)).trans (by simp [Array.getElem?_push, l.ne, (Nat.lt_succ_of_lt l).ne]), fun u l m k two => ?_⟩
    rcases l.eq_or_lt with rfl | l; swap; · exact new u l (by omega) k two
    have part {v : ℤ} {c : ℝ} (p : |v - one * c| ≤ w.err) (q : |c| ≤ 1) : |((g * v : ℤ) : ℝ) - 2 ^ 256 * (γ * c)| ≤ ((|g| * w.err + e * one : ℤ) : ℝ) := by
      simp only [one, Int.cast_pow, Int.cast_ofNat, Int.cast_mul, Int.cast_add, Int.cast_abs] at p ⊢
      rw [show g * v - 2 ^ 256 * (γ * c) = g * (v - 2 ^ 128 * c) + (g - 2 ^ 128 * γ) * c * 2 ^ 128 by ring]
      refine (abs_add_le ..).trans (add_le_add (by rw [abs_mul]; gcongr) ?_)
      rw [abs_mul, abs_mul, abs_of_pos (a := (2 : ℝ) ^ 128) (by positivity)]
      exact mul_le_mul_of_nonneg_right ((mul_le_mul hg q (abs_nonneg _) ((abs_nonneg _).trans hg)).trans_eq (mul_one _)) (by positivity)
    rw [old _ (by omega), ← s]; interval_cases k
    · simpa [Array.getElem_push] using sure_ok hx (part (c := Real.cos (t * θ)) (le_trans (by simp [-ofReal_mul, exp_ofReal_mul_I_re]) ((abs_re_le_norm _).trans hw)) (Real.abs_cos_le_one _))
    · simpa [Array.getElem_push] using sure_ok hy (part (c := Real.sin (t * θ)) (le_trans (by simp [-ofReal_mul, exp_ofReal_mul_I_im]) ((abs_im_le_norm _).trans hw)) (Real.abs_sin_le_one _))
def columnOf (rows : ℕ) (angle gain : Re) : Option (Array ℤ) := (spin angle).bind fun z => (scaled 128 gain).bind fun g => column g.1 g.2 z rows ⟨one, 0, 0⟩ (.mkEmpty (2 * rows))
theorem columnOf_ok {rows angle gain a} (h : columnOf rows angle gain = some a) {t k} (lt : t < rows) (two : k < 2) :
    rounded (gain.val * if k = 0 then Real.cos (t * angle.val) else Real.sin (t * angle.val)) = a.getD (2 * t + k) 0 / 2 ^ 52 ∧ |a.getD (2 * t + k) 0| ≤ 2 ^ 55 := by
  simp only [columnOf, Option.bind_eq_some_iff] at h
  obtain ⟨z, u, g, v, h⟩ := h
  exact (column_ok (spin_ok u) (scaled_ok v) rows 0 ⟨one, 0, 0⟩ _ a (by simp [Turn.Near]) rfl h).2 t t.zero_le (by omega) k two
end KL.Says.Fix
