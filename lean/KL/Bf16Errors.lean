-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/Bf16Errors.lean: how far the exact function's two curves lie from exp2 and SiLU. -/
import KL.Bf16FitGate
import KL.Bf16Nearest
set_option exponentiation.threshold 300
namespace KL.Bf16
open Real
variable {x : ℚ}

/-! ## exp2 -/
def weighed (m : ℕ) : ℕ := (wireWeights.zipWith (· * ·) (wires m)).sum.toNat
theorem decay_eq (h : 0 ≤ x ∧ x < 144) : ∃ m < 256, ∃ y : ℝ, ((m : ℕ) ≤ 256 * y ∧ 256 * y < m + 1) ∧ decay x * (2 : ℝ) ^ (x : ℝ) = weighed m / 4096 * 2 ^ y := by
  obtain ⟨m, f⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg ⌊256 * x⌋ (b := 256) (by simp))
  have d := Int.floor_div_natCast (256 * x) 256; rw [show 256 * x / (256 : ℕ) = x by push_cast; ring] at d
  have a := Int.floor_le (256 * x); have b := Int.lt_floor_add_one (256 * x); rw [show ⌊256 * x⌋ = 256 * ⌊x⌋ + m by omega] at a b
  refine ⟨m, by omega, x - ⌊x⌋, ⟨by exact_mod_cast (by push_cast at a ⊢; linarith : (m : ℚ) ≤ 256 * (x - ⌊x⌋)), by exact_mod_cast (by push_cast at b ⊢; linarith : 256 * (x - ⌊x⌋) < (m : ℚ) + 1)⟩, ?_⟩
  rw [decay, if_pos h.2, show wires ⌊256 * x⌋ = wires m by rw [wires, List.map_congr_left fun k l => show _ = (m : ℤ) / 2 ^ k % 2 by have := List.mem_range.1 l; interval_cases k <;> omega]; rfl,
    (show ∀ m < 256, (wireWeights.zipWith (· * ·) (wires (m : ℕ))).sum = weighed m by decide +kernel) m (by omega), rpow_sub two_pos, rpow_intCast]
  push_cast; rw [zpow_add₀ two_ne_zero]; ring
theorem root_pow (s m : ℕ) : (s / 4096 * (2 : ℝ) ^ (m / 256 : ℝ)) ^ 256 = (s ^ 256 * 2 ^ m : ℕ) / 4096 ^ 256 := by
  rw [mul_pow, ← rpow_natCast (_ ^ _), ← rpow_mul two_pos.le, show (m / 256 * (256 : ℕ) : ℝ) = m by push_cast; ring, rpow_natCast, div_pow, div_mul_eq_mul_div]; push_cast; rfl
/-- **A softmax weight is within 0.003744 of its size.** -/
theorem decay_near (h : 0 ≤ x ∧ x < 144) : 0.99636 ≤ decay x * (2 : ℝ) ^ (x : ℝ) ∧ decay x * (2 : ℝ) ^ (x : ℝ) ≤ 1.003744 := by
  obtain ⟨m, hm, y, ⟨a, b⟩, e⟩ := decay_eq h
  have p := (show ∀ m < 256, 99636 ^ 256 * 4096 ^ 256 ≤ weighed m ^ 256 * 2 ^ m * 100000 ^ 256 ∧ weighed m ^ 256 * 2 ^ (m + 1) * 1000000 ^ 256 ≤ 1003744 ^ 256 * 4096 ^ 256 by decide +kernel) m hm
  have up {u v : ℝ} (h : u ≤ v) : weighed m / 4096 * (2 : ℝ) ^ u ≤ weighed m / 4096 * 2 ^ v := mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le one_le_two h) (by positivity)
  refine e ▸ ⟨le_trans (le_of_pow_le_pow_left₀ (n := 256) (by simp) (by positivity) ?_) (up (show m / 256 ≤ y by linarith)),
    (up (show y ≤ (m + 1 : ℕ) / 256 by push_cast; linarith)).trans (le_of_pow_le_pow_left₀ (n := 256) (by simp) (by norm_num) ?_)⟩ <;> rw [root_pow]
  · rw [show (0.99636 : ℝ) = 99636 / 100000 by norm_num, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]; exact_mod_cast p.1
  · rw [show (1.003744 : ℝ) = 1003744 / 1000000 by norm_num, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]; exact_mod_cast p.2
/-- It isn't always within 0.00374. -/
theorem decay_far : let x : ℚ := 249 / 256 - 1 / 10 ^ 6; 1.00374 < decay x * (2 : ℝ) ^ (x : ℝ) := by
  have a : 1.003743 ≤ weighed 248 / 4096 * (2 : ℝ) ^ ((249 : ℕ) / 256 : ℝ) := le_of_pow_le_pow_left₀ (n := 256) (by simp) (by positivity) (by
    rw [root_pow, show (1.003743 : ℝ) = 1003743 / 1000000 by norm_num, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast (show 1003743 ^ 256 * 4096 ^ 256 ≤ weighed 248 ^ 256 * 2 ^ 249 * 1000000 ^ 256 by decide +kernel))
  have b : 1 - 1 / 10 ^ 6 ≤ (2 : ℝ) ^ (-1 / 10 ^ 6 : ℝ) := by rw [rpow_def_of_pos two_pos]; linarith [add_one_le_exp (log 2 * (-1 / 10 ^ 6)), log_two_lt_d9]
  intro x
  rw [show decay x = weighed 248 / 4096 by decide +kernel, show (x : ℝ) = (249 : ℕ) / 256 + -1 / 10 ^ 6 by simp only [x]; push_cast; ring, rpow_add two_pos, ← mul_assoc]; push_cast at a ⊢
  exact lt_of_lt_of_le (by norm_num) (mul_le_mul a b (by norm_num) (by positivity))

/-! ## SiLU -/
/-- The curve is within ε of SiLU's size. -/
def Off (ε : ℝ) (x : ℚ) : Prop := |silu x - x / (1 + exp (-x))| ≤ ε * |x / (1 + exp (-x))|
theorem off_of {ε r : ℝ} (h : silu x * (1 + exp (-x)) = x * r) (l : 1 - ε ≤ r ∧ r ≤ 1 + ε) : Off ε x := by
  have p : 0 < 1 + exp (-x) := by positivity
  rw [Off, eq_div_of_mul_eq p.ne' h, show x * r / (1 + exp (-x)) - x / (1 + exp (-x)) = (r - 1) * (x / (1 + exp (-x))) by ring, abs_mul]
  exact mul_le_mul_of_nonneg_right (abs_le.2 ⟨by linarith, by linarith⟩) (abs_nonneg _)
theorem off_near {ε lo hi : ℝ} {c t k : ℚ} (h : silu x = c * t) (z : x ≠ 0) (k1 : 1 ≤ k) (d : k * |c - x| ≤ |x|) (a : lo ≤ t * (1 + exp (-x)) ∧ t * (1 + exp (-x)) ≤ hi) (p : 0 ≤ lo)
    (l : (1 - ε) * k ≤ (k - 1) * lo ∧ (k + 1) * hi ≤ (1 + ε) * k) : Off ε x := by
  have : |k * (c / x) - k| ≤ 1 := by rw [show k * (c / x) - k = k * (c - x) / x by field_simp, abs_div, abs_mul, abs_of_pos (by linarith : 0 < k)]; exact div_le_one_of_le₀ d (abs_nonneg _)
  have q : |(k : ℝ) * (c / x) - k| ≤ 1 := by exact_mod_cast this
  have k1 : (1 : ℝ) ≤ k := by exact_mod_cast k1
  rw [abs_le] at q
  refine off_of (r := c / x * (t * (1 + exp (-x)))) (by rw [h]; push_cast; field_simp) ⟨le_of_mul_le_mul_right ?_ (by linarith : (0 : ℝ) < k), le_of_mul_le_mul_right ?_ (by linarith : (0 : ℝ) < k)⟩
  exacts [by linarith [mul_le_mul (show k - 1 ≤ (k : ℝ) * (c / x) by linarith) a.1 p (by linarith)], by linarith [mul_le_mul (show (k : ℝ) * (c / x) ≤ k + 1 by linarith) a.2 (by linarith) (by linarith)]]
theorem centre_near {u : ℚ} (h : 0 < u) : 2 * |centre u x - x| ≤ u := by
  have a := mul_le_mul_of_nonneg_right (Int.floor_le (x / u)) h.le; have b := mul_le_mul_of_nonneg_right (Int.lt_floor_add_one (x / u)).le h.le
  rw [div_mul_cancel₀ _ h.ne'] at a b; rw [← le_div_iff₀' two_pos, centre, abs_le]; constructor <;> linarith
theorem cell_near {u : ℚ} (h : 0 < u) (l : 256 * u ≤ |x|) : 512 * |centre (cellWidth u x) x - x| ≤ |x| := by
  suffices 256 * cellWidth u x ≤ |x| by linarith [centre_near (x := x) (show 0 < cellWidth u x by unfold cellWidth; positivity)]
  have a := (le_div_iff₀ h).1 (Int.floor_le (x / u)); have b := (div_lt_iff₀ h).1 (Int.lt_floor_add_one (x / u))
  simp only [cellWidth]; generalize ⌊x / u⌋ = n at *
  generalize e : ((max n (-1 - n)).toNat.size - 9) / 4 = k
  cases k with | zero => simpa | succ k => ?_
  have := (Int.le_toNat (by omega)).1 (Nat.lt_size.1 (show 8 + 4 * (k + 1) < (max n (-1 - n)).toNat.size by omega))
  rw [pow_add, pow_mul, le_max_iff, ← Int.cast_le (R := ℚ), ← Int.cast_le (R := ℚ)] at this; push_cast at this
  rcases this with t | t <;> nlinarith [le_abs_self x, neg_abs_le x]
/-- Bounds on exp (n / 256) and exp (-c / 256), in units of 2 ^ -40. -/
def grown (A a n : ℕ) : ℕ := 2 ^ 40 * (A ^ (n / 256) * a ^ (n % 256)) / (10 ^ 10) ^ (n / 256 + n % 256)
def below (c : ℤ) : ℕ := if c ≤ 0 then grown 27182818283 10039138893 c.natAbs else 2 ^ 80 / (grown 27182818286 10039138894 c.natAbs + 1)
def above (c : ℤ) : ℕ := if c ≤ 0 then grown 27182818286 10039138894 c.natAbs + 1 else 2 ^ 80 / max 1 (grown 27182818283 10039138893 c.natAbs) + 1
theorem grown_is (n : ℕ) : grown 27182818283 10039138893 n ≤ 2 ^ 40 * exp (n / 256) ∧ 2 ^ 40 * exp (n / 256) < grown 27182818286 10039138894 n + 1 := by
  have p : exp (1 / 256) ^ 256 = exp 1 := by rw [← exp_nat_mul]; norm_num
  have a : 10039138893 / 10 ^ 10 ≤ exp (1 / 256) := le_of_pow_le_pow_left₀ (n := 256) (by simp) (by positivity) (by rw [p]; exact le_trans (by norm_num) exp_one_gt_d9.le)
  have b : exp (1 / 256) ≤ 10039138894 / 10 ^ 10 := le_of_pow_le_pow_left₀ (n := 256) (by simp) (by positivity) (by rw [p]; exact exp_one_lt_d9.le.trans (by norm_num))
  have g (A a : ℕ) : grown A a n = ⌊2 ^ 40 * ((A / 10 ^ 10 : ℝ) ^ (n / 256) * (a / 10 ^ 10) ^ (n % 256))⌋₊ := by rw [grown, ← Nat.floor_div_eq_div (K := ℝ), pow_add, div_pow, div_pow]; congr 1; push_cast; field_simp; norm_num; ring
  rw [show exp (n / 256) = exp 1 ^ (n / 256) * exp (1 / 256) ^ (n % 256) by rw [← exp_nat_mul, ← exp_nat_mul, ← exp_add]; congr 1; nth_rw 1 [← Nat.div_add_mod n 256]; push_cast; ring, g, g]
  exact ⟨(Nat.floor_le (by positivity)).trans (by gcongr; exacts [le_trans (by norm_num) exp_one_gt_d9.le, a]), lt_of_le_of_lt (by gcongr; exacts [exp_one_lt_d9.le.trans (by norm_num), b]) (Nat.lt_floor_add_one _)⟩
theorem exp_is (c : ℤ) : below c ≤ 2 ^ 40 * exp (-c / 256) ∧ 2 ^ 40 * exp (-c / 256) ≤ above c := by
  have p := grown_is c.natAbs
  unfold below above; rw [Nat.cast_natAbs] at p; split_ifs with h
  · rw [abs_of_nonpos h] at p; push_cast at p ⊢; exact ⟨p.1, p.2.le⟩
  have q := exp_pos (c / 256); have : 1 ≤ exp (c / 256) := one_le_exp (div_nonneg (by exact_mod_cast (not_le.1 h).le) (by norm_num))
  rw [abs_of_pos (not_le.1 h)] at p; rw [neg_div, exp_neg, show 2 ^ 40 * (exp (c / 256))⁻¹ = (2 ^ 80 : ℕ) / (2 ^ 40 * exp (c / 256)) by push_cast; field_simp; norm_num, Nat.cast_add_one, ← Nat.floor_div_eq_div (K := ℝ) _ (max ..)]
  exact ⟨Nat.cast_div_le.trans (by gcongr; exact_mod_cast p.2.le), le_trans (by gcongr; push_cast; exact max_le (by linarith) p.1) (Nat.lt_floor_add_one _).le⟩
/-- With the factor u / k at the cell's end c and v / k at its end d, the straight piece N / 2 ^ h errs by at most p / 10000. -/
abbrev Keeps (N h p k u v : ℕ) (c d : ℤ) : Prop := (10000 - p) * k * 2 ^ h * 2 ^ 40 ≤ v * N * (2 ^ 40 + below d) * 10000 ∧ u * N * (2 ^ 40 + above c) * 10000 ≤ (10000 + p) * k * 2 ^ h * 2 ^ 40
def Checked (N h : ℕ) (c : ℤ) : Prop := if -129 ≤ c ∧ c ≤ 128 then Keeps N h 95 512 513 511 c (c + 1) else let k := 2 * c.natAbs - 2
  Keeps N h (if -2048 ≤ c then 134 else 910) k (k + 1) (k - 1) c (c + 1) ∧ ((∃ i < 15, c % 2 ^ i = 0 ∧ c.natAbs < 256 * 2 ^ i) → Keeps N h (if -2048 ≤ c then 95 else 850) (2 * c).natAbs (2 * c + 1).natAbs (2 * c + 1).natAbs c c)
instance {N h c} : Decidable (Checked N h c) := by unfold Checked; infer_instance
set_option maxHeartbeats 2000000 in
theorem checked : ∀ s ∈ segments, ∀ j < s.length, Checked ((s.root + j % 512) * s.slope) s.halvings (s.start + j) := fun s m => by
  have (k) (h : k < 20) : ∀ s ∈ (segments.drop (8 * k)).take 8, ∀ j < s.length, Checked ((s.root + j % 512) * s.slope) s.halvings (s.start + j) := by interval_cases k <;> decide +kernel
  obtain ⟨k, h, m⟩ := (show ∀ s ∈ segments, ∃ k < 20, s ∈ (segments.drop (8 * k)).take 8 by decide +kernel) s m
  exact this k h s m
theorem straight_is {c : ℤ} (h : -25345 ≤ c ∧ c < -1 ∨ 0 < c ∧ c ≤ 4096) : ∃ N h : ℕ, straight c = N / 2 ^ h ∧ Checked N h c := by
  obtain ⟨j, hj, j0, -, sg, i, hi, has, u, v⟩ := Gate.cover ((c - (if c < 0 then -1 else 1)) / 64 + 396).toNat (by omega)
  have m := ((Gate.table j hj j0).2.2 i hi has.1 has.2).1
  obtain ⟨n, rfl, l⟩ : ∃ n : ℕ, c = (Gate.segment j i).start + n ∧ n < (Gate.segment j i).length := ⟨(c - (Gate.segment j i).start).toNat, by simp only [Gate.segment, Piece.segment, Piece.first]; split_ifs at * <;> omega⟩
  exact ⟨_, _, (straight_eq m (by omega)).trans (by congr 1; norm_cast), checked _ m n l⟩
theorem Keeps.real {N h p k u v c d} (K : Keeps N h p k u v c d) (hp : p ≤ 10000) (a : c ≤ 256 * x ∧ 256 * x ≤ d) : let t := (N / 2 ^ h : ℚ) * (1 + exp (-x)); (1 - p / 10000) * k ≤ v * t ∧ u * t ≤ (1 + p / 10000) * k := by
  simp only [Keeps, ← Nat.cast_le (α := ℝ), ← Rat.cast_le (K := ℝ)] at K a; push_cast [Nat.cast_sub hp] at K a ⊢
  have l := (exp_is d).1.trans (mul_le_mul_of_nonneg_left (exp_le_exp.2 (show _ ≤ -(x : ℝ) by linarith)) (by positivity))
  have r := (mul_le_mul_of_nonneg_left (exp_le_exp.2 (show -(x : ℝ) ≤ _ by linarith)) (by positivity)).trans (exp_is c).2
  rw [div_mul_eq_mul_div, ← mul_div_assoc, ← mul_div_assoc, le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
  exact ⟨by nlinarith [mul_le_mul_of_nonneg_left l (show (0 : ℝ) ≤ v * N by positivity)], by nlinarith [mul_le_mul_of_nonneg_left r (show (0 : ℝ) ≤ u * N by positivity)]⟩
theorem Off.mono {ε ε'} (h : Off ε x) (l : ε ≤ ε') : Off ε' x := h.trans (mul_le_mul_of_nonneg_right l (abs_nonneg _))
/-- **The gate's curve**, at any sum and at a bf16 number. -/
theorem silu_near (h : -25345 / 256 ≤ x ∧ x ≤ 2 ^ 132) (z : 1 / 2 ^ 136 < |x|) : Off (if -8 ≤ x then 0.0134 else 0.091) x ∧ (Finite x → Off (if -8 ≤ x then 0.0095 else 0.085) x) := by
  have both (h : Off 0.0095 x) : Off (if -8 ≤ x then 0.0134 else 0.091) x ∧ (Finite x → Off (if -8 ≤ x then 0.0095 else 0.085) x) := ⟨h.mono (by split <;> norm_num), fun _ => h.mono (by split <;> norm_num)⟩
  have x0 : x ≠ 0 := by rintro rfl; norm_num at z
  have lo := Int.floor_le (256 * x); have hi := Int.lt_floor_add_one (256 * x); have s := silu.eq_1 x
  have least : -25345 ≤ ⌊256 * x⌋ := Int.le_floor.2 (by push_cast; linarith)
  have mid : -8 ≤ x ↔ -2048 ≤ ⌊256 * x⌋ := by rw [Int.le_floor]; push_cast; constructor <;> intro <;> linarith
  rw [if_neg fun c => z.not_ge (abs_le.2 ⟨by linarith [c.1], by linarith [c.2]⟩)] at s
  generalize ⌊256 * x⌋ = c at *
  by_cases a : c = -1 ∨ c = 0
  · have K := Keeps.real (x := x) (show Keeps 1 1 95 512 513 511 (-1) 1 by decide +kernel) (by omega) (by rcases a with rfl | rfl <;> push_cast at * <;> constructor <;> linarith)
    exact both (off_near (t := (1 : ℕ) / 2 ^ 1) (k := 512) (by rw [s, if_pos a]; ring) x0 (by norm_num) (cell_near (by positivity) (by linarith)) ⟨le_rfl, le_rfl⟩ (by positivity) (by norm_num at K ⊢; exact K))
  by_cases b : c ≤ 4096; swap
  · have : (4097 : ℚ) ≤ c := by exact_mod_cast not_le.1 b
    have e := (mul_le_mul_of_nonneg_left (exp_le_exp.2 (show -(x : ℝ) ≤ _ by have : ((16 : ℚ) : ℝ) ≤ x := Rat.cast_le.2 (by linarith); push_cast at *; linarith)) (by positivity)).trans (exp_is 4096).2
    have n := cell_near (x := x - 1 / 256) (u := 1 / 16) (by norm_num) (le_abs.2 (.inl (by linarith)))
    rw [show above 4096 = 123734 by decide +kernel] at e; rw [abs_of_pos (a := x - _) (by linarith), ← le_div_iff₀' (by norm_num), abs_le] at n
    exact both (off_near (t := 1) (k := 256) (lo := 1) (hi := 1.001) (by rw [s, if_neg a, if_neg b, if_pos (by linarith), mul_one]) x0 (by norm_num)
      (by rw [abs_of_pos (a := x) (by linarith), ← le_div_iff₀' (by norm_num), abs_le]; constructor <;> linarith) (by push_cast at *; constructor <;> linarith [exp_pos (-x)]) zero_le_one (by norm_num))
  obtain ⟨N, k, t, K⟩ := straight_is (c := c) (by omega)
  rw [if_neg a, if_pos b, t] at s
  have far (n : ℕ) (l : n ≤ c ∨ c < -n) : n ≤ 256 * |x| := by
    rcases l with l | l; exacts [by have : (n : ℚ) ≤ c := (by exact_mod_cast l); linarith [le_abs_self x], by have : (c : ℚ) + 1 ≤ -n := (by exact_mod_cast l); linarith [neg_abs_le x]]
  have w : c ≤ 256 * x ∧ 256 * x ≤ (c + 1 : ℤ) := ⟨lo, by push_cast; linarith⟩
  unfold Checked at K
  by_cases d : -129 ≤ c ∧ c ≤ 128
  · rw [if_pos d] at s K; have := far 1 (by omega); have K := K.real (by omega) w
    exact both (off_near (k := 512) s x0 (by norm_num) (by push_cast at this; linarith [centre_near (x := x) (u := 1 / 2 ^ 16) (by norm_num)]) ⟨le_rfl, le_rfl⟩ (by positivity) (by norm_num at K ⊢; exact K))
  rw [if_neg d] at s K; simp only [mid]
  refine ⟨?_, fun ⟨m, i, m0, _, _, e⟩ => ?_⟩
  · have K := K.1.real (by split <;> omega) w; have f := far (c.natAbs - 1) (by omega)
    obtain ⟨n, e⟩ : ∃ n, c.natAbs = n + 2 := ⟨c.natAbs - 2, by omega⟩
    simp only [e, show 2 * (n + 2) - 2 = 2 * n + 1 + 1 by omega, Nat.add_one_sub_one] at K f; push_cast at f
    exact off_near (k := 2 * n + 2) s x0 (by linarith [n.cast_nonneg (α := ℚ)]) (by nlinarith [centre_near (x := x) (u := 1 / 2 ^ 8) (by norm_num), n.cast_nonneg (α := ℚ)]) ⟨le_rfl, le_rfl⟩ (by positivity)
      (by split_ifs at K ⊢ <;> push_cast at K ⊢ <;> constructor <;> linarith [K.1, K.2])
  have f := far 129 (by omega); have m1 : |(m : ℚ)| ≤ 255 := by exact_mod_cast m0
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, i = n - 8 := ⟨(i + 8).toNat, by_contra fun g => by
    have := mul_le_mul m1 (zpow_le_zpow_right₀ one_le_two (show i ≤ -9 by omega)) (by positivity) (by norm_num)
    rw [e, abs_mul, abs_of_pos (a := 2 ^ i) (by positivity)] at f; norm_num at this f; linarith⟩
  replace e : 256 * x = (m * 2 ^ n : ℤ) := by rw [e, zpow_sub₀ two_ne_zero, zpow_natCast]; push_cast; ring
  obtain rfl : c = m * 2 ^ n := by rw [e] at lo hi; norm_cast at lo hi; push_cast at lo hi; omega
  have p : (m * 2 ^ n).natAbs = m.natAbs * 2 ^ n := by simp [Int.natAbs_mul, Int.natAbs_pow]
  have q := Nat.mul_le_mul_right (2 ^ n) (show 1 ≤ m.natAbs from Int.natAbs_pos.2 (by rintro rfl; omega))
  have K := (K.2 ⟨n, (Nat.pow_lt_pow_iff_right one_lt_two).1 (by omega), by simp, p ▸ Nat.mul_lt_mul_of_pos_right (by rw [abs_le] at m0; omega) (Nat.two_pow_pos n)⟩).real (by split <;> omega) ⟨e.ge, e.le⟩
  generalize m * 2 ^ n = c at *
  have c0 : (129 : ℝ) ≤ c ∨ (c : ℝ) ≤ -129 := by norm_cast; omega
  rw [centre, show x / _ = c by rw [← e]; ring, Int.floor_intCast] at s
  simp only [Nat.cast_natAbs] at K
  generalize hp : (if -2048 ≤ c then 95 else 850 : ℕ) = p at K
  rw [show (if -2048 ≤ c then 0.0095 else 0.085 : ℝ) = p / 10000 by rw [← hp]; split <;> norm_num]
  refine off_of (r := |(2 * c + 1 : ℝ)| * ((N / 2 ^ k : ℚ) * (1 + exp (-x))) / |(2 * c : ℝ)|) ?_ (by rw [le_div_iff₀ (by rw [abs_pos]; rcases c0 with c0 | c0 <;> linarith), div_le_iff₀ (by rw [abs_pos]; rcases c0 with c0 | c0 <;> linarith)]; exact_mod_cast K)
  rw [s, mul_div_right_comm, ← abs_div, abs_of_pos (c0.elim (fun _ => by positivity) fun _ => div_pos_of_neg_of_neg (by linarith) (by linarith))]
  generalize 1 + exp (-x) = y
  have : (c : ℝ) ≠ 0 := by rcases c0 with c0 | c0 <;> linarith
  rw [show x = c / 256 by linarith]; push_cast; field_simp; ring
theorem silu_zero (h : x < -25345 / 256) : silu x = 0 := by
  have : ⌊256 * x⌋ < -25345 := by rw [Int.floor_lt]; push_cast; linarith
  rw [silu, if_neg (fun x => by linarith [x.1]), if_neg (by omega), if_pos (by omega), straight_zero this, mul_zero]
/-- Just under -99 it isn't 0. -/
example : silu (-99 - 1 / 512) ≠ 0 := by decide +kernel
end KL.Bf16
