-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/Bf16Sizes.lean: the sizes of weights, norms and their sums. -/
import KL.Bf16Fit
import KL.Bf16Store
import KL.Bf16Rules
set_option exponentiation.threshold 900
namespace KL.Bf16
open Finset Spec
variable {Z : Frame} {w : Layer} {x y : ℚ} {N G : List ℕ → ℚ} {X : ℕ → ℚ}

/-- What a bf16 number keeps to. -/
def Short (x : ℚ) : Prop := Grid 133 x ∧ |x| ≤ 2 ^ 128
/-- A norm's width and epsilon. -/
def Normal (Z : Frame) (N : List ℕ → ℚ) : Prop := (∀ l, Short (N l)) ∧ (1 ≤ ∑ i ∈ range 4, N [0, i] ∧ ∑ i ∈ range 4, N [0, i] ≤ Z.width) ∧ 1 / 2 ^ 64 ≤ ∑ i ∈ range 4, N [1, i] ∧ ∑ i ∈ range 4, N [1, i] ≤ Z.width
/-- A layer's weights, with 0 outside their axes. -/
structure Plain (Z : Frame) (w : Layer) : Prop where
  short : ∀ key l, Short (w key l)
  turns : ∀ l, |w "turn_q" l| ≤ 7 ∧ |w "turn_k" l| ≤ 7
  norms : Normal Z (w "numbers1") ∧ Normal Z (w "numbers2")
abbrev Switched (w : Layer) : Prop := w "dense" [0, 0] = 0 ∨ w "dense" [0, 0] = 1
structure Sized (Z : Frame) (w : Layer) : Prop extends Plain Z w where
  sources : ∀ h < Z.heads, ∃ g < Z.sources, ∀ g' < Z.sources, w "sources" [h, g'] = if g' = g then 1 else 0
theorem Grid.sum {p n} {f : ℕ → ℚ} (h : ∀ k < n, Grid p (f k)) : Grid p (∑ k ∈ range n, f k) := sum_induction _ _ (fun _ _ => .add) ⟨0, by simp⟩ fun k m => h k (mem_range.1 m)
theorem mul_le {A B : ℚ} (hx : |x| ≤ A) (hy : |y| ≤ B) : |x * y| ≤ A * B := abs_mul x y ▸ mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)
theorem add_le {A B : ℚ} (hx : |x| ≤ A) (hy : |y| ≤ B) : |x + y| ≤ A + B := (abs_add_le ..).trans (add_le_add hx hy)
theorem sum_le {n m : ℕ} {f : ℕ → ℚ} {A : ℚ} (h : ∀ k < n, |f k| ≤ A) (l : n ≤ m) (p : 0 ≤ A := by positivity) : |∑ k ∈ range n, f k| ≤ m * A :=
  (abs_sum_le_sum_abs ..).trans ((sum_le_card_nsmul _ _ A fun k c => h k (mem_range.1 c)).trans (by rw [card_range, nsmul_eq_mul]; gcongr))
theorem nearest_short (x) : Short (nearest x) := by
  simp only [nearest, spacing]
  have l : |max (-largest) (min x largest)| ≤ 255 * 2 ^ 120 := abs_le.2 ⟨le_max_left .., max_le (by norm_num [largest]) (min_le_right ..)⟩
  generalize max (-largest) (min x largest) = y at *
  have z : max (Int.log 2 |y| - 7) (-133) ≤ 120 := by
    by_cases h : y = 0; · simp [h]
    have := (Int.lt_zpow_iff_log_lt (R := ℚ) one_lt_two (x := 128) (abs_pos.2 h)).1 (l.trans_lt (by norm_num)); omega
  refine ⟨((Grid.int _).mul (.two _)).mono, ?_⟩
  have u := zpow_le_zpow_right₀ (one_le_two (α := ℚ)) z; have p : (0 : ℚ) < 2 ^ max (Int.log 2 |y| - 7) (-133) := by positivity
  generalize (2 : ℚ) ^ max (Int.log 2 |y| - 7) (-133) = s at *
  have a := mul_le_mul_of_nonneg_right (Int.floor_le (y / s + 1 / 2)) p.le; have b := mul_le_mul_of_nonneg_right (Int.lt_floor_add_one (y / s + 1 / 2)).le p.le
  rw [add_mul, div_mul_cancel₀ _ p.ne'] at a b; rw [abs_le] at *; norm_num at u; constructor <;> linarith
theorem finished_short (i d) : Short (finished Z w X i d) := by unfold finished; split <;> exact nearest_short _
variable (hZ : Z.width < 2 ^ 14) (hN : Normal Z N) (hX : ∀ d, Short (X d))
include hZ hN hX
/-- The factor is m 2 ^ k, for the total T. -/
theorem factor_is : ∃ m k T V : ℕ, (8192 ≤ m ∧ m < 16384 ∧ k ≤ 174) ∧ factor Z N X = m * 2 ^ k / 2 ^ 148 ∧ (T / 2 ^ 266 = ∑ d ∈ range Z.width, X d * X d + ∑ i ∈ range 4, N [1, i] ∧ T < 2 ^ 536) ∧
    (V = (∑ i ∈ range 4, N [0, i]) * 2 ^ 562 ∧ V < 2 ^ 576) ∧ (m * 2 ^ k) ^ 2 * T ≤ V ∧ V < ((m + 1) * 2 ^ k) ^ 2 * T := by
  obtain ⟨g, ⟨w0, w1⟩, e0, e1⟩ := hN
  obtain ⟨T, hT⟩ := (Grid.sum (n := Z.width) fun d _ => (hX d).1.mul (hX d).1).add (Grid.sum (n := 4) fun i _ => (g [1, i]).1.mono)
  obtain ⟨V, hV⟩ := Grid.sum (p := 562) (n := 4) fun i _ => (g [0, i]).1.mono
  have z : (Z.width : ℚ) ≤ 16383 := by exact_mod_cast Nat.le_of_lt_succ hZ
  have s0 := sum_nonneg fun d (_ : d ∈ range Z.width) => mul_self_nonneg (X d); have s1 := (abs_le.1 (sum_le (fun d _ => mul_le (hX d).2 (hX d).2) (Nat.le_of_lt_succ hZ))).2
  have t : (2 : ℚ) ^ 202 ≤ T ∧ (T : ℚ) < 2 ^ 536 ∧ (2 : ℚ) ^ 562 ≤ V ∧ (V : ℚ) < 2 ^ 576 := by push_cast at s1 hT; exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  norm_cast at t
  lift T to ℕ using by omega
  lift V to ℕ using by omega
  have q : ⌊(2 ^ 296 * ((V : ℤ) / 2 ^ 562) / ((T : ℤ) / 2 ^ (133 + 133)) : ℚ)⌋.toNat = V / T := by rw [Int.floor_toNat, ← Nat.floor_div_eq_div (K := ℚ)]; congr 1; push_cast; ring
  have r0 : 2 ^ 13 ≤ (V / T).sqrt := Nat.le_sqrt.2 ((Nat.le_div_iff_mul_le (by omega)).2 (by omega))
  have r1 : (V / T).sqrt < 2 ^ 188 := Nat.sqrt_lt.2 ((Nat.div_lt_iff_lt_mul (by omega)).2 (by omega))
  have a := (Nat.le_div_iff_mul_le (show 0 < T by omega)).1 (Nat.sqrt_le' (V / T)); have b := (Nat.div_lt_iff_lt_mul (show 0 < T by omega)).1 (Nat.lt_succ_sqrt' (V / T))
  simp only [factor, inverseRoot, hT, hV, q]
  generalize (V / T).sqrt = r at *
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' (show 14 ≤ r.size from Nat.lt_size.2 r0)
  have := Nat.size_le.2 r1; have u := Nat.lt_size.1 (show k + 13 < r.size by omega); have v := Nat.size_le.1 hk.le; have p := Nat.two_pow_pos k
  rw [pow_add] at u v
  exact ⟨r / 2 ^ k, k, T, V, ⟨(Nat.le_div_iff_mul_le p).2 (by omega), (Nat.div_lt_iff_lt_mul p).2 (by omega), by omega⟩, by simp [hk], ⟨rfl, by omega⟩, ⟨by simp, by omega⟩,
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.div_mul_le_self ..) 2)).trans a, b.trans_le (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (mul_comm (2 ^ k) _ ▸ Nat.lt_mul_div_succ r p) 2))⟩
/-- A sum over a normed row. -/
theorem normed_sum_le (hG : ∀ l, Short (G l)) {u : ℕ → ℚ} {A} (hu : ∀ d < Z.width, |u d| ≤ A) (p : 0 ≤ A := by positivity) : |∑ d ∈ range Z.width, normed Z N G X d * u d| ≤ 16383 * (2 ^ 128 * A) := by
  obtain ⟨m, k, T, V, -, f, ⟨t, -⟩, ⟨v, -⟩, l, -⟩ := factor_is hZ hN hX
  have z : (Z.width : ℚ) ≤ 16383 := by exact_mod_cast Nat.le_of_lt_succ hZ
  have l : ((m * 2 ^ k) ^ 2 * T : ℚ) ≤ V := by exact_mod_cast l
  have s : factor Z N X ^ 2 * ∑ d ∈ range Z.width, X d * X d ≤ Z.width := (mul_le_mul_of_nonneg_left (show _ ≤ (T : ℚ) / 2 ^ 266 by linarith [hN.2.2.1]) (sq_nonneg _)).trans (by rw [f]; linarith [hN.2.1.2])
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun d c => (mul_le (mul_le (A := (1 + factor Z N X ^ 2 * (X d * X d)) / 2) ?_ (hG _).2) (hu d (mem_range.1 c))).trans_eq (mul_assoc ..)).trans ?_)
  · rw [abs_le]; constructor <;> nlinarith only [sq_nonneg (X d * factor Z N X + 1), sq_nonneg (X d * factor Z N X - 1)]
  rw [← sum_mul, ← sum_div, sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_one]; gcongr; linarith
theorem normed_grid (hG : ∀ l, Short (G l)) (d) : Grid 414 (normed Z N G X d) := have ⟨m, k, _, _, _, f, _⟩ := factor_is hZ hN hX; ((hX d).1.mul (q := 148) ⟨m * 2 ^ k, by simp [f]⟩).mul (hG _).1
theorem line_le (hG : ∀ l, Short (G l)) {u : List ℕ → ℚ} (hu : ∀ l, Short (u l)) (l) : Grid 547 (line Z.width (normed Z N G X) u l) ∧ |line Z.width (normed Z N G X) u l| ≤ 2 ^ 270 :=
  ⟨.sum fun d _ => (normed_grid hZ hN hX hG d).mul (hu _).1, (normed_sum_le hZ hN hX hG fun _ _ => (hu _).2).trans (by norm_num)⟩
end KL.Bf16
