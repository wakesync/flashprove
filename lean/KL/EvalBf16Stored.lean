-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/EvalBf16Stored.lean: bf16's scalars equal the functions that this folder's programs are proved against (KL.Bf16, KL.Far); roundBf16, exp2NegBin, sigmoid and silu run as these. Proofs from ../lean-spec. -/
import KL.EvalBf16Scalars
import KL.FarF
import KL.Bf16Nearest
import KL.TurnNumbers
namespace KL.Eval.Bf16
namespace Stored
open KL.Bf16 hiding sigmoid silu
theorem nearest_mono {x y : ℚ} (h : x ≤ y) : nearest x ≤ nearest y := by
  obtain rfl | h := h.eq_or_lt; · rfl
  have a := sq_le_sq.2 ((nearest_is x).2 _ (nearest_is y).1)
  have b := sq_le_sq.2 ((nearest_is y).2 _ (nearest_is x).1)
  by_contra! c
  nlinarith [mul_pos (sub_pos.2 h) (sub_pos.2 c)]
theorem real_form {s : ℝ} (pos : 0 < s) (_ : s ≤ 1) :
    roundTo 7 133 s = ⌊s / 2 ^ max (Int.log 2 s - 7) (-133) + 1 / 2⌋ * 2 ^ max (Int.log 2 s - 7) (-133) := by
  simp only [roundTo, abs_of_pos pos, Rat.cast_zpow, Rat.cast_ofNat]
theorem log_cast (y : ℚ) : Int.log 2 |(y : ℝ)| = Int.log 2 |y| := by
  rw [← Rat.cast_abs]; unfold Int.log
  simp only [← Rat.cast_inv, ← Int.floor_toNat, ← Int.ceil_toNat, Rat.floor_cast, Rat.ceil_cast]
  congr 1; exact propext (by exact_mod_cast Iff.rfl)
theorem cast_form {s : ℚ} (pos : 0 < s) (one : s ≤ 1) : nearest s = roundTo 7 133 (s : ℝ) := by
  have : max (-largest) (min s largest) = s := by unfold largest; rw [min_eq_left (by linarith), max_eq_right (by linarith)]
  unfold roundTo nearest spacing
  simp only [this, log_cast]
  congr 2
  rw [← Rat.floor_cast (α := ℝ)]; push_cast; rfl
theorem written (x : ℚ) : Bf16.sigmoid x = roundTo 7 133 (1 / (1 + Real.exp (-nearest x))) := by
  unfold Bf16.sigmoid; simp only [Real.sigmoid_def, one_div]; rfl
theorem real_mono {s t : ℝ} (pos : 0 < s) (le : s ≤ t) (one : t ≤ 1) : roundTo 7 133 s ≤ roundTo 7 133 t := by
  rw [real_form pos (le.trans one), real_form (pos.trans_le le) one]
  have logs := Int.log_mono_right (b := 2) pos le
  have above : s < 2 ^ (Int.log 2 s + 1) := by exact_mod_cast Int.lt_zpow_succ_log_self (b := 2) one_lt_two s
  have below : 2 ^ Int.log 2 t ≤ t := by exact_mod_cast Int.zpow_log_le_self (b := 2) one_lt_two (pos.trans_le le)
  generalize ha : max (Int.log 2 s - 7) (-133) = a
  generalize hb : max (Int.log 2 t - 7) (-133) = b
  obtain rfl | lt := (show a ≤ b by omega).eq_or_lt
  · gcongr
  have u : ⌊s / 2 ^ a + 1 / 2⌋ ≤ 256 := by
    have : s / 2 ^ a < 2 ^ (8 : ℤ) := by
      rw [div_lt_iff₀ (by positivity), ← zpow_add₀ two_ne_zero]
      exact above.trans_le (zpow_le_zpow_right₀ one_le_two (by omega))
    rw [Int.floor_le_iff]; norm_num at this ⊢; linarith
  have v : 128 ≤ ⌊t / 2 ^ b + 1 / 2⌋ := by
    have : 2 ^ (7 : ℤ) ≤ t / 2 ^ b := by
      rw [le_div_iff₀ (by positivity), ← zpow_add₀ two_ne_zero]
      exact (zpow_le_zpow_right₀ one_le_two (by omega)).trans below
    rw [Int.le_floor]; norm_num at this ⊢; linarith
  calc _ ≤ ((256 : ℤ) : ℚ) * 2 ^ a := by gcongr
    _ = ((128 : ℤ) : ℚ) * 2 ^ (a + 1) := by rw [zpow_add_one₀ two_ne_zero]; push_cast; ring
    _ ≤ ((128 : ℤ) : ℚ) * 2 ^ b := mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ one_le_two lt) (by norm_num)
    _ ≤ _ := by gcongr
/-- Squares a number with 256 bits after the point, rounding down. -/
def squares (n : ℕ) : ℕ → ℕ
  | 0 => n
  | k + 1 => squares n k ^ 2 / 2 ^ 256
theorem squares_le {n : ℕ} {x : ℝ} (h : (n : ℝ) / 2 ^ 256 ≤ Real.exp x) (k : ℕ) :
    (squares n k : ℝ) / 2 ^ 256 ≤ Real.exp (2 ^ k * x) := by
  induction k with
  | zero => simpa [squares] using h
  | succ k ih =>
    calc _ ≤ ((squares n k : ℝ) ^ 2 / 2 ^ 256) / 2 ^ 256 := by
          rw [squares]; gcongr; exact Nat.cast_div_le.trans (by simp only [Nat.cast_pow, Nat.cast_ofNat, le_refl])
      _ = ((squares n k : ℝ) / 2 ^ 256) ^ 2 := by ring
      _ ≤ Real.exp (2 ^ k * x) ^ 2 := by gcongr
      _ = _ := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
def expBelow (v : ℚ) : ℕ := squares (2 ^ 256 + 2 ^ 208 * v.num / v.den).toNat 48
theorem expBelow_le (v : ℚ) : (expBelow v : ℝ) / 2 ^ 256 ≤ Real.exp v := by
  refine (squares_le (x := v / 2 ^ 48) ?_ 48).trans_eq (by congr 1; ring)
  have low : ((2 ^ 208 * v.num / v.den : ℤ) : ℝ) ≤ 2 ^ 208 * v := by
    rw [Rat.cast_def, ← mul_div_assoc, le_div_iff₀ (by exact_mod_cast v.den_pos)]
    have := (Int.cast_le (R := ℝ)).2 (Int.ediv_mul_le (2 ^ (208 : ℕ) * v.num) (b := v.den) (by exact_mod_cast v.den_nz))
    simpa only [Int.cast_mul, Int.cast_natCast, Int.cast_pow, Int.cast_ofNat] using this
  generalize (2 ^ 208 * v.num / v.den : ℤ) = m at low
  rw [div_le_iff₀ (by positivity), ← Int.cast_natCast, Int.toNat_eq_max]
  push_cast
  exact max_le (by linarith [Real.add_one_le_exp ((v : ℝ) / 2 ^ 48)]) (by positivity)
def lower (v : ℚ) : ℚ := mkRat (expBelow v) (2 ^ 256 + expBelow v)
def upper (v : ℚ) : ℚ := mkRat (2 ^ 256) (2 ^ 256 + expBelow (-v))
theorem curve_le_one (x : ℝ) : 1 / (1 + Real.exp x) ≤ 1 :=
  (div_le_one (by positivity)).2 (by linarith [Real.exp_pos x])
theorem lower_le {v x : ℚ} (pos : 0 < lower v) (h : v ≤ nearest x) : nearest (lower v) ≤ Bf16.sigmoid x := by
  rw [written, cast_form pos (by rw [lower, Rat.mkRat_eq_div, div_le_one (by positivity)]; push_cast; linarith [(by positivity : (0 : ℚ) < 2 ^ 256)])]
  refine real_mono (by exact_mod_cast pos) ?_ (curve_le_one _)
  have e := (expBelow_le v).trans (Real.exp_le_exp.2 (Rat.cast_le.2 h))
  rw [lower, Rat.mkRat_eq_div]
  generalize expBelow v = n at e
  have e := mul_le_mul_of_nonneg_right e (Real.exp_pos (-nearest x)).le
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at e
  push_cast
  rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
theorem le_upper {v x : ℚ} (h : nearest x ≤ v) : Bf16.sigmoid x ≤ nearest (upper v) := by
  rw [written, cast_form (s := upper v) (by rw [upper, Rat.mkRat_eq_div]; positivity) (by rw [upper, Rat.mkRat_eq_div, div_le_one (by positivity)]; push_cast; linarith [(expBelow (-v)).cast_nonneg (α := ℚ)])]
  have e := (expBelow_le (-v)).trans (Real.exp_le_exp.2 (Rat.cast_le.2 (neg_le_neg h)))
  rw [upper, Rat.mkRat_eq_div]
  generalize expBelow (-v) = n at e
  push_cast at e ⊢
  refine real_mono (by positivity) ?_ ((div_le_one (by positivity)).2 (by linarith [n.cast_nonneg (α := ℝ)]))
  rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
theorem sigmoid_nonneg (x : ℚ) : 0 ≤ Bf16.sigmoid x := by
  rw [written, real_form (by positivity) (curve_le_one _)]; positivity
theorem sigmoid_le_one (x : ℚ) : Bf16.sigmoid x ≤ 1 := by
  rw [written]
  refine (real_mono (t := (1 : ℚ)) (by positivity) (by simpa using curve_le_one _) (by simp)).trans ?_
  rw [← cast_form one_pos le_rfl]; decide +kernel
/-- `a` lies halfway between the neighbouring numbers `q * 2 ^ z` and `(q + 1) * 2 ^ z` of bf16. -/
abbrev Halfway (a : ℚ) (q z : ℤ) : Prop :=
  (-133 ≤ z ∧ z ≤ 0) ∧ (128 ≤ q ∧ q ≤ 255 ∨ -256 ≤ q ∧ q ≤ -129) ∧ a = (q + 1 / 2) * 2 ^ z
theorem Halfway.below {a x : ℚ} {q z : ℤ} (h : Halfway a q z) (lt : x < a) : nearest x ≤ q * 2 ^ z := by
  obtain ⟨⟨lo, hi⟩, range, rfl⟩ := h
  refine (nearest_mono (le_max_left x (q * 2 ^ z))).trans_eq ?_
  have pos : (0 : ℚ) < 2 ^ z := by positivity
  have one : (2 : ℚ) ^ z ≤ 1 := zpow_le_one_of_nonpos₀ one_le_two hi
  have l := le_max_right x (q * 2 ^ z)
  have r : max x (q * 2 ^ z) < (q + 1 / 2) * 2 ^ z := max_lt lt (by linarith)
  generalize max x (q * 2 ^ z) = y at l r
  have size : 2 ^ z * 128 ≤ |y| ∧ |y| ≤ 2 ^ z * 256 := by
    qify at range
    obtain ⟨a, b⟩ | ⟨a, b⟩ := range
    · rw [abs_of_nonneg (by nlinarith)]; constructor <;> nlinarith
    · rw [abs_of_nonpos (by nlinarith)]; constructor <;> nlinarith
  rw [nearest_at lo (.inr (by rw [zpow_add₀ two_ne_zero]; norm_num; exact size.1))
    (by rw [zpow_add₀ two_ne_zero]; norm_num; exact size.2) (by unfold largest; linarith [size.2])]
  congr 2
  rw [← le_div_iff₀ pos] at l; rw [← div_lt_iff₀ pos] at r
  rw [Int.floor_eq_iff]; constructor <;> linarith
def topValue (steps : List (ℤ × ℕ)) : ℚ := steps.head?.elim 0 (coded ·.2 / 2 ^ 133)
/-- At `a` the rounded sigmoid is at least `after`, and below `a` at most `before`. -/
def stepOk (a before after : ℚ) : Bool :=
  let z := Int.log 2 |a| - 7
  let q := ⌊a / 2 ^ z⌋
  Halfway a q z ∧ nearest (upper (q * 2 ^ z)) ≤ before ∧ 0 < lower (nearest a) ∧ after ≤ nearest (lower (nearest a))
def stepsOk : List (ℤ × ℕ) → Bool
  | [] => true
  | s :: rest => stepOk (s.1 / 2 ^ 20) (topValue rest) (topValue [s]) && stepsOk rest
theorem steps_eq (t : ℚ) (steps) (ok : stepsOk steps = true) (top : Bf16.sigmoid t ≤ topValue steps) :
    Bf16.sigmoid t = (steps.find? fun s : ℤ × ℕ => s.1 ≤ 2 ^ 20 * t).elim (0 : ℚ) (coded ·.2 / 2 ^ 133) := by
  induction steps with
  | nil => exact le_antisymm top (sigmoid_nonneg t)
  | cons s rest ih =>
    rw [stepsOk, Bool.and_eq_true] at ok
    obtain ⟨half, before, pos, after⟩ := of_decide_eq_true ok.1
    by_cases c : (s.1 : ℚ) ≤ 2 ^ 20 * t
    · rw [List.find?_cons_of_pos (by simpa using c)]
      exact le_antisymm top (after.trans (lower_le pos (nearest_mono (by linarith))))
    · rw [List.find?_cons_of_neg (by simpa using c)]
      exact ih ok.2 ((le_upper (half.below (by linarith))).trans before)
theorem table_ok : stepsOk sigmoidSteps.reverse = true := by decide +kernel
theorem table_top : topValue sigmoidSteps.reverse = 1 := by decide +kernel
theorem table : ∀ i < 256, let n := KL.Far.curve.getD i 0
    0 < n ∧ (2 * n - 1) ^ 512 ≤ 2 ^ (6655 - 2 * i) ∧ 2 ^ (6655 - 2 * i) < (2 * n + 1) ^ 512 := by decide +kernel
theorem of_powers {n k m : ℕ} {x : ℝ} (hk : k ≠ 0) (pos : 0 ≤ x) (e : (2 * x) ^ k = (2 : ℝ) ^ m) (p : 0 < n)
    (a : (2 * n - 1) ^ k ≤ 2 ^ m) (b : 2 ^ m < (2 * n + 1) ^ k) : ⌊x + 1 / 2⌋ = n := by
  have a' : ((2 * n - 1 : ℕ) : ℝ) ≤ 2 * x := le_of_pow_le_pow_left₀ hk (by positivity) (by rw [e]; exact_mod_cast a)
  have b' : 2 * x < ((2 * n + 1 : ℕ) : ℝ) := lt_of_pow_lt_pow_left₀ k (by positivity) (by rw [e]; exact_mod_cast b)
  rw [Nat.cast_sub (by omega)] at a'; push_cast at a' b'
  rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
/-- KL.Far.curve is the formula. -/
theorem curve_eq (i : ℕ) (h : i < 256) : ⌊(2 : ℝ) ^ (12 - ((i : ℝ) + 1 / 2) / 256) + 1 / 2⌋ = KL.Far.curve.getD i 0 := by
  obtain ⟨p, a, b⟩ := table i h
  refine of_powers (k := 512) (m := 6655 - 2 * i) (by decide) (by positivity) ?_ p a b
  rw [mul_comm, ← Real.rpow_add_one two_ne_zero, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, ← Real.rpow_natCast 2, Nat.cast_sub (by omega)]
  refine congrArg _ ?_; push_cast; ring
theorem decay_eq (y : ℤ) : exp2NegBin y = KL.Far.decay y := by
  obtain ⟨i, e⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg y (by decide : (256 : ℤ) ≠ 0))
  unfold exp2NegBin KL.Far.decay
  refine if_congr (by omega) ?_ rfl
  rw [e, Int.cast_natCast, curve_eq i (by omega), Int.toNat_natCast, mul_comm]; rfl
def tup (s : KL.Bf16.Segment) : ℤ × ℕ × ℕ × ℕ × ℕ := (s.start, s.length, s.root, s.slope, s.halvings)
theorem slope_eq (k : ℤ) : siluSlope k = KL.Bf16.straight k := by
  unfold siluSlope KL.Bf16.straight
  have e (a b : List (ℤ × ℕ × ℕ × ℕ × ℕ)) (h : a = b) (k : ℤ) : a.find? (fun (first, length, _) => decide (first ≤ k ∧ k < first + length)) = b.find? (fun (first, length, _) => decide (first ≤ k ∧ k < first + length)) := by rw [h]
  dsimp only
  rw [e _ (KL.Bf16.segments.map tup) (by decide +kernel)]
  rw [List.find?_map]
  have f : ((fun x : ℤ × ℕ × ℕ × ℕ × ℕ => match x with | (first, length, _) => decide (first ≤ k ∧ k < first + length)) ∘ tup) = fun s => decide (s.start ≤ k ∧ k < s.start + s.length) := rfl
  rw [f]
  cases KL.Bf16.segments.find? fun s => decide (s.start ≤ k ∧ k < s.start + s.length) <;> rfl
end Stored
@[csimp] theorem roundBf16_eq : @roundBf16 = @KL.Bf16.nearest := rfl
theorem sqrtRatio_eq : sqrtRatio = KL.Bf16.inverseRoot := rfl
theorem exp2Neg_eq : exp2Neg = KL.Bf16.decay := rfl
theorem roundHalfAway_eq : roundHalfAway = KL.Far.near := rfl
@[csimp] theorem exp2NegBin_eq : @exp2NegBin = @KL.Far.decay := funext Stored.decay_eq
@[csimp] theorem sigmoid_eq : @sigmoid = @KL.Bf16.sigmoid := funext fun t => Stored.steps_eq t _ Stored.table_ok (Stored.table_top ▸ Stored.sigmoid_le_one t)
@[csimp] theorem silu_eq : @silu = @KL.Bf16.silu := by funext x; unfold silu KL.Bf16.silu; simp only [Stored.slope_eq]; rfl
open KL.Says.Fix in
theorem round16_eq : round16 = KL.Says.Fix.rounded := by
  funext x
  by_cases z : x = 0
  · subst z; rw [rounded_zero]; norm_num [round16, roundTo]
  have p : 0 < |x| := abs_pos.2 z
  have e : max (Int.log 2 |x| - 15) (-52) = (lost (2 ^ 52 * x) : ℤ) - 52 := by
    have l : Int.log 2 (2 ^ 52 * |x|) = Int.log 2 |x| + 52 := by
      have a := Int.zpow_log_le_self (b := 2) one_lt_two p
      have b := Int.lt_zpow_succ_log_self (b := 2) one_lt_two |x|
      push_cast at a b
      refine le_antisymm (Int.lt_add_one_iff.1 ((Int.lt_zpow_iff_log_lt one_lt_two (by positivity)).1 ?_)) ((Int.zpow_le_iff_le_log one_lt_two (by positivity)).1 ?_)
      · rw [add_right_comm, zpow_add₀ (by norm_num)]; push_cast; norm_num; linarith
      · rw [zpow_add₀ (by norm_num)]; push_cast; norm_num; linarith
    rw [lost, abs_mul, abs_of_pos (a := (2 : ℝ) ^ 52) (by positivity), Nat.log2_eq_log_two]
    by_cases big : 1 ≤ 2 ^ 52 * |x|
    · rw [Int.log_of_one_le_right _ big] at l; omega
    · rw [Nat.floor_eq_zero.2 (not_le.1 big)]
      rw [Int.log_of_right_le_one _ (not_le.1 big).le] at l; simp; omega
  unfold round16 roundTo KL.Says.Fix.rounded sixteen
  rw [e, zpow_sub₀ two_ne_zero]; dsimp only; push_cast
  rw [zpow_natCast, zpow_natCast, show x / (2 ^ lost (2 ^ 52 * x) / 4503599627370496) = 2 ^ 52 * x / 2 ^ lost (2 ^ 52 * x) by field_simp; norm_num]
  norm_num; ring
end KL.Eval.Bf16
