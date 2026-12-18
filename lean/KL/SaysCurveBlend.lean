-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/SaysCurveBlend.lean: the curves of state space and of several experts in bf16 follow theirs, if the test curvesOk passes (kld near; no key asks it). -/
import KL.SaysCurveStep
import KL.MixScanF
import KL.MixCurves
import KL.Bf16Errors
set_option compiler.extract_closed false
namespace KL.Says.Blend
open Spec Bf16 Bf16.Mix Bf16.Mix.Scan
def Within (x : ℤ) (u : ℤ × ℤ) : Prop := u.1 ≤ x ∧ x ≤ u.2
def times (u v : ℤ × ℤ) : ℤ × ℤ := (min (min (u.1 * v.1) (u.1 * v.2)) (min (u.2 * v.1) (u.2 * v.2)), max (max (u.1 * v.1) (u.1 * v.2)) (max (u.2 * v.1) (u.2 * v.2)))
theorem Within.times {x y u v} (a : Within x u) (b : Within y v) : Within (x * y) (times u v) := by
  have f (c : ℤ) {x u} (a : Within x u) : min (c * u.1) (c * u.2) ≤ c * x ∧ c * x ≤ max (c * u.1) (c * u.2) := by
    rcases le_total 0 c with k | k; exacts [⟨min_le_of_left_le (mul_le_mul_of_nonneg_left a.1 k), le_max_of_le_right (mul_le_mul_of_nonneg_left a.2 k)⟩, ⟨min_le_of_right_le (mul_le_mul_of_nonpos_left a.2 k), le_max_of_le_left (mul_le_mul_of_nonpos_left a.1 k)⟩]
  have p := f y a; simp only [mul_comm y] at p
  exact ⟨(min_le_min (f _ b).1 (f _ b).1).trans p.1, p.2.trans (max_le_max (f _ b).2 (f _ b).2)⟩
def span (c : Mix.Curve) (p : ℕ) (r : ℤ × ℤ) : ℤ × ℤ := c.turns.foldl (fun q s => let k := 2 ^ (c.places - s.read); let u := times q (r.1 / k, r.2 / k); let y x := (x + s.coefs.getD p 0 * 2 ^ s.read + 2 ^ (s.cut - 1)) / 2 ^ s.cut; (y u.1, y u.2))
  (c.first.getD p 0, c.first.getD p 0)
theorem run_within {c : Mix.Curve} {p x r} (h : Within x r) : Within (c.run p x) (span c p r) := by
  unfold Curve.run span; have : Within (c.first.getD p 0) (c.first.getD p 0, c.first.getD p 0) := ⟨le_rfl, le_rfl⟩
  generalize (c.first.getD p 0, c.first.getD p 0) = u at *; generalize c.first.getD p 0 = y at *
  induction c.turns generalizing u y with
  | nil => exact this
  | cons s l ih =>
    have := this.times (v := (_, _)) ⟨Int.ediv_le_ediv (two_pow_pos (c.places - s.read)) h.1, Int.ediv_le_ediv (two_pow_pos _) h.2⟩
    exact ih _ _ ⟨Int.ediv_le_ediv (two_pow_pos _) (by have := this.1; omega), Int.ediv_le_ediv (two_pow_pos _) (by have := this.2; omega)⟩

/-- Within an octave of 2 ^ 20 it doubles or halves, from 2 ^ bits. -/
def Octave (c : Mix.Curve) (bits : ℕ) (sign : ℤ) : Prop := ∀ a : ℤ, let y := (2 : ℝ) ^ ((sign * (a % 2 ^ 20) : ℤ) / 2 ^ 20 : ℝ); |c.at a / 2 ^ bits - y| ≤ y / 64
def octaveOk (c : Mix.Curve) (bits : ℕ) (sign : ℤ) : Bool := decide (c.places ≤ 20) && parts (fun a b => let k := 2 ^ c.places; let v := span c (a / k).toNat (a % k, b % k); let z := times (4 * sign, 4 * sign) (a, b)
  b / k = a / k ∧ 2 ^ 36 * v.2 ≤ 2 ^ bits * (65 * twoBy (under 6051101) z.1) ∧ 2 ^ bits * (63 * twoBy (above 6051102) z.2) ≤ 2 ^ 36 * v.1) 21 0 (2 ^ 20 - 1)
theorem octave_of {c bits sign} (h : octaveOk c bits sign) : Octave c bits sign := fun x => by
  obtain ⟨n, h⟩ := Bool.and_eq_true_iff.1 h
  obtain ⟨a, b, i, t⟩ := part_of (x := x % 2 ^ 20) _ _ _ h (by omega) (by omega); obtain ⟨e, t⟩ := of_decide_eq_true t
  rw [Curve.at, ← Int.emod_emod_of_dvd x (pow_dvd_pow 2 (of_decide_eq_true n))]; generalize x % 2 ^ 20 = x at *
  have k := two_pow_pos c.places; have u : x / 2 ^ c.places = a / 2 ^ c.places := ((Int.ediv_le_ediv k i.2.2).trans e.le).antisymm (Int.ediv_le_ediv k i.2.1)
  have v := run_within (c := c) (p := (a / 2 ^ c.places).toNat) (x := x % 2 ^ c.places) (r := (a % 2 ^ c.places, b % 2 ^ c.places)) (by simp only [Within, Int.emod_def, u, e]; omega)
  have z := Within.times (u := (4 * sign, 4 * sign)) (v := (a, b)) ⟨le_rfl, le_rfl⟩ i.2
  have l := (two_between (b := 0)).1 z.1; have r := (two_between (a := 0)).2 z.2
  rw [show ((4 * sign * x : ℤ) / 2 ^ 22 : ℝ) = (sign * x : ℤ) / 2 ^ 20 by push_cast; ring] at l r
  have p := (mul_le_mul_of_nonneg_left v.2 (by positivity)).trans t.1; have q := t.2.trans (mul_le_mul_of_nonneg_left v.1 (by positivity))
  rw [← Int.cast_le (R := ℝ)] at p q; dsimp only; generalize (2 : ℝ) ^ ((sign * x : ℤ) / 2 ^ 20 : ℝ) = y at *; rw [u]; generalize c.run _ _ = w at *; simp only [Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_natCast] at p q
  have o : (0 : ℝ) < 2 ^ bits := by positivity
  rw [abs_le, le_sub_iff_add_le, le_div_iff₀ o, sub_le_iff_le_add, div_le_iff₀ o]
  have := mul_le_mul_of_nonneg_left l o.le; have := mul_le_mul_of_nonneg_left r o.le; constructor <;> linarith

def knotsOk (lo : ℤ) : List Knot → Bool
  | [] => 147456 < lo
  | k :: more => parts (fun a b => let m c := (c + 2 * (a - k.start), c + 2 * (b - k.start)); let v := times (k.e, k.e) (times (m k.a) (m k.b))
      let l := if a ≤ -720897 then 0 else sigmoidLow (2 ^ 13) a; let h := if 147456 ≤ b then 2 ^ 30 else sigmoidHigh (2 ^ 13) (b + 1); shareSpan k.halvings v.1 l h && shareSpan k.halvings v.2 l h) 16 lo (k.start + k.width - 1) && knotsOk (k.start + k.width) more
theorem knots_near {x : ℚ} : let c := max (-720897) (min ⌊2 ^ 13 * x⌋ 147456); ∀ {l lo}, knotsOk lo l → lo ≤ c → |(((l.find? fun k => c < k.start + k.width).elim 0 fun k => k.value (c - k.start) : ℚ) : ℝ) - 1 / (1 + Real.exp (-x))| ≤ 1 / 128 := by
  intro c l; induction l with
  | nil => intro lo h _; have := of_decide_eq_true h; omega
  | cons k l ih =>
    intro lo h u; obtain ⟨h, more⟩ := Bool.and_eq_true_iff.1 h
    by_cases y : c < k.start + k.width; swap; · rw [List.find?_cons_of_neg (by simpa using y)]; exact ih more (by omega)
    obtain ⟨a, b, i, t⟩ := part_of (x := c) _ _ _ h u (by omega)
    have m (z : ℤ) : Within (z + 2 * (c - k.start)) (z + 2 * (a - k.start), z + 2 * (b - k.start)) := by unfold Within; omega
    have v := Within.times (u := (k.e, k.e)) ⟨le_rfl, le_rfl⟩ ((m k.a).times (m k.b))
    have f : (⌊2 ^ 13 * x⌋ : ℝ) ≤ 2 ^ 13 * x ∧ (2 ^ 13 * x : ℝ) < ⌊2 ^ 13 * x⌋ + 1 := by
      have a := Int.floor_le (2 ^ 13 * x); have b := Int.lt_floor_add_one (2 ^ 13 * x); rw [← Rat.cast_le (K := ℝ)] at a; rw [← Rat.cast_lt (K := ℝ)] at b; generalize ⌊2 ^ 13 * x⌋ = z at a b; push_cast at a b; exact ⟨a, b⟩
    rw [List.find?_cons_of_pos (by simpa using y), Option.elim, show (k.value (c - k.start) : ℝ) = (k.e * ((k.a + 2 * (c - k.start)) * (k.b + 2 * (c - k.start))) : ℤ) / 2 ^ k.halvings by simp [Knot.value]]
    refine share_span (l := if a ≤ -720897 then 0 else sigmoidLow (2 ^ 13) a) (h := if 147456 ≤ b then 2 ^ 30 else sigmoidHigh (2 ^ 13) (b + 1)) (by simp only [shareSpan, Bool.and_eq_true, decide_eq_true_eq, Within] at t v ⊢; omega) ?_ ?_ <;> split_ifs
    exacts [(sigmoid_range _).1, low_le (by have : (a : ℝ) ≤ ⌊2 ^ 13 * x⌋ := (by exact_mod_cast (by omega : a ≤ ⌊2 ^ 13 * x⌋)); push_cast; linarith [f.1]), (sigmoid_range _).2,
      le_high (by have : (⌊2 ^ 13 * x⌋ : ℝ) ≤ b := (by exact_mod_cast (by omega : ⌊2 ^ 13 * x⌋ ≤ b)); push_cast; linarith [f.2])]

/-- From octaves of 2 ^ 22 to nats of 2 ^ 18, rounded down. -/
def nats (x : ℤ) : ℤ := x * (if 0 ≤ x then 6931471803 else 6931471808) / (16 * 10 ^ 10)
theorem nats_le {x : ℤ} {t : ℝ} (h : x ≤ 2 ^ 22 * t) : (nats x : ℝ) / (2 ^ 18 : ℕ) ≤ Real.log 2 * t := by
  have a := Real.log_two_gt_d9; have b := Real.log_two_lt_d9
  have : nats x * (16 * 10 ^ 10) ≤ _ := Int.ediv_mul_le _ (by norm_num)
  rw [← Int.cast_le (R := ℝ)] at this
  split_ifs at this with c <;> rw [← Int.cast_le (R := ℝ)] at c <;> push_cast at * <;> nlinarith
def softSpan (v : ℤ × ℤ) (a b : ℤ) : Bool := let turn := 0 ≤ a; let l := sigmoidLow (2 ^ 18) (if turn then -b else a); let h := sigmoidHigh (2 ^ 18) (if turn then -a else b)
  decide (|l| ≤ 3 * 2 ^ 28 ∧ |h| ≤ 3 * 2 ^ 28) && stepSpan v.1 v.2 ((if turn then (a : ℚ) / 2 ^ 18 else 0) + series l (-1)) ((if turn then (b : ℚ) / 2 ^ 18 else 0) + series h 1)
theorem soft_span {v a b y} {x : ℝ} (t : softSpan v a b) (j : Within y v) (x1 : (a : ℝ) / (2 ^ 18 : ℕ) ≤ x) (x2 : x ≤ b / (2 ^ 18 : ℕ)) : |2 ^ (y / 2 ^ 22 : ℝ) - Real.log (1 + Real.exp x)| ≤ Real.log (1 + Real.exp x) / 32 + 1 / 2 ^ 16 := by
  simp only [softSpan, Bool.and_eq_true, decide_eq_true_eq] at t; obtain ⟨u, s⟩ := t; have p := Real.exp_pos x
  split_ifs at s u
  · have e : Real.log (1 + Real.exp x) = x + Real.log (1 + Real.exp (-x)) := by
      nth_rw 2 [← Real.log_exp x]; rw [← Real.log_mul p.ne' (by positivity), mul_add, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero, add_comm]
    have y1 := (series_is u.1).1 (low_le (t := -x) (by rw [Int.cast_neg, neg_div]; linarith))
    have y2 := (series_is u.2).2 (le_high (t := -x) (by rw [Int.cast_neg, neg_div]; linarith))
    refine step_span s j ?_ ?_ <;> rw [e] <;> push_cast at x1 x2 y1 y2 ⊢ <;> linarith
  · exact step_span s j (by rw [zero_add]; exact (series_is u.1).1 (low_le x1)) (by rw [zero_add]; exact (series_is u.2).2 (le_high x2))
def softOk (_ : Unit) : Bool := let v := 4 * (stepping.run 0 0 + 2 ^ 20 * (3 : ℕ)); let h := sigmoidHigh (2 ^ 18) (-nats (-(-40 * 2 ^ 22)))
  decide (|h| ≤ 3 * 2 ^ 28) && stepSpan v v 0 (series h 1) && ((List.range 32808).all fun z => cells.any fun q => start q ≤ z - 40 ∧ z - 40 < start q + 2 ^ q.2) &&
    cells.all fun q => parts (fun a b => let v := span stepping q.1 (a, b); softSpan (4 * (v.1 + 2 ^ 20 * q.2), 4 * (v.2 + 2 ^ 20 * q.2)) (nats (2 ^ 22 * start q + a * 2 ^ q.2)) (-nats (-(2 ^ 22 * start q + (b + 1) * 2 ^ q.2)))) 16 0 (2 ^ 22 - 1)
theorem soft_of (h : softOk ()) {t : ℚ} (ht : t < 2 ^ 15) : let e := Real.log (1 + 2 ^ (t : ℝ)); |2 ^ (softly t / 2 ^ 20 : ℝ) - e| ≤ e / 32 + 1 / 2 ^ 16 := by
  simp only [softOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  have up {x : ℤ} (k : 2 ^ 22 * (t : ℝ) ≤ x) : Real.log 2 * t ≤ (-nats (-x) : ℤ) / (2 ^ 18 : ℕ) := by have := nats_le (x := -x) (t := -t) (by push_cast; linarith); rw [Int.cast_neg, neg_div]; linarith
  rw [show (softly t / 2 ^ 20 : ℝ) = (4 * softly t : ℤ) / 2 ^ 22 by push_cast; ring, Real.rpow_def_of_pos two_pos t, softly, located]; split_ifs with l r
  · have l : (t : ℝ) < -40 := by exact_mod_cast l
    exact step_span h.1.1.2 ⟨le_rfl, le_rfl⟩ (by rw [Rat.cast_zero]; exact Real.log_nonneg (by linarith [Real.exp_pos (Real.log 2 * t)])) ((series_is h.1.1.1).2 (le_high (up (x := -40 * 2 ^ 22) (by push_cast; linarith))))
  · linarith
  have lo : -40 ≤ ⌊t⌋ := Int.le_floor.2 (by push_cast; linarith)
  have hi : ⌊t⌋ < 2 ^ 15 := Int.floor_lt.2 (by push_cast; linarith)
  have c := h.1.2 (⌊t⌋ + 40).toNat (List.mem_range.2 (by omega)); rw [show ((⌊t⌋ + 40).toNat : ℤ) - 40 = ⌊t⌋ by omega, List.any_eq_true, ← List.find?_isSome] at c
  obtain ⟨q, e⟩ := Option.isSome_iff_exists.1 c; have i := List.find?_some e; replace i := of_decide_eq_true i; rw [e, Option.getD_some]; dsimp only
  have w : (0 : ℚ) < 2 ^ q.2 := by positivity
  have a1 := Int.le_floor.1 i.1; have a2 := Int.floor_lt.1 i.2; push_cast at a2
  obtain ⟨a, b, j, s⟩ := part_of (x := ⌊(t - start q) * 2 ^ 22 / 2 ^ q.2⌋) _ _ _ (h.2 q (List.mem_of_find?_eq_some e)) (Int.floor_nonneg.2 (div_nonneg (by linarith) w.le))
    (Int.le_sub_one_of_lt (Int.floor_lt.2 (by rw [div_lt_iff₀ w]; push_cast; linarith)))
  have v := run_within (c := stepping) (p := q.1) (r := (a, b)) j.2
  have b1 := (le_div_iff₀ w).1 (Int.le_floor.1 j.2.1); have b2 := (div_lt_iff₀ w).1 (Int.floor_lt.1 (Int.lt_add_one_of_le j.2.2))
  exact soft_span s ⟨by have := v.1; dsimp only; omega, by have := v.2; dsimp only; omega⟩ (nats_le (by rw [← Rat.cast_le (K := ℝ)] at b1; push_cast at *; linarith)) (up (by rw [← Rat.cast_lt (K := ℝ)] at b2; push_cast at *; linarith))
theorem cell_small {u x : ℚ} (h : 0 < u) (l : 256 * u ≤ |x|) : 256 * cellWidth u x ≤ |x| := by
  have a := (le_div_iff₀ h).1 (Int.floor_le (x / u)); have b := (div_lt_iff₀ h).1 (Int.lt_floor_add_one (x / u))
  simp only [cellWidth]; generalize ⌊x / u⌋ = n at *
  generalize e : ((max n (-1 - n)).toNat.size - 9) / 4 = k
  cases k with | zero => simpa | succ k => ?_
  have := (Int.le_toNat (by omega)).1 (Nat.lt_size.1 (show 8 + 4 * (k + 1) < (max n (-1 - n)).toNat.size by omega))
  rw [pow_add, pow_mul, le_max_iff, ← Int.cast_le (R := ℚ), ← Int.cast_le (R := ℚ)] at this; push_cast at this
  rcases this with t | t <;> nlinarith [le_abs_self x, neg_abs_le x]
theorem square_near {x : ℚ} (h : x < 2 ^ 15) : ∃ y, square x = y ^ 2 ∧ |y - max x 0| ≤ |x| / 256 + 1 / 2 ^ 20 := by
  refine ⟨_, rfl, ?_⟩; have := abs_nonneg x; split_ifs with a b
  · rw [max_eq_right a.le, sub_self, abs_zero]; positivity
  · rw [max_eq_left (not_lt.1 a), abs_le]; have u := Int.floor_le (2 ^ 20 * x); have v := Int.lt_floor_add_one (2 ^ 20 * x); generalize (⌊2 ^ 20 * x⌋ : ℚ) = z at *; constructor <;> linarith
  rw [max_eq_left (not_lt.1 a)]
  linarith [centre_near (x := x) (show 0 < 2 * cellWidth (1 / 2 ^ 21) x by unfold cellWidth; positivity), cell_small (u := 1 / 2 ^ 21) (x := x) (by positivity) (by linarith [le_abs_self x])]
/-- The scores' sigmoid, the steps' logarithm of softplus in octaves up to 2 ^ 15, the powers of two, and squares up to their clamp. -/
def Follows : Prop := (∀ x : ℚ, |logistic x - 1 / (1 + Real.exp (-x))| ≤ 1 / 128) ∧ (∀ t : ℚ, t < 2 ^ 15 → let e := Real.log (1 + 2 ^ (t : ℝ)); |2 ^ (softly t / 2 ^ 20 : ℝ) - e| ≤ e / 32 + 1 / 2 ^ 16) ∧
  ((Octave decaying 18 1 ∧ Octave rising 13 1) ∧ Octave falling 14 (-1) ∧ Octave asking 12 (-1)) ∧ ∀ x < 2 ^ 15, ∃ y, square x = y ^ 2 ∧ |y - max x 0| ≤ |x| / 256 + 1 / 2 ^ 20
def curvesOk (_ : Unit) : Bool := knotsOk (-720897) knots && (softOk () && ((octaveOk decaying 18 1 && octaveOk rising 13 1) && (octaveOk falling 14 (-1) && octaveOk asking 12 (-1))))
theorem follows (h : curvesOk ()) : Follows := by
  simp only [curvesOk, Bool.and_eq_true] at h
  exact ⟨fun _ => knots_near h.1 (le_max_left ..), fun _ => soft_of h.2.1, ⟨h.2.2.1.imp octave_of octave_of, h.2.2.2.imp octave_of octave_of⟩, fun _ => square_near⟩
end KL.Says.Blend
