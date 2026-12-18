-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/SaysReachSuperLow.lean: what Mamba's decays, weights and walk follow in the class far. After SaysCurveStep and SaysNearWalk. -/
import KL.SaysNearWalk
import KL.ReachMambaWalk
set_option compiler.extract_closed false
namespace KL.Says.Menu.Distant
open Finset Super
/-- As IsDoubling, within 1/64 and 2 ^ -bar. -/
def IsDoublingTo (bits bar : ℕ) (f : ℤ → ℤ) (reach : ℕ) : Prop := ∀ x : ℤ, x ≤ reach → |(f x / 2 ^ bits - 2 ^ (x / 2 ^ 22 : ℝ) : ℝ)| ≤ 2 ^ (x / 2 ^ 22 : ℝ) / 64 + 1 / 2 ^ bar
/-- The bars of KL.Says.Walks, on the walk of this class, whose weights count sixteenths. -/
def Walks : Prop := ∀ floor k j t, 0 ≤ floor → j ≤ t → let own := Low.walk floor k t; let level := own.depth / 16 + (k t).lift
  floor * 2 ^ 22 ≤ level ∧ (level < 30 * 2 ^ 22 → ∃ z : ℤ, |16 * z - (16 * ((k j).height + (k t).lift) - ∑ i ∈ Ioc j t, (k i).decay)| < 16 ∧
    |(Low.reads (Low.walk floor k) t j / 16 * (gaining.value level / 2 ^ 12) - 2 ^ (z / 2 ^ 22 : ℝ) : ℝ)| ≤ 2 ^ (z / 2 ^ 22 : ℝ) / 31 + 5 * 2 ^ (level / 2 ^ 22 : ℝ))
/-- **At all rows** decays are within 1/64 and 2 ^ -22, and weights within 1/64 and 2 ^ -11. -/
def Lowered : Prop := (IsDoublingTo 26 22 fading.value (6 * 2 ^ 22 - 1) ∧ IsDoublingTo 17 11 lighter.value (18 * 2 ^ 22 - 1)) ∧ Walks
/-- The eight octaves, on cells of 2 ^ g, in units of the lowest octave's start, which is 2 ^ b. -/
def belowOk (L : Lower) (g b : ℕ) : Bool := decide (twoBy (above 6051102) (-2 ^ 25) ≤ 2 ^ 25) && (List.range (2 ^ (25 - g))).all fun y =>
  let a : ℤ := 2 ^ g * y - 2 ^ 25; let v := 2 ^ (36 - b) * L.more (L.low * 2 ^ 22 + a)
  v ≤ 65 * twoBy (under 6051101) a + 2 ^ 31 ∧ 63 * twoBy (above 6051102) (a + 2 ^ g) ≤ v + 2 ^ 31
def lowOk (_ : Unit) : Bool := octaveOk decaying 13 9 && belowOk fading 17 9 && belowOk lighter 16 11
theorem below_near {L : Lower} {g k n b reach : ℕ} (h : belowOk L g b) (low : L.low = -k) (D : Doubles L.plain (-k) n b) (hr : reach + k * 2 ^ 22 < n * 2 ^ 22) (s : g ≤ 22 ∧ b ≤ 36)
    (none : ∀ a : ℤ, a / 2 ^ 22 < -k → L.plain.value a = 0) (zero : ∀ a, L.low ≤ a / 2 ^ 22 ∨ a / 2 ^ 22 < L.low - 8 → L.more a = 0) (cells : ∀ x y, x / 2 ^ g = y / 2 ^ g → L.more x = L.more y) : IsDoublingTo (b + k) (5 + k) L.value reach := fun x hx => by
  simp only [belowOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, low] at h zero
  obtain ⟨x, rfl⟩ : ∃ y, x = -k * 2 ^ 22 + y := ⟨x + k * 2 ^ 22, by ring⟩
  have p : 0 < (2 : ℝ) ^ (x / 2 ^ 22 : ℝ) := by positivity
  suffices z : |(L.value (-k * 2 ^ 22 + x) / 2 ^ b - 2 ^ (x / 2 ^ 22 : ℝ) : ℝ)| ≤ 2 ^ (x / 2 ^ 22 : ℝ) / 64 + 1 / 2 ^ 5 by
    rw [show (((-k * 2 ^ 22 + x : ℤ) : ℝ) / 2 ^ 22) = x / 2 ^ 22 - k by push_cast; ring, Real.rpow_sub two_pos, Real.rpow_natCast, pow_add, pow_add, ← div_div, ← div_div, ← sub_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ k), div_right_comm, ← add_div]
    gcongr
  rw [Lower.value]
  by_cases c : 0 ≤ x
  · rw [zero _ (.inl (by omega)), add_zero]; exact (D x c (by omega)).trans (le_add_of_nonneg_right (by positivity))
  rw [none _ (by omega), zero_add, abs_le]
  by_cases c' : x < -2 ^ 25
  · have a := ((two_between (a := 0) (x := x) (b := -2 ^ 25)).2 c'.le).trans (Nat.cast_le.2 h.1); rw [Nat.cast_pow, Nat.cast_ofNat] at a
    rw [zero _ (.inr (by omega)), Int.cast_zero, zero_div]; constructor <;> linarith
  have z := Spec.two_pow_pos g
  obtain ⟨y, hy⟩ := Int.eq_ofNat_of_zero_le (Int.ediv_nonneg (show 0 ≤ x + 2 ^ 25 by omega) z.le)
  have a := Int.mul_ediv_add_emod (x + 2 ^ 25) (2 ^ g); have a1 := Int.emod_nonneg (x + 2 ^ 25) z.ne'; have a2 := Int.emod_lt_of_pos (x + 2 ^ 25) z
  have h := h.2 y (by zify; rw [← hy, Int.ediv_lt_iff_lt_mul z, ← pow_add, Nat.sub_add_cancel (by omega)]; omega)
  rw [hy] at a
  have f : (2 : ℤ) ^ 22 = 2 ^ g * 2 ^ (22 - g) := by rw [← pow_add, Nat.add_sub_cancel' s.1]
  have e (r : ℤ) (r0 : 0 ≤ r) (r1 : r < 2 ^ g) : (-k * 2 ^ 22 + (2 ^ g * y - 2 ^ 25 + r)) / 2 ^ g = y - (k + 8) * 2 ^ (22 - g) := by
    rw [show -k * 2 ^ 22 + (2 ^ g * y - 2 ^ 25 + r) = r + 2 ^ g * (y - (k + 8) * 2 ^ (22 - g)) by linear_combination -(k + 8) * f, Int.add_mul_ediv_left _ _ z.ne', Int.ediv_eq_zero_of_lt r0 r1, zero_add]
  rw [cells _ (-k * 2 ^ 22 + x) (by have := e 0 le_rfl z; rw [add_zero] at this; rw [this, ← e _ a1 a2]; congr 2; omega), ← Int.cast_le (R := ℝ), ← Int.cast_le (R := ℝ)] at h
  have w := two_between (a := 2 ^ g * y - 2 ^ 25) (x := x) (b := 2 ^ g * y - 2 ^ 25 + 2 ^ g); have w1 := w.1 (by omega); have w2 := w.2 (by omega)
  simp only [Int.cast_mul, Int.cast_add, Int.cast_pow, Int.cast_ofNat, Int.cast_natCast, pow_sub₀ (2 : ℝ) two_ne_zero s.2] at h
  rw [div_eq_mul_inv (L.more _ : ℝ)]; constructor <;> linarith [h.1, h.2]
theorem depth_is (f k) {j t} (h : j ≤ t) : (Low.walk f k j).depth - 2 ^ 29 * (Low.walk f k j).bucket = (Low.walk f k t).depth - 2 ^ 29 * (Low.walk f k t).bucket + ∑ i ∈ Ioc j t, (k i).decay := by
  induction t, h using Nat.le_induction with
  | base => simp
  | succ t h ih => rw [sum_Ioc_succ_top h, ih]; simp only [Low.walk, Low.next]; ring
theorem light_near (h : Doubles weighing (-6) 24 11) {a : ℤ} (hi : a < 18 * 2 ^ 22) : let p := (2 : ℝ) ^ (a / 2 ^ 22 : ℝ); |lighter.value a / 2 ^ 17 - p| ≤ p / 64 + 1 ∧ p ≤ 2 ^ 18 := by
  have k := weight_near h hi
  refine ⟨?_, k.2⟩
  by_cases lo : -6 ≤ a / 2 ^ 22
  · rw [Lower.value, (lighter.more_le (S := 256) (M := 92) a).2.2 (.inl lo), add_zero]; exact k.1
  have v := Low.weight_le a; have v1 : (0 : ℝ) ≤ lighter.value a := by exact_mod_cast v.1
  have v2 : (lighter.value a : ℝ) ≤ 2 ^ 5 * 4089 := by exact_mod_cast v.2.2.2 (by omega)
  have p : 0 < (2 : ℝ) ^ (a / 2 ^ 22 : ℝ) := by positivity
  have up : (2 : ℝ) ^ (a / 2 ^ 22 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos one_le_two (div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast (by omega : a ≤ 0)) (by positivity))
  rw [abs_le]; constructor <;> linarith
theorem walks (h : Doubles weighing (-6) 24 11 ∧ Doubles gaining 0 30 12) : Walks := fun f k j t hf hj => by
  intro own level
  have l : f ≤ level / 2 ^ 22 := (Low.walk_total f k t).2.2
  refine ⟨by omega, fun hi => ?_⟩
  obtain ⟨n, hn⟩ := Int.le.dest (Low.walk_mono f k hj); have d := depth_is f k hj
  have g := h.2 level (by omega) hi; rw [zero_mul, zero_add] at g
  generalize e : (k j).height - (Low.walk f k j).depth / 16 = a
  have s : a < 18 * 2 ^ 22 ∧ (n = 0 → |2 ^ 13 * Low.reads (Low.walk f k) t j - lighter.value a| ≤ 2 ^ 17) ∧ (n = 1 → |2 ^ 21 * Low.reads (Low.walk f k) t j - lighter.value a| ≤ 2 ^ 25) ∧ (2 ≤ n → Low.reads (Low.walk f k) t j = 0) := by
    have J : (Low.prior f k j).jump f (k j) = max _ (max _ _) := rfl
    have c : (Low.walk f k j).total = Low.carried (Low.walk f k) j + lighter.value a := by rw [← e]; cases j <;> simp [Low.walk, Low.next, Low.carried]
    refine ⟨by rw [Low.walk_eq] at e; simp only [Low.next] at e; omega, ?_⟩
    clear * - c hn; simp only [Low.reads, Low.step, abs_le]; omega
  obtain ⟨v, m⟩ := light_near h.1 s.1
  refine ⟨a + level - 2 ^ 25 * n, by simp only [level, own, abs_lt]; omega, ?_⟩
  rw [show (((a + level - 2 ^ 25 * n : ℤ) : ℝ) / 2 ^ 22) = a / 2 ^ 22 - (8 * n : ℕ) + level / 2 ^ 22 by push_cast; ring, Real.rpow_add two_pos, Real.rpow_sub two_pos, Real.rpow_natCast]
  have p0 : 0 < (2 : ℝ) ^ (a / 2 ^ 22 : ℝ) := by positivity
  have q0 : 0 < (2 : ℝ) ^ (level / 2 ^ 22 : ℝ) := by positivity
  have r : |(Low.reads (Low.walk f k) t j / 16 : ℝ) - 2 ^ (a / 2 ^ 22 : ℝ) / 2 ^ (8 * n)| ≤ 2 ^ (a / 2 ^ 22 : ℝ) / 2 ^ (8 * n) / 64 + 4 := by
    simp only [abs_le] at s v ⊢; simp only [← Int.cast_le (R := ℝ)] at s; push_cast at s
    rcases n with _ | _ | n
    · constructor <;> simp <;> linarith [(s.2.1 rfl).1, (s.2.1 rfl).2, v.1, v.2]
    · constructor <;> norm_num <;> linarith [(s.2.2.1 rfl).1, (s.2.2.1 rfl).2, v.1, v.2]
    have : (2 : ℝ) ^ (a / 2 ^ 22 : ℝ) / 2 ^ (8 * (n + 1 + 1)) ≤ 2 ^ 18 / 2 ^ 16 := by gcongr; exacts [one_le_two, by omega]
    have : 0 < (2 : ℝ) ^ (a / 2 ^ 22 : ℝ) / 2 ^ (8 * (n + 1 + 1)) := by positivity
    rw [s.2.2.2 (by omega)]; constructor <;> simp only [Int.cast_zero] <;> linarith
  have p1 : 0 < (2 : ℝ) ^ (a / 2 ^ 22 : ℝ) / 2 ^ (8 * n) := by positivity
  generalize (2 : ℝ) ^ (a / 2 ^ 22 : ℝ) / 2 ^ (8 * n) = p, (2 : ℝ) ^ (level / 2 ^ 22 : ℝ) = q, (Low.reads _ t j / 16 : ℝ) = x, (gaining.value level / 2 ^ 12 : ℝ) = y at *
  have u : |y| ≤ q * (65 / 64) := by rw [abs_le] at *; constructor <;> linarith [g.1, g.2]
  rw [show x * y - p * q = (x - p) * y + p * (y - q) by ring]
  refine (abs_add_le ..).trans ?_; rw [abs_mul, abs_mul, abs_of_pos p1]
  nlinarith [mul_le_mul r u (abs_nonneg _) (by positivity), mul_le_mul_of_nonneg_left g p1.le, mul_pos p1 q0]
theorem lowered (h : lowOk ()) (y : walkOk ()) : Lowered := by
  simp only [lowOk, Bool.and_eq_true] at h
  have d : Doubles decaying (-17) 23 9 := octave_near h.1.1 (by omega) (fun x => congrArg₂ (fun a b => List.getD _ (Int.toNat a) 0 + b) (by simp only [decaying]; omega) (by simp only [decaying]; omega)) (by decide +kernel)
  refine ⟨⟨below_near (b := 9) (k := 17) h.1.2 rfl d (by omega) (by omega) (fun a l => ?_) (fun a => (fading.more_le (S := 64) (M := 23) a).2.2) fun x y e => ?_,
    below_near (b := 11) (k := 6) h.2 rfl (walk_of y).1 (by omega) (by omega) weighing_none (fun a => (lighter.more_le (S := 256) (M := 92) a).2.2) fun x y e => ?_⟩, walks (walk_of y)⟩
  · have := decaying.value_le a _ 0 (decaying.within_le a 0 1020) fun j h c => l.trans_le ((show ∀ j ≤ 23, 0 < j → -17 ≤ decaying.octaves.start j by decide +kernel) j h c)
    change decaying.value a = 0; omega
  · rw [Lower.more, Lower.more, show x / 2 ^ 22 = y / 2 ^ 22 by omega, show 22 - fading.plain.coarse = 17 from rfl, e]
  · rw [Lower.more, Lower.more, show x / 2 ^ 22 = y / 2 ^ 22 by omega, show 22 - lighter.plain.coarse = 16 from rfl, e]
attribute [irreducible] lowOk
end KL.Says.Menu.Distant
