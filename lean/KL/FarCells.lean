-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FarCells.lean: codes name their stores' numbers, and labels in their tables name the cell. -/
import KL.FarBounds
set_option exponentiation.threshold 900
namespace KL.Far
open Finset Function Spec Nemotron Bf16 Lin
variable {P : Setting} {b c : ℕ → ℤ} {x y : States} {s late : ℤ}

theorem store_of {E : Entry} (is : E.cell = Store.reading) (c : Bits b 44 ∧ ∀ r ∈ Store.reading.rules, r.val b = 0) : ∃ level : ℕ, level ≤ 63 ∧ Store.level.val b = level ∧ |Store.reading.size.val b| ≤ 2 ^ 20 ∧ E.value b = Store.reading.size.val b * 2 ^ (4 * level - 134 : ℤ) := by
  obtain ⟨j, i, hj, hi, -⟩ := Store.cut c.1 c.2
  refine ⟨8 * j + i, by have := hj.1; have := hi.1; omega, by simp [Store.level, State.state hj, State.state hi], (abs_val _ c.1 (by decide +kernel)).trans (by decide +kernel), ?_⟩
  rw [Entry.value, Entry.scale, is, show Store.reading.rate = 1 from rfl, show Store.reading.point = 134 from rfl, show Store.reading.E1.val b = 2 ^ (32 * j) from hj.pick fun j => 2 ^ (32 * j), show Store.reading.E2.val b = 16 ^ i from hi.pick (16 ^ ·)]
  push_cast
  rw [show (16 : ℚ) = 2 ^ 4 by norm_num, ← pow_mul, ← zpow_natCast, ← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ two_ne_zero, ← zpow_add₀ two_ne_zero, Lin.val_one, mul_comm, Int.cast_one, mul_one]; congr 2; push_cast; ring
theorem store_value {E : Entry} (k : E.shape = .store) (h : E.Laid b) : ∃ level : ℕ, level ≤ 63 ∧ Store.level.val b = level ∧ |Store.reading.size.val b| ≤ 2 ^ 20 ∧ E.value b = Store.reading.size.val b * 2 ^ (4 * level - 134 : ℤ) :=
  have is : E.cell = Store.reading := by rw [Entry.cell, k]; rfl
  store_of is (by have c := h.cell; rwa [is] at c)
theorem Coded.abs_mantissa {h l p r} (c : Coded P b h l p r) : |P.code.mantissa.val b| ≤ 255 := by
  have := c.sizes; rw [c.mantissa]; exact (abs_mul_le (A := 1) (B := 255) (abs_sign ..) (by rw [abs_le]; omega)).trans_eq (by norm_num)
/-- A number of the total program. -/
theorem tied_total (t : P.total = true) (c : Coded P b x.h x.l x.p x.r) {size : ℤ} {level : ℕ} (hl : level ≤ 63) (hs : |size| ≤ 2 ^ 20) (z : prime ∣ P.code.mantissa.val b * P.code.raised.val b - 64 * size) (z' : prime ∣ Total.level.val b - level) :
    (size : ℚ) * 2 ^ (4 * level - 134 : ℤ) = x.number P * 2 ^ (-141 : ℤ) := by
  have m := c.abs_mantissa; have q := c.power; have r := c.rank; have k := c.total t
  simp only [Setting.code, t, if_true] at q r
  have hp : x.p ≤ 12 := q.1; have hr : x.r ≤ 65 := r.1
  have u : P.code.raised.val b = if x.p = 0 then 0 else 2 ^ (x.p - 1) := by rw [Setting.code, t]; exact q.weighed _
  rw [show Total.level.val b = x.r - (x.p / 4 : ℕ) from by rw [Total.level, val_sub]; exact congrArg₂ _ (State.state r) (q.pick _)] at z'
  have z' := zero_of_le z' (by omega) (by omega)
  have w : |P.code.raised.val b| ≤ 2 ^ 12 := by rw [u]; split_ifs; exacts [by simp, (abs_of_pos (two_pow_pos _)).trans_le (two_pow_le (by omega))]
  have := abs_le.1 (abs_mul_le m w); rw [abs_le] at hs
  have z := zero_of_le z (by omega) (by omega)
  rw [u, c.mantissa] at z; rw [States.number]
  split_ifs at z with p0
  · rw [show size = 0 by omega, (k.2.1 p0).1]; simp [Setting.sign, t]
  obtain ⟨p, hp⟩ := Nat.exists_eq_succ_of_ne_zero p0
  rw [hp, Nat.succ_sub_one, sub_eq_zero] at z
  rw [show P.order x.p x.r = 4 * level + p + 1 by simp only [Setting.order, t, if_true]; omega, show (size : ℚ) = (64 * size : ℤ) / 64 by push_cast; ring, ← z, zpow_sub₀ two_ne_zero, show (4 * level : ℤ) = (4 * level : ℕ) by omega, zpow_natCast]
  push_cast; ring
/-- A number of the first program, lifted. -/
theorem tied_first (t : P.total = false) (c : Coded P b x.h x.l x.p x.r) {size lift : ℤ} {level least : ℕ} (hl : level ≤ 63 ∧ least ≤ 28 ∧ |lift| ≤ 2 ^ 20) (hs : |size| ≤ 2 ^ 20)
    (z : prime ∣ P.code.mantissa.val b * P.code.raised.val b - First.lacking.val b - size) (z' : prime ∣ 4 * level + First.exponent.val b - 127 + least + lift) : let v : ℚ := size * 2 ^ (4 * level - 134 : ℤ) * 2 ^ lift
    (0 < x.r → v = x.number P * 2 ^ (-7 - least : ℤ)) ∧ |v| < 2 ^ (1 + x.r - least : ℤ) := by
  have m := c.abs_mantissa; have q := c.power; have r := c.rank; have k := c.first t; have bits := c.bits
  simp only [Setting.code, t, Bool.false_eq_true, if_false] at q r bits
  have hp : x.p ≤ 6 := q.1; have hr : x.r ≤ 27 := r.1; have sl := bits.spell 67 8 (show _ ≤ 75 by omega)
  have u : P.code.raised.val b = 2 ^ (max x.p 2 - 1) := by rw [Setting.code, t]; exact q.pick _
  rw [show First.exponent.val b = (x.p - 1 : ℕ) - x.r + spell b 67 8 from by rw [First.exponent, val_add, val_sub, val_number]; exact congrArg (· + _) (congrArg₂ _ (q.pick _) (State.state r))] at z'
  have la : First.lacking.val b = [256, -256].getD x.p 0 := q.pick _
  have := abs_le.1 hl.2.2; have z' := zero_of_le z' (by omega) (by omega)
  have := abs_le.1 (abs_mul_le m (show |P.code.raised.val b| ≤ 2 ^ 5 from u ▸ (abs_of_pos (two_pow_pos _)).trans_le (two_pow_le (by omega)))); rw [abs_le] at hs
  have z := zero_of_le z (by rw [la]; interval_cases x.p <;> simp <;> omega) (by rw [la]; interval_cases x.p <;> simp <;> omega)
  obtain ⟨slack, sk⟩ := Int.eq_ofNat_of_zero_le sl.1
  obtain ⟨n, hn, is⟩ : ∃ n : ℤ, |n| ≤ 255 ∧ size = n * 2 ^ (x.p - 1) ∧ (2 ≤ x.p → n = P.code.mantissa.val b) := by
    by_cases p2 : 2 ≤ x.p
    · exact ⟨_, m, by rw [u, la, max_eq_left p2, List.getD_eq_default _ _ p2] at z; omega, fun _ => rfl⟩
    have := c.sizes; rw [u, la, c.mantissa] at z
    refine ⟨size, ?_, by simp [show x.p - 1 = 0 by omega], by omega⟩
    rw [abs_le]; interval_cases x.p <;> simp [Setting.sign, t, k.1, k.2.1, not_lt.2 ∘ k.2.1] at z k <;> omega
  intro v
  have val : v = n * 2 ^ (x.r - slack - 7 - least : ℤ) := by
    simp only [v, is.1]; push_cast; rw [← zpow_natCast, mul_assoc, mul_assoc, ← zpow_add₀ two_ne_zero, ← zpow_add₀ two_ne_zero]; congr 2; omega
  refine ⟨fun r0 => ?_, ?_⟩
  · rw [val, is.2 (by omega), c.mantissa, States.number, show P.order x.p x.r = x.r by simp [Setting.order, t], show (x.r - slack - 7 - least : ℤ) = x.r + (-7 - least) by omega, zpow_add₀ two_ne_zero, zpow_natCast]; push_cast; ring
  · have a : |(n : ℚ)| < 2 ^ (8 : ℤ) := by norm_num; exact_mod_cast (by omega)
    rw [val, abs_mul, abs_of_pos (a := (2 : ℚ) ^ _) (by positivity)]
    exact (mul_lt_mul_of_pos_right a (by positivity)).trans_le (by rw [← zpow_add₀ two_ne_zero]; exact zpow_le_zpow_right₀ one_le_two (by omega))
theorem near_first (t : P.total = false) (hx : x.l < 16 ∧ x.r ≤ 27) (hy : y.l < 16 ∧ y.r ≤ 27) {q k : ℚ} {n : ℤ} (a : (0 < x.r → q * 2 ^ n = x.number P * 2 ^ (-7 - (14 : ℕ) : ℤ)) ∧ |q * 2 ^ n| < 2 ^ (1 + x.r - (14 : ℕ) : ℤ))
    (c : (0 < y.r → k * 2 ^ (-n) = y.number P * 2 ^ (-7 - (28 : ℕ) : ℤ)) ∧ |k * 2 ^ (-n)| < 2 ^ (1 + y.r - (28 : ℕ) : ℤ)) : near (q * k / 8 * 2 ^ 15) = near (x.number P * y.number P * 2 ^ (-44 : ℤ)) := by
  rw [show q * k / 8 * 2 ^ 15 = q * 2 ^ n * (k * 2 ^ (-n)) * 2 ^ 12 by rw [zpow_neg]; field_simp; norm_num]
  by_cases z : 0 < x.r ∧ 0 < y.r; · rw [a.1 z.1, c.1 z.2]; congr 1; norm_num; ring
  have u : P.upper x.h < 8 ∧ P.upper y.h < 8 := ⟨Nat.mod_lt _ (by omega), Nat.mod_lt _ (by omega)⟩
  rw [near_numbers, product_small (by omega) (by omega) (by simp only [Setting.order, t, Bool.false_eq_true, if_false]; omega), mul_zero, mul_zero]
  have := mul_lt_mul'' a.2 c.2 (abs_nonneg _) (abs_nonneg _)
  rw [← zpow_add₀ two_ne_zero, ← abs_mul] at this
  have := this.trans_le (zpow_le_zpow_right₀ one_le_two (show _ ≤ (-13 : ℤ) by omega))
  exact near_small (by rw [abs_mul, abs_of_pos (a := (2 : ℚ) ^ 12) (by positivity)]; norm_num at this ⊢; linarith)

/-- The row's reference. -/
def referenceOf (P : Setting) (b : ℕ → ℤ) : ℤ := if P.total then spell b 0 258 - 2 ^ 257 else spell b 0 7 - spell b 7 7
theorem digit_step (h : Bits b 258) : let q (l : ℕ) := 2048 * (spell b 0 258 - 2 ^ 257) / 16 ^ l; (∀ l < 64, q l = digitOf b l + 16 * q (l + 1)) ∧ q 64 = digitOf b 64 := by
  intro q
  have cut (k) (m : k ≤ 258) : spell b 0 258 / 2 ^ k = spell b k (258 - k) := h.floor (first := 0) (by simpa [m] using spell_add (b := b) (first := 0) k (258 - k))
  have is (l) (m : 3 ≤ l) (m' : l ≤ 64) : q l = spell b (4 * l - 11) (269 - 4 * l) - 2 ^ (268 - 4 * l) := by
    obtain ⟨k, hk⟩ : ∃ k, 4 * l = 11 + k := ⟨4 * l - 11, by omega⟩
    simp only [q]; rw [show (16 : ℤ) = 2 ^ 4 from rfl, ← pow_mul, hk, pow_add, show (2048 : ℤ) = 2 ^ 11 from rfl, Int.mul_ediv_mul_of_pos _ _ (two_pow_pos _), show 257 = (257 - k) + k by omega, pow_add, Int.sub_mul_ediv_right _ _ (two_pow_pos k).ne', cut k (by omega)]
    congr 2 <;> omega
  refine ⟨fun l m => ?_, by rw [is 64 (by omega) le_rfl]; rfl⟩
  by_cases c : 3 ≤ l
  · rw [is l c m.le, is _ (by omega) m, digitOf, if_neg (by omega), if_neg (by omega), if_pos m, show 269 - 4 * l = 4 + (269 - 4 * (l + 1)) by omega, spell_add, show 268 - 4 * l = 4 + (268 - 4 * (l + 1)) by omega, pow_add,
      show 4 * l - 11 + 4 = 4 * (l + 1) - 11 by omega]; ring
  have := spell_add (b := b) (first := 0) 1 257; have := h 0 (by omega); rw [spell_one] at *
  interval_cases l <;> simp only [q, digitOf] <;> norm_num at * <;> omega
theorem clamp_step {y g d h h' : ℤ} (ih : y = g ∨ h' ≤ y ∧ h' ≤ g ∨ y ≤ -70 ∧ g ≤ -70) (hd : -1024 ≤ d ∧ d ≤ 1039) (hh : h + 1024 ≤ 16 * h' ∧ 0 ≤ h') : let y' := d + 16 * max (-70) (min y h'); let g' := d + 16 * g
    y' = g' ∨ h ≤ y' ∧ h ≤ g' ∨ y' ≤ -81 ∧ g' ≤ -81 := by omega
theorem rung_step {o} (t : P.total = true) (T : Tame P b c s late) (h : ∀ j < 66, 2 ≤ j → ∃ x ∈ o j, x < (P.push j).labels ∧ labelOf P b c s late o j = x) (k) (hk : k ≤ 63) : let l := 64 - k
    let y := labelOf P b c s late o (l + 1) - centre l; let g := 2048 * referenceOf P b / 16 ^ l - c l; y = g ∨ utmost l ≤ y ∧ utmost l ≤ g ∨ y ≤ -70 ∧ g ≤ -70 := by
  obtain ⟨bits, st, -⟩ := T.total t; have d := digit_step bits
  simp only [referenceOf, t, if_true]
  induction k with
  | zero => left; simp only [d.2]; simp [labelOf, distanceOf, Setting.serving]
  | succ k ih =>
    obtain ⟨l, hl⟩ : ∃ l, 64 - (k + 1) = l + 1 := ⟨62 - k, by omega⟩
    have ih := ih (by omega); rw [show 64 - k = l + 1 + 1 by omega] at ih; rw [hl]
    obtain ⟨x, ox, lt, is⟩ := h (l + 1 + 1 + 1) (by omega) (by omega)
    have a1 := abs_le.1 (st (l + 1) (by omega)); have a2 := d.1 (l + 1) (by omega); have dg := digitOf_le bits (l + 1) (by omega); rw [if_pos (by omega)] at dg
    have ph : phiOf P o (l + 1 + 1 + 1) = 16 * (utmost (l + 1 + 1) - max (-70) (min (x - centre (l + 1 + 1) : ℤ) (utmost (l + 1 + 1)))) := by rw [phiOf, ox, Option.elim, if_pos lt]; rfl
    rw [is] at ih
    have := clamp_step (d := digitOf b (l + 1) - c (l + 1) + 16 * c (l + 1 + 1)) (h := utmost (l + 1)) ih (by omega) (by simp only [utmost]; split_ifs <;> omega)
    simp only [labelOf, distanceOf, Setting.serving, if_neg (show ¬l + 1 + 1 = 0 by omega), if_pos (show 2 ≤ l + 1 + 1 ∧ l + 1 + 1 < 65 by omega), if_pos (show l + 1 < 64 by omega), List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ph, a2]
    clear * - this; generalize max (-70 : ℤ) _ = m at *; omega
/-- The label of push 0 is the cell, or both are far out. -/
theorem label_cell {o} (T : Tame P b c s late) (h : ∀ j < P.pushes, 0 < j → ∃ x ∈ o j, x < (P.push j).labels ∧ labelOf P b c s late o j = x) : let y := labelOf P b c s late o 0 - P.apart * late; let cell := cellOf (referenceOf P b) s
    y = cell ∨ 176 * 256 ≤ y ∧ 176 * 256 ≤ cell ∨ y < 0 ∧ cell < 0 := by
  obtain ⟨x, ox, lt, is⟩ := h 1 (by unfold Setting.pushes; split_ifs <;> omega) one_pos
  have ph : phiOf P o 1 = (x + 127) / 128 := by rw [phiOf, ox, Option.elim, if_pos lt]; rfl
  have f := abs_le.1 T.fine
  cases t : P.total
  · left; simp [labelOf, distanceOf, Setting.serving, cellOf, referenceOf, Setting.mid, t, ph] at is ⊢; omega
  have h (j) (m : j < 66) (m' : 2 ≤ j) := h j (by simpa [Setting.pushes, t]) (by omega)
  have r := rung_step t T h 63 le_rfl
  obtain ⟨y, oy, lt', is'⟩ := h 2 (by omega) le_rfl
  have ph' : phiOf P o 2 = 16 * (utmost 1 - max (-70) (min (y - centre 1 : ℤ) (utmost 1))) := by rw [phiOf, oy, Option.elim, if_pos lt']; rfl
  have := abs_le.1 ((T.total t).2.1 0 (by omega)); rw [zero_add] at this
  simp only [Nat.reduceSub, Nat.reduceAdd, is'] at r
  have := clamp_step (d := 16 * c 1 - c 0) (h := 45136) r (by omega) (by decide)
  simp only [labelOf, distanceOf, Setting.serving, cellOf, Setting.mid, t, ph, ph', if_true, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, one_ne_zero, if_false, Nat.reduceLeDiff, false_and] at is ⊢
  clear ph ph' r h; generalize max (-70 : ℤ) _ = m at *; omega
end KL.Far
