-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/SaysEveryCurve.lean: cells under a fixed unit of exp, and the weight of a key that is read whole steps nearer. -/
import KL.SaysCurveSoft
import KL.SaysFixBall
set_option compiler.extract_closed false
namespace KL.Says
open Ints Real
/-- Run y has the arguments from y / 128 to (y + 1) / 128 of a step, which has from lo / 2^32 to hi / 2^32 nats. -/
def stepRun (lo hi N : ℕ) (top v : ℤ) (y : ℕ) : Bool := let l := if y < N then under (2 ^ 39) ((y + 1) * hi) else 0; let h := above (2 ^ 39) (min y N * lo)
  expSpan top v l h (2 ^ 31) ∧ (0 ≤ v ∧ 2 ^ 29 * v ≤ top * l) ∧ (2 ^ 15 ≤ h → top * h ≤ 2 ^ 31 * v) ∧ (l < 2 ^ 15 → top * (h - 65 * 2 ^ 8) ≤ 2 ^ 30 * v)
/-- exp at a given unit: within 1 / 16 of its size and 1 / 2048, never over twice that, at least half of it over 15 octaves, and then short of it by little more than 2^-16. -/
def IsFalling (nat : ℝ) (P : ℤ → ℤ) : Prop := IsExpAt nat P (1 / 2048) ∧ ∀ x : ℤ, 0 ≤ x → let e := exp (-x / nat)
  (0 ≤ P x ∧ (P x / P 0 : ℝ) ≤ 2 * e) ∧ (if 1 / 2 ^ 15 ≤ e then e / 2 else e - 65 / 2 ^ 22) ≤ P x / P 0
theorem falls_from {P : ℤ → ℤ} {g N l h : ℕ} {ρ : ℝ} (hg : 0 < g) (hρ : 0 < ρ) (lo : l ≤ 2 ^ 32 * ρ) (hi : 2 ^ 32 * ρ ≤ h) (p : 0 < P 0) (k : ∀ x : ℕ, stepRun l h N (P 0) (P (x + 1)) (min (x / g) N)) : IsFalling ((128 * g : ℤ) / ρ) P := by
  have p' : (0 : ℝ) < P 0 := by exact_mod_cast p
  suffices ∀ x : ℤ, 0 ≤ x → _ ∧ _ from ⟨⟨p, fun x hx => (this x hx).1⟩, fun x hx => (this x hx).2⟩
  intro x hx
  rcases hx.eq_or_lt with rfl | hx
  · rw [div_self p'.ne']; norm_num [p.le]
  obtain ⟨z, rfl⟩ : ∃ z : ℕ, x = z + 1 := ⟨(x - 1).toNat, by omega⟩
  have a := Nat.div_mul_le_self z g; have b := Nat.lt_div_mul_add (a := z) hg; have g0 : (0 : ℝ) < g := by exact_mod_cast hg
  have e : (((z : ℤ) + 1 : ℤ) : ℝ) / ((128 * g : ℤ) / ρ) = ((z + 1 : ℕ) : ℝ) / g * (ρ / 128) := by push_cast; field_simp
  obtain ⟨h1, h2, h3, h4⟩ := of_decide_eq_true (k z)
  rw [neg_div, e]; generalize hy : min (z / g) N = y at *
  have u : ((if y < N then under (2 ^ 39) ((y + 1) * h) else 0 : ℕ) : ℝ) ≤ 2 ^ 30 * exp (-(((z + 1 : ℕ) : ℝ) / g * (ρ / 128))) := by
    split_ifs with l
    · rw [show y = z / g by omega]; refine under_le ?_
      have : ((z + 1 : ℕ) : ℝ) / g ≤ (z / g + 1 : ℕ) := by rw [div_le_iff₀ g0]; exact_mod_cast (by rw [add_mul]; omega : z + 1 ≤ (z / g + 1) * g)
      rw [Nat.cast_mul, mul_div_assoc]; exact mul_le_mul this (by norm_num at hi ⊢; linarith) (by positivity) (by positivity)
    · simp only [Nat.cast_zero]; positivity
  have v : 2 ^ 30 * exp (-(((z + 1 : ℕ) : ℝ) / g * (ρ / 128))) ≤ above (2 ^ 39) (min y N * l) := le_above (by
    have : ((min y N : ℕ) : ℝ) ≤ ((z + 1 : ℕ) : ℝ) / g := by rw [le_div_iff₀ g0]; exact_mod_cast (Nat.mul_le_mul_right g (show min y N ≤ z / g by omega)).trans (by omega)
    rw [Nat.cast_mul, mul_div_assoc]; exact mul_le_mul this (by norm_num at lo ⊢; linarith) (by positivity) (by positivity))
  generalize (if y < N then under _ _ else 0) = l, above .. = h at *
  have := mul_le_mul_of_nonneg_left u p'.le; have := mul_le_mul_of_nonneg_left v p'.le
  have k : 2 ^ 29 * (P (z + 1) : ℝ) ≤ P 0 * l := by exact_mod_cast h2.2
  refine ⟨(exp_span p h1 u v).trans_eq (by norm_num), ⟨h2.1, by rw [div_le_iff₀ p']; linarith⟩, ?_⟩
  rw [le_div_iff₀ p']; split_ifs with m
  · have k : (P 0 : ℝ) * h ≤ 2 ^ 31 * P (z + 1) := by exact_mod_cast h3 (Nat.cast_le (α := ℝ).1 (by push_cast; linarith))
    linarith
  · have k : (P 0 : ℝ) * (h - 65 * 2 ^ 8) ≤ 2 ^ 30 * P (z + 1) := by exact_mod_cast h4 (Nat.cast_lt (α := ℝ).1 (by push_cast; linarith [not_le.1 m]))
    linarith
theorem IsFalling.ne_zero {nat P} (h : IsFalling nat P) {x : ℤ} (hx : 0 ≤ x) (m : 65 / 2 ^ 22 < exp (-x / nat)) : P x ≠ 0 := fun z => by
  have := (h.2 x hx).2; rw [z, Int.cast_zero, zero_div] at this; split_ifs at this <;> linarith
/-- A step is two units. -/
def fallsOk (lo hi : ℕ) (c : Cells) : Bool := let N := 64 * c.units.length; let top := c.step 0 * c.factor 0
  decide (6 ≤ c.cell ∧ 0 < top ∧ c.stepAt 0 = 0) && (List.range (N + 1)).all fun y => stepRun lo hi N top (cellAt c y) y
/-- Cells that pass fallsOk meet IsFalling. With a fixed unit the served cells would miss the bar 1 / 4096 of IsExp, eight octaves down. -/
theorem falls_of {c : Cells} {l u : ℕ} {ρ : ℝ} (hρ : 0 < ρ) (lo : l ≤ 2 ^ 32 * ρ) (hi : 2 ^ 32 * ρ ≤ u) (h : fallsOk l u c) : IsFalling ((2 ^ (c.cell + 1) : ℤ) / ρ) fun x => c.step x * c.factor x := by
  simp only [fallsOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨l, p, z⟩, r⟩ := h
  have e : 2 ^ c.cell = 2 ^ (c.cell - 6) * 64 := by rw [show 64 = 2 ^ 6 from rfl, ← pow_add, Nat.sub_add_cancel l]
  rw [show (2 : ℤ) ^ (c.cell + 1) = 128 * (2 ^ (c.cell - 6) : ℕ) by norm_cast; omega]
  refine falls_from (N := 64 * c.units.length) (Nat.two_pow_pos (c.cell - 6)) hρ lo hi p fun x => ?_
  convert r _ (Nat.lt_succ_of_le (min_le_right _ _)) using 2
  have u : c.unit (x + 1) = c.units[x / 2 ^ (c.cell - 6) / 64]? := by rw [Cells.unit, add_sub_cancel_right, Nat.div_div_eq_div_mul, ← e]; norm_cast
  simp only [Cells.step, Cells.factor, Cells.code, Cells.gap, u, cellAt, add_sub_cancel_right, show (x : ℤ) + 1 ≠ 0 by omega, if_false]
  rcases lt_or_ge (x / 2 ^ (c.cell - 6)) (64 * c.units.length) with i | i
  · rw [min_eq_left i.le, List.getElem?_eq_getElem (by omega)]; simp only [Option.elim]; congr 2; norm_cast
    rw [e, mul_assoc, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.mod_mul_right_div_self]
  · rw [min_eq_right i, List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]; simp [z]
/-- Factors that fall as their first two do, within 1 / 256 and their rounding, also where they have ended. -/
def IsGeometric (G : ℕ → ℤ) : Prop := (2 ^ 22 ≤ G 0 ∧ G 0 ≤ 4 * G 1 ∧ 4 * G 1 ≤ 3 * G 0) ∧ ∀ e, 0 ≤ G e ∧ let x : ℝ := G 0 * (G 1 / G 0) ^ e; |G e - x| ≤ x / 256 + 1 / 2
def geometricOk (l : List ℤ) : Bool := let G := (l.getD · 0); (2 ^ 22 ≤ G 0 ∧ G 0 ≤ 4 * G 1 ∧ 4 * G 1 ≤ 3 * G 0) ∧ ∀ e ≤ l.length, 0 ≤ G e ∧ let x : ℚ := G 0 * (G 1 / G 0) ^ e; |G e - x| ≤ x / 256 + 1 / 2
theorem geometric_of {l} (h : geometricOk l) : IsGeometric (l.getD · 0) := by
  obtain ⟨a, h⟩ := of_decide_eq_true h
  have k (e) (m : e ≤ l.length) : let x : ℝ := l.getD 0 0 * (l.getD 1 0 / l.getD 0 0) ^ e; |l.getD e 0 - x| ≤ x / 256 + 1 / 2 := by have := (Rat.cast_le (K := ℝ)).2 (h e m).2; push_cast at this; exact this
  refine ⟨a, fun e => ?_⟩
  rcases le_total e l.length with m | m; · exact ⟨(h e m).1, k e m⟩
  have z := k _ le_rfl; rw [List.getD_eq_default _ _ le_rfl] at z; simp only [List.getD_eq_default _ _ m]
  have a : (2 : ℝ) ^ 22 ≤ l.getD 0 0 ∧ (l.getD 0 0 : ℝ) ≤ 4 * l.getD 1 0 ∧ (4 : ℝ) * l.getD 1 0 ≤ 3 * l.getD 0 0 := by exact_mod_cast a
  generalize (l.getD 0 0 : ℝ) = x, (l.getD 1 0 : ℝ) = y at *
  have x0 : 0 < x := by linarith [a.1]
  have q : 0 ≤ y / x := div_nonneg (by linarith [a.2.1]) x0.le
  have := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one q (div_le_one_of_le₀ (by linarith [a.2.2]) x0.le) m) x0.le; have : 0 ≤ x * (y / x) ^ e := by positivity
  simp only [Int.cast_zero, zero_sub, abs_neg] at z ⊢; rw [abs_of_nonneg (by positivity)] at z ⊢; exact ⟨le_rfl, by linarith⟩
variable {P : ℤ → ℤ} {G : ℕ → ℤ} {step x : ℤ} {e : ℕ}
theorem IsGeometric.ratio (g : IsGeometric G) : (2 : ℝ) ^ 22 ≤ G 0 ∧ (1 / 4 : ℝ) ≤ G 1 / G 0 ∧ (G 1 / G 0 : ℝ) ≤ 3 / 4 ∧ 0 < log (G 0 / G 1) := by
  have a : (2 : ℝ) ^ 22 ≤ G 0 ∧ (G 0 : ℝ) ≤ 4 * G 1 ∧ (4 : ℝ) * G 1 ≤ 3 * G 0 := by exact_mod_cast g.1
  have x0 : (0 : ℝ) < G 0 := by linarith [a.1]
  exact ⟨a.1, by rw [le_div_iff₀ x0]; linarith, by rw [div_le_iff₀ x0]; linarith, log_pos (by rw [lt_div_iff₀ (by linarith)]; linarith)⟩
theorem IsGeometric.steps (g : IsGeometric G) (o : 0 < step) (e : ℕ) (x : ℝ) : exp (-x / (step / log (G 0 / G 1))) = (G 1 / G 0) ^ e * exp (-(x - e * step) / (step / log (G 0 / G 1))) := by
  have : (0 : ℝ) < step := by exact_mod_cast o
  have l := g.ratio.2.2.2; have q : (0 : ℝ) < G 1 / G 0 := by linarith [g.ratio.2.1]
  rw [← exp_log (pow_pos q e), ← exp_add, log_pow, ← inv_div (G 0 : ℝ), log_inv]; congr 1; field_simp; ring
/-- Read e steps nearer, times the factor for e. -/
theorem lowered (o : 0 < step) (g : IsGeometric G) (h : IsExpAt (step / log (G 0 / G 1)) P (1 / 2048)) (hx : e * step ≤ x) : let y := exp (-x / (step / log (G 0 / G 1)))
    |((G e * P (x - e * step) : ℤ) : ℝ) / (G 0 * P 0) - y| ≤ y / 15 + (G 1 / G 0) ^ e / 2000 + 1 / G 0 := by
  have p : (0 : ℝ) < P 0 := by exact_mod_cast h.1
  have r := g.ratio; have x0 : (0 : ℝ) < G 0 := by linarith [r.1]
  have b := h.2 (x - e * step) (by omega); have c := (g.2 e).2; rw [g.steps o e x]; push_cast at b ⊢
  have one : exp (-((x : ℝ) - e * step) / (step / log (G 0 / G 1))) ≤ 1 := exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (by rw [neg_nonpos, sub_nonneg]; exact_mod_cast hx) (div_nonneg (by exact_mod_cast o.le) r.2.2.2.le))
  have pos := exp_pos (-((x : ℝ) - e * step) / (step / log (G 0 / G 1))); have q : (0 : ℝ) ≤ (G 1 / G 0) ^ e := pow_nonneg (by linarith [r.2.1]) _
  rw [mul_div_mul_comm]
  have c : |(G e : ℝ) / G 0 - (G 1 / G 0) ^ e| ≤ (G 1 / G 0) ^ e / 256 + 1 / G 0 / 2 := by
    rw [← mul_le_mul_iff_right₀ x0, ← abs_of_pos x0, ← abs_mul, abs_of_pos x0]; rw [mul_sub, mul_div_cancel₀ _ x0.ne']; generalize (G 1 / G 0 : ℝ) ^ e = Q at *; exact c.trans_eq (by field_simp)
  have u : (0 : ℝ) < 1 / G 0 := by positivity
  generalize exp _ = E, (P (x - e * step) / P 0 : ℝ) = v, (G e / G 0 : ℝ) = a, ((G 1 / G 0) ^ e : ℝ) = Q, (1 / G 0 : ℝ) = η at *
  have v1 : |v| ≤ 17 / 16 * E + 1 / 2048 := by rw [abs_le] at b ⊢; constructor <;> linarith [b.1, b.2]
  rw [show a * v - Q * E = Q * (v - E) + (a - Q) * v by ring]
  refine (abs_add_le ..).trans ?_; rw [abs_mul, abs_mul, abs_of_nonneg q]
  have := mul_le_mul_of_nonneg_left b q; have := mul_le_mul c v1 (abs_nonneg _) (by positivity); have := mul_le_mul_of_nonneg_left one u.le; have := mul_nonneg q pos.le
  nlinarith
end KL.Says
