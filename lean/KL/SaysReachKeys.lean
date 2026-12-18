-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/SaysReachKeys.lean: the weight that each key has when a row's own chunk is joined with segments of the earlier ones. After SaysEveryKeys and SaysEveryCurve. -/
import KL.SaysEveryKeys
import KL.ReachMath
set_option compiler.extract_closed false
namespace KL.Says.Reached
open Finset Ints Real
/-- Factors that fall as their first two do, within 1 / 256 and 1, also where they have ended. -/
def Falls (G : ℕ → ℤ) : Prop := (2 ^ 22 ≤ G 0 ∧ G 0 ≤ 4 * G 1 ∧ 4 * G 1 ≤ 3 * G 0) ∧ ∀ e, 0 ≤ G e ∧ let x : ℝ := G 0 * (G 1 / G 0) ^ e; |G e - x| ≤ x / 256 + 1
def fallsOk (l : List ℤ) : Bool := let G := (l.getD · 0); (2 ^ 22 ≤ G 0 ∧ G 0 ≤ 4 * G 1 ∧ 4 * G 1 ≤ 3 * G 0) ∧ ∀ e ≤ l.length, 0 ≤ G e ∧ let x : ℚ := G 0 * (G 1 / G 0) ^ e; |G e - x| ≤ x / 256 + 1
theorem falls_of {l} (h : fallsOk l) : Falls (l.getD · 0) := by
  obtain ⟨a, h⟩ := of_decide_eq_true h
  have k (e) (m : e ≤ l.length) : let x : ℝ := l.getD 0 0 * (l.getD 1 0 / l.getD 0 0) ^ e; |l.getD e 0 - x| ≤ x / 256 + 1 := by have := (Rat.cast_le (K := ℝ)).2 (h e m).2; push_cast at this; exact this
  refine ⟨a, fun e => ?_⟩
  rcases le_total e l.length with m | m; · exact ⟨(h e m).1, k e m⟩
  have z := k _ le_rfl; rw [List.getD_eq_default _ _ le_rfl] at z; simp only [List.getD_eq_default _ _ m]
  have a : (2 : ℝ) ^ 22 ≤ l.getD 0 0 ∧ (l.getD 0 0 : ℝ) ≤ 4 * l.getD 1 0 ∧ (4 : ℝ) * l.getD 1 0 ≤ 3 * l.getD 0 0 := by exact_mod_cast a
  generalize (l.getD 0 0 : ℝ) = x, (l.getD 1 0 : ℝ) = y at *
  have x0 : 0 < x := by linarith [a.1]
  have q : 0 ≤ y / x := div_nonneg (by linarith [a.2.1]) x0.le
  have := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one q (div_le_one_of_le₀ (by linarith [a.2.2]) x0.le) m) x0.le; have : 0 ≤ x * (y / x) ^ e := by positivity
  simp only [Int.cast_zero, zero_sub, abs_neg] at z ⊢; rw [abs_of_nonneg (by positivity)] at z ⊢; exact ⟨le_rfl, by linarith⟩
section
variable {P : ℤ → ℤ} {G : ℕ → ℤ} {step x : ℤ} {e : ℕ}
theorem Falls.ratio (g : Falls G) : (2 : ℝ) ^ 22 ≤ G 0 ∧ (1 / 4 : ℝ) ≤ G 1 / G 0 ∧ (G 1 / G 0 : ℝ) ≤ 3 / 4 ∧ 0 < log (G 0 / G 1) := by
  have a : (2 : ℝ) ^ 22 ≤ G 0 ∧ (G 0 : ℝ) ≤ 4 * G 1 ∧ (4 : ℝ) * G 1 ≤ 3 * G 0 := by exact_mod_cast g.1
  have x0 : (0 : ℝ) < G 0 := by linarith [a.1]
  exact ⟨a.1, by rw [le_div_iff₀ x0]; linarith, by rw [div_le_iff₀ x0]; linarith, log_pos (by rw [lt_div_iff₀ (by linarith)]; linarith)⟩
theorem Falls.steps (g : Falls G) (o : 0 < step) (e : ℕ) (x : ℝ) : exp (-x / (step / log (G 0 / G 1))) = (G 1 / G 0) ^ e * exp (-(x - e * step) / (step / log (G 0 / G 1))) := by
  have : (0 : ℝ) < step := by exact_mod_cast o
  have l := g.ratio.2.2.2; have q : (0 : ℝ) < G 1 / G 0 := by linarith [g.ratio.2.1]
  rw [← exp_log (pow_pos q e), ← exp_add, log_pow, ← inv_div (G 0 : ℝ), log_inv]; congr 1; field_simp; ring
/-- Read e steps nearer, times the factor for e. -/
theorem lowered (o : 0 < step) (g : Falls G) (h : IsExpAt (step / log (G 0 / G 1)) P (1 / 2048)) (hx : e * step ≤ x) : let y := exp (-x / (step / log (G 0 / G 1)))
    |((G e * P (x - e * step) : ℤ) : ℝ) / (G 0 * P 0) - y| ≤ y / 15 + (G 1 / G 0) ^ e / 2000 + 2 / G 0 := by
  have p : (0 : ℝ) < P 0 := by exact_mod_cast h.1
  have r := g.ratio; have x0 : (0 : ℝ) < G 0 := by linarith [r.1]
  have b := h.2 (x - e * step) (by omega); have c := (g.2 e).2; rw [g.steps o e x]; push_cast at b ⊢
  have one : exp (-((x : ℝ) - e * step) / (step / log (G 0 / G 1))) ≤ 1 := exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (by rw [neg_nonpos, sub_nonneg]; exact_mod_cast hx) (div_nonneg (by exact_mod_cast o.le) r.2.2.2.le))
  have pos := exp_pos (-((x : ℝ) - e * step) / (step / log (G 0 / G 1))); have q : (0 : ℝ) ≤ (G 1 / G 0) ^ e := pow_nonneg (by linarith [r.2.1]) _
  rw [mul_div_mul_comm]
  have c : |(G e : ℝ) / G 0 - (G 1 / G 0) ^ e| ≤ (G 1 / G 0) ^ e / 256 + 2 / G 0 / 2 := by
    rw [← mul_le_mul_iff_right₀ x0, ← abs_of_pos x0, ← abs_mul, abs_of_pos x0]; rw [mul_sub, mul_div_cancel₀ _ x0.ne']; generalize (G 1 / G 0 : ℝ) ^ e = Q at *; exact c.trans_eq (by field_simp)
  have u : (0 : ℝ) < 2 / G 0 := by positivity
  generalize exp _ = E, (P (x - e * step) / P 0 : ℝ) = v, (G e / G 0 : ℝ) = a, ((G 1 / G 0) ^ e : ℝ) = Q, (2 / G 0 : ℝ) = η at *
  have v1 : |v| ≤ 17 / 16 * E + 1 / 2048 := by rw [abs_le] at b ⊢; constructor <;> linarith [b.1, b.2]
  rw [show a * v - Q * E = Q * (v - E) + (a - Q) * v by ring]
  refine (abs_add_le ..).trans ?_; rw [abs_mul, abs_mul, abs_of_nonneg q]
  have := mul_le_mul_of_nonneg_left b q; have := mul_le_mul c v1 (abs_nonneg _) (by positivity); have := mul_le_mul_of_nonneg_left one u.le; have := mul_nonneg q pos.le
  nlinarith
end
section
variable (curve : ℤ → ℤ) (step : ℤ) (G : ℕ → ℤ) (t : ℕ) (score : ℕ → ℤ) (r : ℕ)
/-- The first key of the segment of key r, and its last from there. The row's own chunk of 8,192 is one segment, and earlier keys lie in segments of 2,048. -/
def start : ℕ := if 8192 * (t / 8192) ≤ r then 8192 * (t / 8192) else 2048 * (r / 2048)
def last : ℕ := if 8192 * (t / 8192) ≤ r then t % 8192 else 2047
def best : ℤ := largest (score <| start t r + ·) (last t r)
/-- The whole steps by which the segment's best score lies under the best of all. -/
def steps : ℕ := ((largest score t - best t score r - 1) / step).toNat
/-- The curve is read so many steps nearer, times a factor that makes up for them. -/
def weight : ℤ := let e := steps step t score r; G e * curve (largest score t - score r - e * step)
/-- **Each key's weight follows exp from the best score of the row**, as in Joined.IsJoined for segments of up to 8,192 keys, with 2 / G 0 for each key. -/
def IsJoined : Prop := let nat := step / log (G 0 / G 1); (64 ≤ nat ∧ IsFalling nat curve ∧ Falls G) ∧ ∀ (score : ℕ → ℤ) t,
  let x r := exp (-(largest score t - score r : ℤ) / nat); let P := weight curve step G t score
  (∀ r ≤ t, |P r / (G 0 * curve 0) - x r| ≤ x r / 15 + (G 1 / G 0) ^ steps step t score r / 2000 + 2 / G 0) ∧
  ∑ r ∈ range (t + 1) with P r = 0, x r ≤ 8192 * (65 / 2 ^ 22 * (G 0 / G 1)) * ∑ r ∈ range (t + 1) with P r ≠ 0, x r + (t + 1) * 2 / G 0
end
variable {t r : ℕ} {score : ℕ → ℤ} {curve : ℤ → ℤ} {step : ℤ} {G : ℕ → ℤ}
theorem inside (h : r ≤ t) : (start t r ≤ r ∧ r ≤ start t r + last t r ∧ start t r + last t r ≤ t ∧ last t r < 8192) ∧ ∀ k ≤ last t r, start t (start t r + k) = start t r ∧ last t (start t r + k) = last t r := by
  unfold start last; refine ⟨by split_ifs <;> omega, fun k m => ?_⟩; split_ifs at * <;> omega
theorem le_best (h : r ≤ t) : score r ≤ best t score r := have e := (inside h).1
  (congrArg score (Nat.add_sub_cancel' e.1)).symm.trans_le ((first_is (score <| start t r + ·) _).2.1 (r - start t r) (by omega))
theorem steps_is (p : 0 < step) (m : r ≤ t) : let e : ℤ := steps step t score r
    e * step ≤ largest score t - score r ∧ largest score t - best t score r ≤ (e + 1) * step := by
  have a := le_best (score := score) m; have b := (first_is score t).2.1 r m
  have := Int.ediv_mul_le (largest score t - best t score r - 1) p.ne'; have := Int.lt_ediv_add_one_mul_self (largest score t - best t score r - 1) p
  unfold steps; generalize (_ / step) = q at *
  rcases le_total 0 q with z | z; exacts [by simp only [Int.toNat_of_nonneg z]; omega, by rw [Int.toNat_eq_zero.2 z]; exact ⟨by simp; omega, by simp; nlinarith⟩]
theorem joined_at (p : 0 < step) (wide : 64 ≤ step / log (G 0 / G 1)) (g : Falls G) (k : IsFalling (step / log (G 0 / G 1)) curve) : IsJoined curve step G := by
  refine ⟨⟨wide, k, g⟩, fun score t => ?_⟩; intro x P
  have o (r) (m : r ≤ t) := steps_is (score := score) p m
  refine ⟨fun r m => lowered p g k.1 (o r m).1, ?_⟩
  let b r := start t r + first (score <| start t r + ·) (last t r)
  have hb (r) (m : r ≤ t) : b r ≤ t ∧ start t (b r) = start t r ∧ last t (b r) = last t r := have f := (first_is (score <| start t r + ·) (last t r)).1; ⟨(Nat.add_le_add_left f _).trans (inside m).1.2.2.1, (inside m).2 _ f⟩
  have xp (r) : 0 < x r := exp_pos _
  obtain ⟨g0, q0, q1, -⟩ := g.ratio; have x0 : (0 : ℝ) < G 0 := by linarith
  have inv : (G 0 / G 1 : ℝ) = (G 1 / G 0 : ℝ)⁻¹ := (inv_div ..).symm
  have at' (r e) : x r = _ := g.steps p e _
  have mono {u v : ℝ} (h : u ≤ v) : exp (-v / (step / log (G 0 / G 1))) ≤ exp (-u / (step / log (G 0 / G 1))) := exp_le_exp.2 (div_le_div_of_nonneg_right (neg_le_neg h) (by linarith))
  have zero : exp (-0 / (step / log (G 0 / G 1))) = 1 := by simp
  have ge (e) := (g.2 e).2; dsimp only at ge
  generalize (G 1 / G 0 : ℝ) = q at *
  have qp : 0 < q := by linarith
  have kept (r) (m : r ≤ t) : let e := steps step t score r; G e ≠ 0 → q ^ e * (65 / 2 ^ 22) < x r → P r ≠ 0 := fun c d => mul_ne_zero c (k.ne_zero (sub_nonneg.2 (o r m).1) (by
    rw [at' r, mul_lt_mul_iff_right₀ (pow_pos qp _)] at d; rwa [Int.cast_sub _ (_ * _), Int.cast_mul, Int.cast_natCast]))
  let f r := if P r ≠ 0 then x r else 0; have fp (r) : 0 ≤ f r := by simp only [f]; split; exacts [(xp r).le, le_rfl]
  have each (r) (m : r ≤ t) : (if P r = 0 then x r else 0) ≤ 65 / 2 ^ 22 * q⁻¹ * f (b r) + 2 / G 0 := by
    have := fp (b r); split_ifs with z; swap; · positivity
    have qe := pow_pos qp (steps step t score r)
    by_cases c : G (steps step t score r) = 0
    · have y := ge (steps step t score r); have w : x r ≤ q ^ steps step t score r * 1 := by
        rw [at' r]; exact mul_le_mul_of_nonneg_left ((mono (by rw [sub_nonneg]; exact_mod_cast (o r m).1)).trans_eq zero) qe.le
      rw [c, Int.cast_zero, zero_sub, abs_neg, abs_of_pos (by positivity)] at y
      have : q ^ steps step t score r ≤ 2 / G 0 := by rw [le_div_iff₀ x0]; linarith
      have : 0 ≤ 65 / 2 ^ 22 * q⁻¹ * f (b r) := by positivity
      linarith
    have e : steps step t score (b r) = steps step t score r := by simp only [steps, best, (hb r m).2]
    have u : q ^ (steps step t score r + 1) * 1 ≤ x (b r) := by
      rw [at' (b r)]; exact mul_le_mul_of_nonneg_left (zero.symm.trans_le (mono (by rw [sub_nonpos]; exact_mod_cast (o r m).2))) (pow_pos qp _).le
    rw [pow_succ] at u
    have lt := not_lt.1 fun d => kept r m c d z
    have : (0 : ℝ) < 2 / G 0 := by positivity
    simp only [f, if_pos (kept _ (hb r m).1 (e ▸ c) (by rw [e]; nlinarith))]
    have : q ^ steps step t score r ≤ q⁻¹ * x (b r) := by rw [le_inv_mul_iff₀ qp]; linarith
    linarith
  have all : ∑ r ∈ range (t + 1), f (b r) ≤ (8192 : ℕ) * ∑ r ∈ range (t + 1), f r := by
    rw [← sum_fiberwise_of_maps_to (t := range (t + 1)) (g := b) fun r m => mem_range.2 (Nat.lt_succ_of_le (hb r (Nat.le_of_lt_succ (mem_range.1 m))).1), mul_sum]
    refine sum_le_sum fun y _ => ?_
    rw [sum_congr rfl fun r m => by rw [(mem_filter.1 m).2], sum_const, nsmul_eq_mul]; refine mul_le_mul_of_nonneg_right (Nat.cast_le.2 ?_) (fp y)
    refine (card_le_card (t := Ico (start t y) (start t y + 8192)) fun r m => ?_).trans_eq (by simp)
    obtain ⟨u, rfl⟩ := mem_filter.1 m; have v := Nat.le_of_lt_succ (mem_range.1 u); rw [(hb r v).2.1, mem_Ico]; have := (inside v).1; omega
  rw [sum_filter, sum_filter, inv]; refine (sum_le_sum fun r m => each r (Nat.le_of_lt_succ (mem_range.1 m))).trans ?_
  rw [sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul, ← mul_div_assoc, mul_right_comm (8192 : ℝ), mul_comm (_ * _ : ℝ) (_ * q⁻¹)]; push_cast at all ⊢
  exact add_le_add (mul_le_mul_of_nonneg_left all (by positivity)) le_rfl
/-- Segment by segment is key by key. -/
theorem joined_eq (C : Reach.Fall) (v : ℕ → ℤ) : C.joined true t score v = ∑ r ∈ range (t + 1), weight C.weight C.step C.join.weight t score r * v r := by
  have z := Reach.segs_keys (far := true) (t := t) fun r => weight C.weight C.step C.join.weight t score r * v r
  have top : Reach.top true t score = largest score t := by simp [Reach.top, Reach.since]
  simp only [Reach.since, if_true, zero_add, Nat.sub_zero] at z
  rw [← z, Reach.Fall.joined, top]
  refine Reach.segs_congr fun o l m => ?_
  rw [Reach.Fall.share, Reach.Fall.part, mul_sum]
  refine sum_congr rfl fun r k => ?_
  have : start t (o + r) = o ∧ last t (o + r) = l := by
    have := mem_range.1 k; unfold start last; rcases m with ⟨rfl, rfl⟩ | ⟨σ, u, rfl, rfl⟩ <;> (try simp only [Reach.halves, if_true] at u) <;> split_ifs <;> omega
  simp only [weight, steps, best, this, Reach.Fall.level, Reach.Fall.drop, mul_assoc, sub_right_comm _ (score _)]
end KL.Says.Reached
