-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/SaysEveryKeys.lean: the weight that each key has when segments of keys are joined. -/
import KL.SaysEveryCurve
import KL.Every
import KL.IntsFillAttend
namespace KL.Says.Joined
open Finset Ints Real
section
variable (curve : ℤ → ℤ) (step : ℤ) (G : ℕ → ℤ) (n t : ℕ) (score : ℕ → ℤ) (r : ℕ)
/-- The best score among the keys up to t in the segment of key r. -/
def best : ℤ := largest (score <| n * (r / n) + ·) (min (t - n * (r / n)) (n - 1))
/-- The whole steps by which it lies under the best of all. -/
def steps : ℕ := ((largest score t - best n t score r - 1) / step).toNat
/-- The curve is read so many steps nearer, times a factor that makes up for them. -/
def weight : ℤ := let e := steps step n t score r; G e * curve (largest score t - score r - e * step)
/-- **Each key's weight follows exp from the best score of the row**, at the unit by which the factors fall: within 1 / 15 of its size, and 1 / 2000 of the best key's weight, less by the factor of its segment.
The keys without weight have, under exp, a share of what the others have that grows with the segment (a quarter for 8,192 keys and factors that halve), and for each key of the row 1 / G 0 of the best key's. -/
def IsJoined : Prop := let nat := step / log (G 0 / G 1); (64 ≤ nat ∧ IsFalling nat curve ∧ IsGeometric G) ∧ ∀ (score : ℕ → ℤ) t,
  let x r := exp (-(largest score t - score r : ℤ) / nat); let P := weight curve step G n t score
  (∀ r ≤ t, |P r / (G 0 * curve 0) - x r| ≤ x r / 15 + (G 1 / G 0) ^ steps step n t score r / 2000 + 1 / G 0) ∧
  ∑ r ∈ range (t + 1) with P r = 0, x r ≤ n * (65 / 2 ^ 22 * (G 0 / G 1)) * ∑ r ∈ range (t + 1) with P r ≠ 0, x r + (t + 1) / G 0
end
variable {n t : ℕ} {score : ℕ → ℤ} {curve : ℤ → ℤ} {step : ℤ} {G : ℕ → ℤ}
theorem le_best (pos : 0 < n) {r} (h : r ≤ t) : score r ≤ best n t score r := by
  have e := Nat.div_add_mod r n; have := Nat.mod_lt r pos
  exact (congrArg score e).symm.trans_le ((first_is (score <| n * (r / n) + ·) _).2.1 (r % n) (show _ ≤ min (t - n * (r / n)) (n - 1) by omega))
theorem steps_is (pos : 0 < n) (p : 0 < step) {r} (m : r ≤ t) : let e : ℤ := steps step n t score r
    e * step ≤ largest score t - score r ∧ largest score t - best n t score r ≤ (e + 1) * step := by
  have a := le_best (score := score) pos m; have b := (first_is score t).2.1 r m
  have := Int.ediv_mul_le (largest score t - best n t score r - 1) p.ne'; have := Int.lt_ediv_add_one_mul_self (largest score t - best n t score r - 1) p
  unfold steps; generalize (_ / step) = q at *
  rcases le_total 0 q with z | z; exacts [by simp only [Int.toNat_of_nonneg z]; omega, by rw [Int.toNat_eq_zero.2 z]; exact ⟨by simp; omega, by simp; nlinarith⟩]
theorem joined_at (pos : 0 < n) (p : 0 < step) (wide : 64 ≤ step / log (G 0 / G 1)) (g : IsGeometric G) (k : IsFalling (step / log (G 0 / G 1)) curve) : IsJoined curve step G n := by
  refine ⟨⟨wide, k, g⟩, fun score t => ?_⟩; intro x P
  have o (r) (m : r ≤ t) := steps_is (score := score) pos p m
  refine ⟨fun r m => lowered p g k.1 (o r m).1, ?_⟩
  let b r := n * (r / n) + first (score <| n * (r / n) + ·) (min (t - n * (r / n)) (n - 1))
  have hb (r) (m : r ≤ t) : b r ≤ t ∧ b r / n = r / n := by
    have := (first_is (score <| n * (r / n) + ·) (min (t - n * (r / n)) (n - 1))).1; have := Nat.mul_div_le r n
    exact ⟨by simp only [b]; omega, by simp only [b]; rw [Nat.mul_add_div pos, Nat.div_eq_of_lt (show first .. < n by omega)]; rfl⟩
  have xp (r) : 0 < x r := exp_pos _
  obtain ⟨g0, q0, q1, -⟩ := g.ratio; have x0 : (0 : ℝ) < G 0 := by linarith
  have inv : (G 0 / G 1 : ℝ) = (G 1 / G 0 : ℝ)⁻¹ := (inv_div ..).symm
  have at' (r e) : x r = _ := g.steps p e _
  have mono {u v : ℝ} (h : u ≤ v) : exp (-v / (step / log (G 0 / G 1))) ≤ exp (-u / (step / log (G 0 / G 1))) := exp_le_exp.2 (div_le_div_of_nonneg_right (neg_le_neg h) (by linarith))
  have zero : exp (-0 / (step / log (G 0 / G 1))) = 1 := by simp
  have ge (e) := (g.2 e).2; dsimp only at ge
  generalize (G 1 / G 0 : ℝ) = q at *
  have qp : 0 < q := by linarith
  have kept (r) (m : r ≤ t) : let e := steps step n t score r; G e ≠ 0 → q ^ e * (65 / 2 ^ 22) < x r → P r ≠ 0 := fun c d => mul_ne_zero c (k.ne_zero (sub_nonneg.2 (o r m).1) (by
    rw [at' r, mul_lt_mul_iff_right₀ (pow_pos qp _)] at d; rwa [Int.cast_sub _ (_ * _), Int.cast_mul, Int.cast_natCast]))
  let f r := if P r ≠ 0 then x r else 0; have fp (r) : 0 ≤ f r := by simp only [f]; split; exacts [(xp r).le, le_rfl]
  have each (r) (m : r ≤ t) : (if P r = 0 then x r else 0) ≤ 65 / 2 ^ 22 * q⁻¹ * f (b r) + 1 / G 0 := by
    have := fp (b r); split_ifs with z; swap; · positivity
    have qe := pow_pos qp (steps step n t score r)
    by_cases c : G (steps step n t score r) = 0
    · have y := ge (steps step n t score r); have w : x r ≤ q ^ steps step n t score r * 1 := by
        rw [at' r]; exact mul_le_mul_of_nonneg_left ((mono (by rw [sub_nonneg]; exact_mod_cast (o r m).1)).trans_eq zero) qe.le
      rw [c, Int.cast_zero, zero_sub, abs_neg, abs_of_pos (by positivity)] at y
      have : q ^ steps step n t score r ≤ 1 / G 0 := by rw [le_div_iff₀ x0]; linarith
      have : 0 ≤ 65 / 2 ^ 22 * q⁻¹ * f (b r) := by positivity
      linarith
    have e : steps step n t score (b r) = steps step n t score r := by simp only [steps, best, (hb r m).2]
    have u : q ^ (steps step n t score r + 1) * 1 ≤ x (b r) := by
      rw [at' (b r)]; exact mul_le_mul_of_nonneg_left (zero.symm.trans_le (mono (by rw [sub_nonpos]; exact_mod_cast (o r m).2))) (pow_pos qp _).le
    rw [pow_succ] at u
    have lt := not_lt.1 fun d => kept r m c d z
    have : (0 : ℝ) < 1 / G 0 := by positivity
    simp only [f, if_pos (kept _ (hb r m).1 (e ▸ c) (by rw [e]; nlinarith))]
    have : q ^ steps step n t score r ≤ q⁻¹ * x (b r) := by rw [le_inv_mul_iff₀ qp]; linarith
    linarith
  have all : ∑ r ∈ range (t + 1), f (b r) ≤ n * ∑ r ∈ range (t + 1), f r := by
    rw [← sum_fiberwise_of_maps_to (t := range (t + 1)) (g := b) fun r m => mem_range.2 (Nat.lt_succ_of_le (hb r (Nat.le_of_lt_succ (mem_range.1 m))).1), mul_sum]
    refine sum_le_sum fun y _ => ?_
    rw [sum_congr rfl fun r m => by rw [(mem_filter.1 m).2], sum_const, nsmul_eq_mul]; refine mul_le_mul_of_nonneg_right (Nat.cast_le.2 ?_) (fp y)
    refine (card_le_card (t := Ico (n * (y / n)) (n * (y / n) + n)) fun r m => ?_).trans_eq (by simp)
    obtain ⟨u, rfl⟩ := mem_filter.1 m; rw [(hb r (Nat.le_of_lt_succ (mem_range.1 u))).2, mem_Ico]; have := Nat.div_add_mod r n; have := Nat.mod_lt r pos; omega
  rw [sum_filter, sum_filter, inv]; refine (sum_le_sum fun r m => each r (Nat.le_of_lt_succ (mem_range.1 m))).trans ?_
  rw [sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul, mul_one_div, mul_right_comm (n : ℝ), mul_comm (_ * _ : ℝ) (_ * q⁻¹)]; push_cast
  exact add_le_add (mul_le_mul_of_nonneg_left all (by positivity)) le_rfl
def joinOk (A : Ten.Soft) (J : Ten.Join) : Bool := geometricOk J.weights && A.cells.any fun c => (Re.log (.num (J.weight 0 / J.weight 1))).ball.any fun b : ℚ × ℚ =>
  b.1 + b.2 ≤ 2 ∧ fallsOk ⌊2 ^ 32 * (b.1 - b.2)⌋₊ ⌈2 ^ 32 * (b.1 + b.2)⌉₊ c
theorem joined_of {A J} (pos : 0 < n) (h : joinOk A J) : IsJoined A.weight A.octave J.weight n := by
  simp only [joinOk, Bool.and_eq_true, Option.any_eq_true, decide_eq_true_eq] at h
  obtain ⟨g, c, e, b, u, two, h⟩ := h; have g : IsGeometric J.weight := geometric_of g
  have six : 6 ≤ c.cell := (of_decide_eq_true (Bool.and_eq_true_iff.1 h).1).1
  have o : A.octave = 2 ^ (c.cell + 1) := by simp [Ten.Soft.octave, e]
  have u := abs_le.1 (Re.ball_ok _ u); simp only [Re.val, Rat.cast_div, Rat.cast_intCast] at u
  have l := g.ratio.2.2.2; have two : (b.1 : ℝ) + b.2 ≤ 2 := by exact_mod_cast two
  rw [o, show A.weight = fun x => c.step x * c.factor x by funext x; simp [Ten.Soft.weight, Ten.Soft.step, Ten.Soft.factor, e]]
  refine joined_at pos (pow_pos two_pos _) ?_ g (falls_of l ?_ ?_ h)
  · have : (2 : ℝ) ^ 7 ≤ 2 ^ (c.cell + 1) := pow_le_pow_right₀ one_le_two (by omega)
    rw [le_div_iff₀ l]; push_cast; linarith [u.2]
  · rcases le_total (2 ^ 32 * (b.1 - b.2)) 0 with z | z; · rw [Nat.floor_of_nonpos z, Nat.cast_zero]; positivity
    have := (Rat.cast_le (K := ℝ)).2 (Nat.floor_le z); rw [Rat.cast_natCast] at this; exact this.trans (by push_cast; linarith [u.1])
  · have := (Rat.cast_le (K := ℝ)).2 (Nat.le_ceil (2 ^ 32 * (b.1 + b.2))); rw [Rat.cast_natCast] at this; exact le_trans (by push_cast; linarith [u.2]) this
/-- Segment by segment is key by key. -/
theorem by_chunks (pos : 0 < n) (f : ℕ → ℕ → ℤ) : ∑ j ∈ range (t / n + 1), ∑ r ∈ range (Every.upTo n t j + 1), f j (n * j + r) = ∑ r ∈ range (t + 1), f (r / n) r := by
  rw [sum_sigma']; refine sum_nbij' (fun x => n * x.1 + x.2) (fun r => ⟨r / n, r % n⟩) ?_ ?_ ?_ ?_ ?_
  · simp only [mem_sigma, mem_range, Every.upTo]; intro x ⟨a, b⟩
    have := (Nat.mul_le_mul_left n (Nat.le_of_lt_succ a)).trans (Nat.mul_div_le t n); omega
  · simp only [mem_sigma, mem_range, Every.upTo]; intro r m
    have := Nat.div_add_mod r n; have := Nat.mod_lt r pos; have := Nat.div_le_div_right (c := n) (Nat.le_of_lt_succ m); omega
  · simp only [mem_sigma, mem_range, Every.upTo]; intro ⟨j, r⟩ ⟨_, b⟩
    have : r < n := by dsimp only at b; omega
    simp [Nat.mul_add_div pos, Nat.div_eq_of_lt this, Nat.mod_eq_of_lt this]
  · exact fun r _ => Nat.div_add_mod r n
  · simp only [mem_sigma, mem_range, Every.upTo]; intro ⟨j, r⟩ ⟨_, b⟩
    have : r < n := by dsimp only at b; omega
    simp [Nat.mul_add_div pos, Nat.div_eq_of_lt this]
theorem joined_eq (pos : 0 < n) (A J) (v : ℕ → ℤ) : Every.joined A J n t score v = ∑ r ∈ range (t + 1), weight A.weight A.octave J.weight n t score r * v r := by
  simp only [Every.joined, Every.part, mul_sum]
  refine (by_chunks pos fun j r => J.weight (Every.drop A n t score j) * (A.weight (Every.level A n t score j - score r) * v r)).trans (sum_congr rfl fun r _ => ?_)
  rw [weight, mul_assoc, Every.level, sub_right_comm]; rfl
end KL.Says.Joined
