-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The rounds of a sum-check: partial sums over the cube, and the chain of claims. -/
import Third.Masks
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable.Direct.Thd.Sumcheck
open KL Finset Function
variable [Setting] {n a : ℕ} {d : ℕ → ℕ} {G : (ℕ → F) → F} {ρ ρ' : ℕ → F}

theorem shallow_power (e) : Shallow e fun x : F => x ^ e := ⟨.X ^ e, Polynomial.natDegree_X_pow_le _, by simp⟩
theorem shallow_smul {d} {f : F → F} (c : F) (h : Shallow d f) : Shallow d fun x => c * f x := by simpa using (Shallow.const (d := 0) c).mul h
theorem luck_shallow {d} {f : F → F} (h : Shallow d f) :
    Pr [1] (fun raw => ¬ (f (coinOf prime (raw 0 0)) = 0 → ∀ x, f x = 0)) ≤ up (degreeRisk d) :=
  let ⟨p, le, e⟩ := h; (Pr_mono fun _ => mt fun u z x => by rw [e, u (e _ ▸ z), Polynomial.eval_zero]).trans (luck_degree p le)
theorem Pr_and {E E' : Raw → Prop} {x y c} (h : Pr c (¬ E ·) ≤ up x) (h' : Pr c (¬ E' ·) ≤ up y) : Pr c (fun r => ¬ (E r ∧ E' r)) ≤ up (x + y) :=
  (Pr_mono fun _ => not_and_or.1).trans ((Pr_or _ _).trans ((add_le_add h h').trans_eq (up_add ..).symm))

theorem part_zero : part n G 0 ρ = cubeOf n G := rfl
theorem part_last (h : ∀ b, n ≤ b → ρ b = 0) : part n G n ρ = G ρ := by
  simp only [part, Nat.sub_self, pow_zero, sum_range_one]
  exact congrArg G (funext fun b => by split; rfl; simp [corner, h b (by omega)])
theorem part_congr (h : ∀ b < a, ρ b = ρ' b) : part n G a ρ = part n G a ρ' :=
  sum_congr rfl fun _ _ => congrArg G (funext fun b => if_ctx_congr .rfl (h b) fun _ => rfl)
theorem part_succ (h : a < n) : part n G a ρ = part n G (a + 1) (update ρ a 0) + part n G (a + 1) (update ρ a 1) := by
  rw [part, show n - a = n - (a + 1) + 1 by omega, pow_succ, sum_range_mul, part, part, ← sum_add_distrib]
  refine sum_congr rfl fun v _ => ?_
  rw [sum_range_succ, sum_range_one]
  have key (c : ℕ) (hc : c < 2) : (fun b => if b < a then ρ b else corner (2 * v + c) (b - a)) =
      fun b => if b < a + 1 then update ρ a c b else corner v (b - (a + 1)) := funext fun b => by
    rcases lt_trichotomy b a with l | rfl | l
    · simp [l, l.ne, l.le]
    · simp [corner, Nat.mod_eq_of_lt hc]
    · rw [if_neg (by omega), if_neg (by omega), corner, corner, show b - a = b - (a + 1) + 1 by omega, pow_succ', ← Nat.div_div_eq_div_mul,
        show (2 * v + c) / 2 = v by omega]
  rw [key 0 (by omega), key 1 (by omega), Nat.cast_zero, Nat.cast_one]
theorem shallow_part (low : Low n d G) (h : a < n) : Shallow (d a) fun x => part n G (a + 1) (update ρ a x) :=
  shallow_sum _ fun v _ => by
    convert low a h fun b => if b < a + 1 then ρ b else corner v (b - (a + 1)) using 3 with x
    funext b; by_cases e : b = a <;> simp [e]
theorem low_all (pos : ∀ a < n, 0 < d a) : Low n d fun ρ => ∏ a ∈ range n, ρ a := fun a h ρ => by
  simpa only [prod_update_of_mem (mem_range.2 h), mul_comm, pow_one] using shallow_smul _ (shallow_mono (shallow_power 1) (pos a h))
theorem cubeOf_all : cubeOf n (fun ρ => ∏ a ∈ range n, ρ a) = 1 := by
  induction n with
  | zero => simp [cubeOf]
  | succ n ih =>
    rw [cubeOf, pow_succ, sum_range_mul, ← ih]
    refine sum_congr rfl fun v _ => ?_
    have (c) (hc : c < 2) (b) : corner (2 * v + c) (b + 1) = corner v b := by
      rw [corner, pow_succ', ← Nat.div_div_eq_div_mul, show (2 * v + c) / 2 = v by omega, corner]
    simp only [sum_range_succ, sum_range_zero, prod_range_succ', this 0 (by omega), this 1 (by omega)]
    simp [corner]

/-- The claim after a rounds. -/
def upTo (d : ℕ → ℕ) (ρ : ℕ → F) (first : F) (h : ℕ → ℕ → F) : ℕ → F
  | 0 => first
  | a + 1 => upTo d ρ first h a * ρ a + ∑ i ∈ range (d a), sentAt (ρ a) i * h a i
variable {first : F} {h h' : ℕ → ℕ → F}
theorem upTo_congr : ∀ {a}, (∀ b < a, ρ b = ρ' b ∧ h b = h' b) → upTo d ρ first h a = upTo d ρ' first h' a
  | 0, _ => rfl
  | a + 1, e => by rw [upTo, upTo, upTo_congr fun b m => e b (by omega), (e a (by omega)).1, (e a (by omega)).2]
theorem claimed_eq {g : Degrees} : claimed g ρ first h = upTo g.at' ρ first h g.rounds := by
  unfold claimed; generalize g.at' = d; induction g.rounds with
  | zero => simp [upTo]
  | succ n ih =>
    rw [upTo, ← ih, prod_range_succ, sum_range_succ, add_mul, sum_mul, Ico_self, add_assoc, mul_assoc]
    simp only [prod_empty, mul_one, sum_mul]
    exact congrArg (fun x => _ + (x + _)) <| sum_congr rfl fun a m => sum_congr rfl fun i _ => by rw [prod_Ico_succ_top (mem_range.1 m)]; ring
theorem claimed_sub {g : Degrees} {first'} : claimed g ρ (first - first') (fun a i => h a i - h' a i) = claimed g ρ first h - claimed g ρ first' h' := by
  simp only [claimed, mul_sub, sub_mul, sum_sub_distrib]; ring
theorem claimed_sum {g : Degrees} {ι} (S : Finset ι) (f : ι → F) (h : ι → ℕ → ℕ → F) :
    claimed g ρ (∑ j ∈ S, f j) (fun a i => ∑ j ∈ S, h j a i) = ∑ j ∈ S, claimed g ρ (f j) (h j) := by
  simp only [claimed, sum_add_distrib, sum_mul, mul_sum, sum_comm (s := S)]
theorem claimed_mul {g : Degrees} {c} : claimed g ρ (first * c) (fun a i => h a i * c) = claimed g ρ first h * c := by
  simp only [claimed, add_mul, sum_mul, mul_right_comm _ c, ← mul_assoc]
/-- One round: if the message fits at the coin x, the claim t before it was right. -/
def Round (n : ℕ) (d : ℕ → ℕ) (G : (ℕ → F) → F) (a : ℕ) (ρ : ℕ → F) (t : F) (h : ℕ → F) (x : F) : Prop :=
  t * x + ∑ i ∈ range (d a), sentAt x i * h i = part n G (a + 1) (update ρ a x) → t = part n G a ρ
theorem luck_round (low : Low n d G) (lt : a < n) (pos : 0 < d a) (t h) :
    Pr [1] (fun raw => ¬ Round n d G a ρ t h (coinOf prime (raw 0 0))) ≤ up (degreeRisk (d a)) := by
  have one := shallow_mono (shallow_power 1) pos
  have : Shallow (d a) fun x => t * x ^ 1 + ∑ i ∈ range (d a), h i * (x ^ exponent i + -(if i = 0 then 2 else 1) * x ^ 1) +
      -1 * part n G (a + 1) (update ρ a x) := ((shallow_smul _ one).add (shallow_sum _ fun i m => shallow_smul _
    ((shallow_mono (shallow_power _) (by have := mem_range.1 m; unfold exponent; split <;> omega)).add (shallow_smul _ one)))).add
      (shallow_smul _ (shallow_part low lt))
  refine (Pr_mono fun raw => mt fun u e => ?_).trans (luck_shallow this)
  have u := u (by rw [← e]; simp only [sentAt, mul_comm (h _), pow_one, neg_mul, ← sub_eq_add_neg, one_mul, sub_self])
  have z : ∑ i ∈ range (d a), h i * ((0 : F) ^ exponent i + -(if i = 0 then 2 else 1) * 0 ^ 1) +
      ∑ i ∈ range (d a), h i * ((1 : F) ^ exponent i + -(if i = 0 then 2 else 1) * 1 ^ 1) = 0 := by
    rw [← sum_add_distrib]; refine sum_eq_zero fun i _ => ?_; unfold exponent; split <;> simp; ring
  rw [part_succ lt]; linear_combination u 0 + u 1 - z
theorem chain (all : ∀ a < n, Round n d G a ρ (upTo d ρ first h a) (h a) (ρ a)) :
    ∀ a ≤ n, upTo d ρ first h a = part n G a ρ → first = cubeOf n G
  | 0, _, e => e
  | a + 1, le, e => chain all a (by omega) (all a le (by rwa [update_eq_self]))
end Readable.Direct.Thd.Sumcheck
