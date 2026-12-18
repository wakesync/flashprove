-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The sum-check over E on plain values: three variables a message. -/
import Direct.BinaryLuck
import KL.BinOpen
noncomputable section
namespace Readable.Direct.Three
open KL Bin Finset Function Lines
variable {ι : Type} (s : Finset ι) (w x : ι → ℕ → E) (σ : ℕ → E)

def monomial (n : ℕ) (a b c : E) : E := a ^ (n % 3) * b ^ (n / 3 % 3) * c ^ (n / 9)
/-- The number of the monomial of entry m of a message. -/
def skip (m : ℕ) : ℕ := if m < 13 then m else m + 1
def inCube (n : ℕ) : Bool := n % 3 ≠ 0 ∧ n / 3 % 3 ≠ 0 ∧ n / 9 ≠ 0
def cubeSum (u : ℕ → E) : E := ∑ n ∈ range 27, if inCube n then u n else 0
def onSent (a b c : E) (m : ℕ) : E := (if inCube (skip m) then a * b * c else 0) - monomial (skip m) a b c
/-- The summands over n variables. -/
def summed (n : ℕ) : E := ∑ j ∈ s, ∑ i ∈ range (2 ^ n), w j i * x j i
/-- The mask on entry m of message k of K. -/
def mask (K k m : ℕ) : E := σ (27 * k + skip m) + if m = 0 ∧ k + 1 < K then cubeSum fun n => σ (27 * k + 27 + n) else 0

def Small (f : E → E → E → E) : Prop := ∃ u : ℕ → E, ∀ a b c, f a b c = ∑ n ∈ range 27, u n * monomial n a b c
theorem Small.sum {κ : Type} (t : Finset κ) {f : κ → E → E → E → E} (h : ∀ k ∈ t, Small (f k)) : Small fun a b c => ∑ k ∈ t, f k a b c := by
  choose! u hu using h
  exact ⟨fun n => ∑ k ∈ t, u k n, fun a b c => by simp only [sum_mul]; rw [sum_comm]; exact sum_congr rfl fun k m => hu k m a b c⟩
theorem Small.single {n : ℕ} (h : n < 27) (v : E) : Small fun a b c => v * monomial n a b c :=
  ⟨fun m => if m = n then v else 0, by simp [h]⟩
theorem small_product (u v : ℕ → E) (i : ℕ) : Small fun a b c => fold [a, b, c] u i * fold [a, b, c] v i := by
  let at' (t : ℕ) := t % 2 + 3 * (t / 2 % 2) + 9 * (t / 4)
  have linear (u : ℕ → E) : ∃ α : ℕ → E, ∀ a b c, fold [a, b, c] u i = ∑ t ∈ range 8, α t * monomial (at' t) a b c := by
    let g (k j h : ℕ) := u (2 * (2 * (2 * i + k) + j) + h); let d (k j) := g k j 1 - g k j 0
    refine ⟨([g 0 0 0, d 0 0, g 0 1 0 - g 0 0 0, d 0 1 - d 0 0, g 1 0 0 - g 0 0 0, d 1 0 - d 0 0, g 1 1 0 - g 1 0 0 - (g 0 1 0 - g 0 0 0),
      d 1 1 - d 1 0 - (d 0 1 - d 0 0)].getD · 0), fun a b c => ?_⟩
    simp [Lines.fold, line, sum_range_succ, monomial, at', g, d]; ring
  obtain ⟨α, h⟩ := linear u; obtain ⟨β, g⟩ := linear v
  simp only [h, g, sum_mul_sum]
  refine .sum _ fun t ht => .sum _ fun r hr => ?_
  have key : ∀ t < 8, ∀ r < 8, at' t + at' r < 27 ∧ (at' t + at' r) % 3 = at' t % 3 + at' r % 3 ∧
    (at' t + at' r) / 3 % 3 = at' t / 3 % 3 + at' r / 3 % 3 ∧ (at' t + at' r) / 9 = at' t / 9 + at' r / 9 := by decide
  obtain ⟨k, k0, k1, k2⟩ := key t (mem_range.1 ht) r (mem_range.1 hr)
  convert Small.single k (α t * β r) using 4
  simp only [monomial, k0, k1, k2]; ring
theorem small_summed (n : ℕ) : Small fun a b c => summed s (fold [a, b, c] <| w ·) (fold [a, b, c] <| x ·) n :=
  .sum _ fun _ _ => .sum _ fun _ _ => small_product ..
/-- The coefficients of the summands in the next three variables, the other n being summed. -/
def coefficient (n : ℕ) : ℕ → E := (small_summed s w x n).choose
theorem summed_fold (n a b c) : summed s (fold [a, b, c] <| w ·) (fold [a, b, c] <| x ·) n =
    ∑ m ∈ range 27, coefficient s w x n m * monomial m a b c := (small_summed s w x n).choose_spec a b c
theorem summed_line (n) : summed s w x (n + 1) = summed s (line 0 <| w ·) (line 0 <| x ·) n + summed s (line 1 <| w ·) (line 1 <| x ·) n := by
  simp [summed, pow_succ, sum_range_mul, sum_range_succ, line, sum_add_distrib]
theorem summed_cube (n) : summed s w x (n + 3) = cubeSum (coefficient s w x n) := by
  have h := summed_fold s w x n
  simp only [Lines.fold, List.foldl] at h
  simp only [summed_line, h, ← sum_add_distrib, ← mul_add]
  refine sum_congr rfl fun m _ => ?_
  have (e : ℕ) : (0 : E) ^ e + 1 ^ e = if e ≠ 0 then 1 else 0 := by cases e <;> simp [CharTwo.add_self_eq_zero]
  trans coefficient s w x n m * ((0 ^ (m % 3) + 1 ^ (m % 3)) * (0 ^ (m / 3 % 3) + 1 ^ (m / 3 % 3)) * (0 ^ (m / 9) + 1 ^ (m / 9)))
  · simp only [monomial]; ring
  · simp only [this, inCube, decide_eq_true_eq]; split_ifs <;> simp_all
theorem sum_skip (u : ℕ → E) : ∑ n ∈ range 27, u n = u 13 + ∑ m ∈ range 26, u (skip m) := by
  simp [sum_range_succ, skip]; ring

/-- What rides along after a message with the unmasked entries h. -/
def next (A : E) (h : ℕ → E) (a b c : E) : E := A * (a * b * c) + ∑ m ∈ range 26, onSent a b c m * h m
/-- **A round's equation.** -/
theorem round_eq (A e : E) (h : ℕ → E) (n a b c) : next A h a b c + e * summed s (fold [a, b, c] <| w ·) (fold [a, b, c] <| x ·) n =
    a * b * c * (A + e * summed s w x (n + 3)) + ∑ m ∈ range 26, onSent a b c m * (h m - e * coefficient s w x n (skip m)) := by
  rw [summed_fold, summed_cube, next, cubeSum, sum_skip, sum_skip, if_pos (by decide), show monomial 13 a b c = a * b * c by simp [monomial]]
  have : ∑ m ∈ range 26, onSent a b c m * (e * coefficient s w x n (skip m)) = a * b * c * e * (∑ m ∈ range 26,
      if inCube (skip m) then coefficient s w x n (skip m) else 0) - e * ∑ m ∈ range 26, coefficient s w x n (skip m) * monomial (skip m) a b c := by
    simp only [mul_sum, ← sum_sub_distrib, onSent]; exact sum_congr rfl fun m _ => by split_ifs <;> ring
  simp only [mul_sub, sum_sub_distrib, this]; ring
def after (C : E) (d : ℕ → E) (a b c : E) : E := a * b * c * C + ∑ m ∈ range 26, onSent a b c m * d m
theorem deg_after (C : E) (d : ℕ → E) : Deg 6 fun r : Fin 3 → E => after C d (r 0) (r 1) (r 2) := by
  have three : Deg 6 fun r : Fin 3 → E => r 0 * r 1 * r 2 := (((Deg.var 0).mul (.var 1)).mul (.var 2)).mono (by decide)
  have e (a b c) : ∑ m ∈ range 26, onSent a b c m * d m = ∑ m ∈ range 26, onSent a b c (m % 26) * d m :=
    sum_congr rfl fun m hm => by rw [Nat.mod_eq_of_lt (mem_range.1 hm)]
  simp only [after, e]
  refine (three.mul (.const (d := 0) _)).add (.sum (fun m => Deg.mul (d := 6) (d' := 0) ?_ (.const _)) _)
  simp only [onSent, monomial, CharTwo.sub_eq_add]
  refine .add (by split_ifs; exacts [three, .const _]) (.mono (.mul (.mul (.pow (.var 0) _) (.pow (.var 1) _)) (.pow (.var 2) _)) ?_)
  unfold skip; split_ifs <;> omega
theorem cube_after {C : E} {d : ℕ → E} (all : ∀ a b c, after C d a b c = 0) : C = 0 := by
  have cube (m) : ∑ a ∈ range 2, ∑ b ∈ range 2, ∑ c ∈ range 2, onSent a b c m * d m = 0 := by
    simp only [← sum_mul]; refine mul_eq_zero_of_left ?_ _
    have (e : ℕ) : (0 : E) ^ e + 1 ^ e = if e ≠ 0 then 1 else 0 := by cases e <;> simp [CharTwo.add_self_eq_zero]
    trans (if inCube (skip m) then 1 else 0) -
      (0 ^ (skip m % 3) + 1 ^ (skip m % 3)) * (0 ^ (skip m / 3 % 3) + 1 ^ (skip m / 3 % 3)) * (0 ^ (skip m / 9) + 1 ^ (skip m / 9))
    · simp only [onSent, monomial, sum_range_succ, sum_range_zero, Nat.cast_zero, Nat.cast_one]; split_ifs <;> ring
    · simp only [this, inCube, decide_eq_true_eq]; split_ifs <;> simp_all
  have total : ∑ a ∈ range 2, ∑ b ∈ range 2, ∑ c ∈ range 2, after C d a b c = 0 := by simp only [all, sum_const_zero]
  simp only [after, sum_add_distrib, sum_comm (t := range 26), cube] at total
  simpa [sum_range_succ] using total
attribute [local irreducible] after Bin.ext Pr up in
theorem round_catch {p : ℕ} [Big p] (gen : ℕ → (ℕ → ℕ) → List ℕ → ZMod p) (C : E) (d : ℕ → E) : Pr [1, 1, 1] (fun raw =>
    ¬ (after C d (element gen 1 (raw 0) 0) (element gen 1 (raw 1) 0) (element gen 1 (raw 2) 0) = 0 → C = 0)) ≤ up (6 / 2 ^ 127) := by
  have := runs_catch gen (deg_after C d)
  rw [Nat.cast_ofNat] at this
  exact le_trans (Pr_mono fun raw => mt fun g zero => cube_after (d := d) fun a b c => g zero ![a, b, c]) this

/-- A message and its three coins. -/
abbrev Round := (ℕ → E) × E × E × E
def Round.coins (q : Round) : List E := [q.2.1, q.2.2.1, q.2.2.2]
def point (l : List Round) : List E := l.flatMap Round.coins
def rider (K : ℕ) : ℕ → E → List Round → E
  | _, A, [] => A
  | k, A, q :: l => rider K (k + 1) (next A (fun m => q.1 m - mask σ K k m) q.2.1 q.2.2.1 q.2.2.2) l
theorem rider_eq (K) : ∀ (l : List Round) k A, rider σ K k A l = A * (point l).prod + (l.mapIdx fun j q =>
    ∑ m ∈ range 26, onSent q.2.1 q.2.2.1 q.2.2.2 m * ((point l).drop (3 * j + 3)).prod * (q.1 m - mask σ K (k + j) m)).sum
  | [], _, _ => by simp [rider, point]
  | q :: l, k, A => by
    rw [rider, rider_eq K l]
    simp only [next, point, List.flatMap_cons, Round.coins, List.cons_append, List.nil_append, List.mapIdx_cons, List.sum_cons, List.prod_cons, mul_add 3,
      List.drop_succ_cons, List.drop_zero, add_mul, sum_mul, add_assoc, add_comm 1, mul_zero, add_zero, mul_one]
    exact congrArg₂ _ (by ring) (congrArg₂ _ (sum_congr rfl fun _ _ => by ring) rfl)
theorem summed_zero (r : List E) : summed s (fold r <| w ·) (fold r <| x ·) 0 = ∑ j ∈ s,
    (∑ i ∈ range (2 ^ r.length), w j i * RulesKit.weight r i) * ∑ i ∈ range (2 ^ r.length), x j i * RulesKit.weight r i := by
  simp [summed, RulesKit.fold_sum]
theorem fold_point (q : Round) (l g) : fold (point (q :: l)) g = fold (point l) (fold q.coins g) := by
  rw [point, List.flatMap_cons]; exact List.foldl_append
/-- The honest messages, for these coins. -/
def Honest (K : ℕ) (e : E) : ℕ → (w x : ι → ℕ → E) → List Round → Prop
  | _, _, _, [] => True
  | k, w, x, q :: l => (∀ m < 26, q.1 m = e * coefficient s w x (3 * l.length) (skip m) + mask σ K k m) ∧
      Honest K e (k + 1) (fold q.coins <| w ·) (fold q.coins <| x ·) l
theorem honest_eq (K e) : ∀ (l : List Round) k A w x, Honest s σ K e k w x l → rider σ K k A l +
    e * summed s (fold (point l) <| w ·) (fold (point l) <| x ·) 0 = (point l).prod * (A + e * summed s w x (3 * l.length))
  | [], _, _, _, _, _ => by simp [rider, point, Lines.fold]
  | q :: l, k, A, w, x, h => by
    simp only [fold_point]
    rw [rider, honest_eq K e l _ _ _ _ h.2, Round.coins, round_eq, sum_eq_zero fun m hm => by rw [h.1 m (mem_range.1 hm)]; ring]
    simp only [point, List.flatMap_cons, Round.coins, List.prod_append, List.prod_cons, List.prod_nil, List.length_cons, mul_add 3]; ring
end Readable.Direct.Three
