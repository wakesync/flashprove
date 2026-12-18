-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/MemberBf16Kit.lean: numbers as limbs, and advice for norms. -/
import KL.StrictBlank
import KL.Bf16Nearest
import KL.SpecOnceFill
set_option exponentiation.threshold 900
namespace KL.Bf16
open Finset Function Spec Nemotron
open Whole (counted)
variable {x : ℚ} {N : ℕ → Layer} {w : Tensors} {V : World} {e : Env} {i : ℕ} {key : String}
def Bit (x : ℚ) : Prop := x = 0 ∨ x = 1
/-- The pieces of a norm's width and epsilon. -/
def Normed (n : ℕ) (x : List ℕ → ℚ) : Prop := (∀ l, 0 ≤ x l ∧ Grid 64 (x l)) ∧ ∑ j ∈ range 4, x [0, j] ∈ Set.Icc (1 : ℚ) n ∧ ∑ j ∈ range 4, x [1, j] ∈ Set.Icc (1 / 2 ^ 64 : ℚ) (n - 1 + 1 / 2 ^ 64)
theorem limbed_one (m : ℤ) {s : ℕ} (h : s < 256) : Spec.limbed (fun j => if j = s / 64 then m * 2 ^ (s % 64) else 0) = m * 2 ^ s := by
  rw [Spec.limbed, sum_eq_single_of_mem (s / 64) (mem_range.2 (by omega)) fun k _ n => by simp [n], if_pos rfl, mul_left_comm, ← pow_add, Nat.div_add_mod]
theorem word_of : ∀ (s : ℕ) (m : ℤ), s ≤ 253 → |m| ≤ 255 → ∃ n < 2 ^ 16, Spec.limbed (limbOf n) = m * 2 ^ s := fun s => by
  have top (s : ℕ) (m : ℤ) (hs : s ≤ 253) (l : |m| ≤ 255) (big : s = 0 ∨ 128 ≤ |m|) : ∃ n < 2 ^ 16, Spec.limbed (limbOf n) = m * 2 ^ s := by
    rw [Int.abs_eq_natAbs] at l big
    obtain ⟨n, hn⟩ : ∃ n : ℕ, n = (if m < 0 then 2 ^ 15 else 0) + 128 * s + m.natAbs := ⟨_, rfl⟩
    have sh : n / 128 % 256 - 1 = s := by split_ifs at hn <;> omega
    have mm : (-1 : ℤ) ^ (n / 2 ^ 15) * ((n : ℤ) % 2 ^ 15 - 128 * s) = m := by
      split_ifs at hn; exacts [by rw [show n / 2 ^ 15 = 1 by omega]; omega, by rw [show n / 2 ^ 15 = 0 by omega]; omega]
    exact ⟨n, by split_ifs at hn <;> omega, by rw [← limbed_one m (s := s) (by omega)]; congr 1; funext j; simp only [limbOf, sh, mm]⟩
  induction s with
  | zero => exact fun m a b => top 0 m a b (.inl rfl)
  | succ s ih => intro m a b; by_cases c : 128 ≤ |m|; exacts [top _ m a b (.inr c), by rw [pow_succ' (2 : ℤ), ← mul_assoc]; exact ih _ (by omega) (by rw [abs_mul, abs_two]; omega)]
theorem Finite.word (h : Finite x) : ∃ n < 2 ^ 16, x = Spec.limbed (limbOf n) / 2 ^ 133 := by
  obtain ⟨m, z, a, b, c, rfl⟩ := h; obtain ⟨s, rfl⟩ := Int.le.dest b; obtain ⟨n, l, k⟩ := word_of s m (by omega) a
  exact ⟨n, l, by rw [k, zpow_add₀ two_ne_zero, zpow_natCast, zpow_neg]; push_cast; ring⟩
/-- A set with numbers under 2 ^ 128 has finite ones alone. -/
theorem _root_.KL.Spec.Among.Holds.finite {q : Among} (h : q.Holds w) (he : Ok e) (r : -2 ^ 128 < q.least ∧ q.most < 2 ^ 128) : Finite (numbers w q.layer q.key (vals e q.ixs)) := by
  have a := h.range he; obtain ⟨n, l, -, b⟩ := h e he
  obtain ⟨s, hs⟩ : ∃ s, s = n / 128 % 256 - 1 := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m : ℤ, m = (-1) ^ (n / 2 ^ 15) * ((n : ℤ) % 2 ^ 15 - 128 * s) := ⟨_, rfl⟩
  have f : (Spec.limbed fun k => w q.layer q.key (vals e q.ixs ++ [k])) = m * 2 ^ s := by
    rw [← limbed_one m (by omega)]; exact sum_congr rfl fun j k => by dsimp only; rw [b j (mem_range.1 k), hm, hs]; rfl
  have sg : m = (n : ℤ) % 2 ^ 15 - 128 * s ∨ m = -((n : ℤ) % 2 ^ 15 - 128 * s) := by rcases neg_one_pow_eq_or ℤ (n / 2 ^ 15) with k | k <;> rw [k] at hm <;> omega
  dsimp only at a; rw [f] at a
  refine ⟨m, -133 + s, by rw [abs_le]; omega, by omega, ?_, by rw [numbers_eq, f, zpow_add₀ two_ne_zero, zpow_natCast, zpow_neg]; push_cast; ring⟩
  by_contra c; obtain rfl : s = 254 := by omega
  have a1 := a.1; have a2 := a.2.1; clear a f hm; omega
open Classical in
noncomputable def wordFor (x : ℚ) : ℕ := if h : Finite x ∧ x ≠ 0 then h.1.word.choose else 0
theorem wordFor_is (x) : wordFor x < 2 ^ 16 ∧ (Finite x → x = Spec.limbed (limbOf (wordFor x)) / 2 ^ 133) := by
  unfold wordFor; split; next h => exact h.1.word.choose_spec.imp_right fun k _ => k
  next h => exact ⟨by norm_num, fun f => by rw [not_not.1 (not_and.1 h f)]; simp [Spec.limbed, limbOf]⟩
noncomputable def limbs (x : List ℕ → ℚ) (l : List ℕ) : ℤ := limbOf (wordFor (x l.dropLast)) (l.getLastD 0)
theorem limbs_small (x l) : 2 * |limbs x l| < prime := lt_trans (mul_lt_mul_of_pos_left (abs_limbOf (wordFor_is _).1 _) two_pos) (by norm_num [prime_val])
theorem limbs_zero : limbs 0 = 0 := funext fun l => by simp [limbs, wordFor, limbOf]
theorem numbers_limbs {y} (k : w i key = limbs y) (f : ∀ l, Finite (y l)) : numbers w i key = y := funext fun l => by rw [(wordFor_is _).2 (f l)]; simp [numbers_eq, k, limbs]
theorem whole {y : ℤ} {u} (hu : u ≤ 133) {n : ℤ} (k : (y : ℚ) / 2 ^ 133 = n / 2 ^ u) : y = 2 ^ (133 - u) * n := by
  rw [show (2 : ℚ) ^ 133 = 2 ^ (133 - u) * 2 ^ u by rw [← pow_add, Nat.sub_add_cancel hu], ← div_div, div_left_inj' (by positivity), div_eq_iff (by positivity), mul_comm] at k; exact_mod_cast k
theorem holds_limbs {y ixs u} {lo hi : ℤ} (k : w i key = limbs y) (f : ∀ l, Finite (y l)) (hu : u ≤ 133) (r : ∀ e, Ok e → let x := y (vals e ixs); (lo ≤ x ∧ x ≤ hi) ∧ Grid u x) : Among.Holds ⟨i, key, ixs, lo, hi, u⟩ w := fun e he => by
  obtain ⟨⟨a, b⟩, n, c⟩ := r e he; obtain ⟨l, v⟩ := wordFor_is (y (vals e ixs)); replace v := v (f _)
  refine ⟨_, l, decide_eq_true ?_, fun j _ => by simp [k, limbs]⟩
  generalize Spec.limbed _ = z at v; rw [v] at a b c; rw [le_div_iff₀ (by positivity)] at a; rw [div_le_iff₀ (by positivity)] at b
  exact ⟨by exact_mod_cast a, by exact_mod_cast b, by rw [whole hu c]; simp⟩
theorem Finite.grid (h : Finite x) : Grid 133 x := let ⟨_, _, k⟩ := h.word; ⟨_, k⟩
theorem holds_any {y ixs} (k : w i key = limbs y) (f : ∀ l, Finite (y l)) : Among.Holds { layer := i, key, ixs } w :=
  holds_limbs k f le_rfl fun e _ => ⟨by have := abs_le.1 (f (vals e ixs)).abs; norm_num [largest] at *; constructor <;> linarith, (f _).grid⟩
theorem holds_bit {y ixs} (k : w i key = limbs y) (f : ∀ l, Finite (y l)) (b : ∀ e, Bit (y (vals e ixs))) : Among.Holds ⟨i, key, ixs, 0, 1, 0⟩ w :=
  holds_limbs k f (by simp) fun e _ => by rcases b e with h | h <;> simp only [h]; exacts [⟨by simp, 0, by simp⟩, ⟨by simp, 1, by simp⟩]
theorem Normed.holds {n y} (h : Normed n y) (k : w i key = limbs y) (f : ∀ l, Finite (y l)) : Among.Holds ⟨i, key, each [number, piece], 0, n, 64⟩ w := holds_limbs k f (by simp) fun e he => by
  refine ⟨⟨by simpa using (h.1 _).1, ?_⟩, (h.1 _).2⟩
  have le := single_le_sum (f := fun j => y [e number, j]) (fun j _ => (h.1 _).1) (mem_range.2 (Nat.lt_succ_of_le (he piece)))
  have : e number ≤ 1 := he number; have a := h.2.1.2; have b := h.2.2.2
  simp only [vals_each, List.map, Int.cast_natCast, piece_top] at *; interval_cases e number <;> linarith [show (1 : ℚ) / 2 ^ 64 ≤ 1 by norm_num]
theorem counted_is {ixs u} (hu : u ≤ 133) {n : ℤ} (k : numbers V.weights i key (vals e ixs) = n / 2 ^ u) : (counted i key ixs u).val V e ≡ n [ZMOD prime] := by
  refine .trans (b := ((prime + 1) / 2) ^ 133 * 2 ^ u * Spec.limbed fun k => V.weights i key (vals e ixs ++ [k])) ?_ ?_
  · simp only [counted, Ex.val_upTo, Spec.limbed, mul_sum, Ex.val_mul, Ex.val_num, Ex.val_leaf, vals_append]
    exact Int.ModEq.sum fun k _ => ((Int.mod_modEq ..).mul_right _).trans (by rw [pow_add, ← mul_assoc, mul_comm (_ ^ 133 * _), mul_comm (_ ^ 133), ← mul_assoc]; rfl)
  · rw [numbers_eq] at k; rw [whole hu k, mul_assoc, ← mul_assoc (2 ^ _), ← pow_add, Nat.add_sub_cancel' hu, ← mul_assoc]
    simpa using (show ((prime + 1) / 2) ^ 133 * 2 ^ 133 ≡ 1 [ZMOD prime] by decide +kernel).mul_right n
theorem counted_zero {ixs u} (hu : u ≤ 133) (k : numbers V.weights i key (vals e ixs) = 0) : prime ∣ (counted i key ixs u).val V e := Int.modEq_zero_iff_dvd.1 (counted_is hu (n := 0) (by simpa using k))
theorem counted_if {ixs} {p} [Decidable p] (k : numbers V.weights i key (vals e ixs) = if p then 1 else 0) : (counted i key ixs 0).val V e ≡ if p then 1 else 0 [ZMOD prime] := counted_is (by simp) (by simpa using k)
/-- The sum of four pieces. -/
theorem pieces_is {ixs u l} (hu : u ≤ 133) (g : ∀ l, Grid u (numbers V.weights i key l)) (v : ∀ j, vals (update e piece j) ixs = l ++ [j]) {n : ℤ} (k : ∑ j ∈ range 4, numbers V.weights i key (l ++ [j]) = n / 2 ^ u) :
    (Ex.sum piece (counted i key ixs u)).val V e ≡ n [ZMOD prime] := by
  rw [sum_congr rfl fun j _ => (g _).floor.symm, ← sum_div, div_left_inj' (by positivity), ← Int.cast_sum, Int.cast_inj] at k
  exact k ▸ Int.ModEq.sum fun j _ => counted_is hu (by rw [v]; exact (g _).floor.symm)
theorem Grid.four {u} {y : ℕ → ℚ} (g : ∀ j, Grid u (y j)) : Grid u (∑ j ∈ range 4, y j) := ⟨∑ j ∈ range 4, ⌊y j * 2 ^ u⌋, by rw [Int.cast_sum, sum_div]; exact sum_congr rfl fun j _ => (g j).floor.symm⟩
theorem fill_mod (key vs n) (F : Env → ℤ) (hv : ∀ e e', (∀ v ∈ vs, e v = e' v) → F e = F e') (h : ∀ e, Ok e → 0 ≤ F e ∧ F e < 128 ^ n) :
    Fills (KeyedAt i [key]) fun W => ∀ a : Ex, (∀ e, Ok e → a.val W e ≡ F e [ZMOD prime]) → (room ⟨.cell, i, key⟩ vs n a).Hold W :=
  (fill_limbs key vs n F hv h).imp fun _ p _ q e he => ⟨List.forall_mem_singleton.2 (by rw [Ex.val_sub, p.2 e he]; exact (q e he).symm.dvd), nofun, List.forall_mem_singleton.2 (p.1 _)⟩
theorem lt_limbs (x : ℕ) : (x : ℤ) < 128 ^ ((x.size + 6) / 7) := by
  have := (Nat.lt_size_self x).trans_le (Nat.pow_le_pow_right two_pos (show _ ≤ 7 * ((x.size + 6) / 7) by omega)); rw [pow_mul] at this; exact_mod_cast this
theorem Normed.sums {n y} (h : Normed n y) : ∃ t : ℕ → ℤ, (∀ k, ∑ j ∈ range 4, y [k, j] = t k / 2 ^ 64) ∧ (2 ^ 64 ≤ t 0 ∧ t 0 ≤ n * 2 ^ 64) ∧ 1 ≤ t 1 ∧ t 1 ≤ (n - 1) * 2 ^ 64 + 1 := by
  choose t ht using fun k => Grid.four fun j => (h.1 [k, j]).2
  obtain ⟨-, ⟨a, b⟩, c, d⟩ := h; rw [ht] at a b c d
  refine ⟨t, ht, ⟨?_, ?_⟩, ?_, ?_⟩ <;> rw [← Int.cast_le (R := ℚ)] <;> push_cast <;> linarith
theorem fill_norm {X : Whole} {y} : Fills (KeyedAt i [key ++ "/limbs0", key ++ "/limbs1"]) fun V => Normed X.Z.width y → numbers V.weights i key = y → (X.normOnce i key).Hold V := by
  by_cases g : Normed X.Z.width y; swap; · exact .none fun _ h => absurd h g
  obtain ⟨t, ht, t1, t2⟩ := g.sums
  obtain ⟨most, hm⟩ : ∃ most : ℕ, most = (X.Z.width - 1) * 2 ^ 64 := ⟨_, rfl⟩
  have big := lt_limbs most
  let F (e : Env) : ℤ := t (e number) - (2 ^ 64 * (if e number = 0 then 1 else 0) + if e number = 1 then 1 else 0)
  have r (e) (he : Ok e) : 0 ≤ F e ∧ F e ≤ most := by
    have : e number ≤ 1 := he number
    rcases (by omega : e number = 0 ∨ e number = 1) with h | h <;> simp only [F, h] <;> norm_num <;> omega
  have same (e e' : Env) (h : ∀ v ∈ [X.B.card, number], e v = e' v) : F e = F e' := by simp only [F, h number (by simp)]
  refine ((fill_mod (i := i) (key ++ "/limbs0") [X.B.card, number] ((most.size + 6) / 7) F same fun e he => by have := r e he; omega).appendAt
    (fill_mod (key ++ "/limbs1") [X.B.card, number] ((most.size + 6) / 7) (fun e => most - F e) (fun e e' h => by rw [same e e' h]) fun e he => by have := r e he; omega) (by simp)).imp fun V ⟨a, b⟩ _ hw => ?_
  subst hw
  have v (e) : (Ex.sum piece (counted i key (each [number, piece]) 64) - (Ex.num (2 ^ 64) * Ends.Model.is number 0 + Ends.Model.is number 1)).val V e ≡ F e [ZMOD prime] := by
    simp only [Ex.val_sub, Ex.val_add, Ex.val_mul, Ex.val_num, Ex.val_tie, val_var, val_num, F]
    exact (pieces_is (l := [e number]) (by simp) (g.1 · |>.2) (by simp) (ht _)).sub_right _
  unfold Whole.normOnce; dsimp only; rw [← hm]
  exact .all (List.forall_mem_cons.2 ⟨a _ fun e _ => v e, List.forall_mem_singleton.2 (b _ fun e _ => by rw [Ex.val_sub, Ex.val_num]; exact (v e).sub_left _)⟩)
theorem odd_sum (n d : ℕ) : ∑ j ∈ range n, (2 * (j : ℤ) + 1) * (if j < d then 1 else 0) = (∑ j ∈ range n, (if j < d then (1 : ℤ) else 0)) ^ 2 ∧ ∑ j ∈ range n, (if j < d then (1 : ℤ) else 0) = (min n d : ℕ) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, sum_range_succ, ih.1, ih.2]; split
                 · rw [min_eq_left (by omega), min_eq_left (by omega)]; push_cast; constructor <;> ring
                 · rw [min_eq_right (by omega), min_eq_right (by omega)]; simp
end KL.Bf16
