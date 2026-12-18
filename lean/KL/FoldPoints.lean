-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FoldPoints.lean: x generates K's units, and the points of all leaves differ. -/
import KL.FoldCode
namespace KL.Fold
open HashCore
/-- Cantor's basis. -/
structure Basis (be : ℕ → Bf) : Prop where
  zero : be 0 = 1
  succ : ∀ i < 31, be (i + 1) * be (i + 1) + be (i + 1) = be i
open Hz.Fields (val mulB val_mulB val_one)

/-- a^n on numbers, by squarings, for n < 2^s. -/
def powN (a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | s + 1, n => if n % 2 = 1 then mulB (mulB (powN a s (n / 2)) (powN a s (n / 2))) a else mulB (powN a s (n / 2)) (powN a s (n / 2))
theorem val_powN (a : ℕ) : ∀ s n, n < 2 ^ s → val (powN a s n) = val a ^ n
  | 0, n, h => by
    obtain rfl : n = 0 := by simpa using h
    simpa [powN] using val_one
  | s + 1, n, h => by
    have ih := val_powN a s (n / 2) (by rw [pow_succ] at h; omega)
    have e : n = n / 2 + n / 2 + n % 2 := by omega
    conv_rhs => rw [e]
    rcases Nat.mod_two_eq_zero_or_one n with hz | ho
    · rw [powN, if_neg (by omega), val_mulB, ih, hz, add_zero, pow_add]
    · rw [powN, if_pos ho, val_mulB, val_mulB, ih, ho, pow_add, pow_add, pow_one]
theorem toB_pow (a : Bf) (n : ℕ) : Bf.toB (a ^ n) = Bf.toB a ^ n := map_pow Bf.toBHom a n
theorem toB_T : Bf.toB T = val 2 := rfl
theorem T_pow_eq {m c : ℕ} (hm : m < 2 ^ 64) (h : powN 2 64 m = c) : Bf.toB (T ^ m) = val c := by
  rw [toB_pow, toB_T, ← h, val_powN 2 64 m hm]
theorem T_pow_ne {m : ℕ} (hm : m < 2 ^ 64) (h : powN 2 64 m ≠ 1 ∧ powN 2 64 m < 2 ^ 64) : T ^ m ≠ 1 := fun e => by
  have h1 := T_pow_eq hm rfl
  have h2 : Bf.toB (Bf.ofNat (powN 2 64 m)) = val (powN 2 64 m) := by
    unfold Bf.toB Bf.ofNat
    rw [show (powN 2 64 m).toUInt64.toNat = powN 2 64 m from Nat.mod_eq_of_lt h.2]
  have h3 := Bf.toB_injective (h1.trans h2.symm)
  rw [e] at h3
  have h4 : (1 : Bf).v.toNat = (Bf.ofNat (powN 2 64 m)).v.toNat := by rw [← h3]
  have h5 : (Bf.ofNat (powN 2 64 m)).v.toNat = powN 2 64 m := Nat.mod_eq_of_lt h.2
  exact h.1 (h5.symm.trans h4.symm)
theorem T_ne_zero : T ≠ 0 := by decide
theorem pow_card (x : Bf) : x ^ 2 ^ 64 = x := Bf.toB_injective (by rw [toB_pow]; exact Hz.Fields.card_pow _)
theorem T_pow_card : T ^ (2 ^ 64 - 1) = 1 := by
  have h := pow_card T
  rw [show (2 : ℕ) ^ 64 = (2 ^ 64 - 1) + 1 by norm_num, pow_succ] at h
  exact mul_right_cancel₀ T_ne_zero (h.trans (one_mul T).symm)

def primes7 : List ℕ := [3, 5, 17, 257, 641, 65537, 6700417]
theorem primes7_ok : ∀ p ∈ primes7, powN 2 64 ((2 ^ 64 - 1) / p) ≠ 1 ∧ powN 2 64 ((2 ^ 64 - 1) / p) < 2 ^ 64 := by decide +kernel
theorem mem_primes7 {p : ℕ} (hp : p.Prime) (h : p ∣ 2 ^ 64 - 1) : p ∈ primes7 := by
  rw [show (2 : ℕ) ^ 64 - 1 = 3 * 5 * 17 * 257 * 641 * 65537 * 6700417 by norm_num] at h
  simp only [hp.dvd_mul] at h
  have k : ∀ q : ℕ, q.Prime → p ∣ q → p = q := fun q hq hd => (Nat.prime_dvd_prime_iff_eq hp hq).1 hd
  simp only [primes7, List.mem_cons, List.not_mem_nil, or_false]
  rcases h with (((((h | h) | h) | h) | h) | h) | h
  · exact Or.inl (k _ (by norm_num) h)
  · exact Or.inr (Or.inl (k _ (by norm_num) h))
  · exact Or.inr (Or.inr (Or.inl (k _ (by norm_num) h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (k _ (by norm_num) h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (k _ (by norm_num) h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (k _ (by norm_num) h))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (k _ (by norm_num) h))))))
theorem orderOf_T : orderOf T = 2 ^ 64 - 1 := by
  refine orderOf_eq_of_pow_and_pow_div_prime (by norm_num) T_pow_card fun p hp hd => ?_
  exact T_pow_ne (lt_of_le_of_lt (Nat.div_le_self _ _) (by norm_num)) (primes7_ok p (mem_primes7 hp hd))
theorem primitive : ∀ i, 0 < i → i < 2 ^ 64 - 1 → T ^ i ≠ 1 := fun i h0 hi e => by
  have := orderOf_dvd_of_pow_eq_one e
  rw [orderOf_T] at this
  exact absurd (Nat.le_of_dvd h0 this) (by omega)
open Finset

/-- y² + y. -/
def sq (y : Bf) : Bf := y * y + y
theorem dbl (y : Bf) : y + y = 0 := CharTwo.add_self_eq_zero y
theorem sq_add (a b : Bf) : sq (a + b) = sq a + sq b := by unfold sq; linear_combination (a * b) * Bf.two_eq_zero
theorem sq_zero : sq 0 = 0 := by simp [sq]
theorem sq_one : sq 1 = 0 := by simp [sq, dbl]
theorem sqn_add (n : ℕ) : ∀ a b, sq^[n] (a + b) = sq^[n] a + sq^[n] b := by
  induction n with
  | zero => intros; rfl
  | succ n ih => intro a b; rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, sq_add, ih]
theorem sqn_zero (n : ℕ) : sq^[n] 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, sq_zero, ih]
/-- sq, 2^k times, is y^(2^(2^k)) + y. -/
theorem sq_two_pow (k : ℕ) : ∀ y : Bf, sq^[2 ^ k] y = y ^ 2 ^ 2 ^ k + y := by
  induction k with
  | zero => intro y; simp [sq, pow_two]
  | succ k ih =>
    intro y
    rw [pow_succ, mul_two, Function.iterate_add_apply, ih y, ih, add_pow_char_pow, ← pow_mul, ← pow_add]
    linear_combination (y ^ 2 ^ 2 ^ k) * Bf.two_eq_zero

variable {be : ℕ → Bf}
theorem Basis.step (h : Basis be) {i : ℕ} (hi : i < 31) : sq (be (i + 1)) = be i := h.succ i hi
theorem Basis.down (h : Basis be) : ∀ j i, i + j < 32 → sq^[j] (be (i + j)) = be i
  | 0, _, _ => rfl
  | j + 1, i, hi => by rw [Function.iterate_succ_apply, ← add_assoc, h.step (by omega), h.down j i (by omega)]
theorem Basis.top (h : Basis be) {i : ℕ} (hi : i < 32) : sq^[i] (be i) = 1 := by
  have := h.down i 0 (by omega)
  rwa [zero_add, h.zero] at this
theorem Basis.gone (h : Basis be) {i n : ℕ} (hn : n < 32) (hi : i < n) : sq^[n] (be i) = 0 := by
  rw [show n = (n - i - 1) + 1 + i by omega, Function.iterate_add_apply, h.top (by omega), Function.iterate_succ_apply, sq_one, sqn_zero]
theorem sqn_sum (n : ℕ) {ι : Type*} (s : Finset ι) (f : ι → Bf) : sq^[n] (∑ b ∈ s, f b) = ∑ b ∈ s, sq^[n] (f b) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using sqn_zero n
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, sqn_add, ih]
/-- The basis is independent. -/
theorem Basis.indep (h : Basis be) (P : ℕ → Prop) [DecidablePred P] (e : (∑ b ∈ range 32, if P b then be b else 0) = 0) : ∀ b < 32, ¬ P b := by
  classical
  by_contra hc
  push Not at hc
  obtain ⟨b0, hb0, hP0⟩ := hc
  set s := (range 32).filter P with hs
  have hne : s.Nonempty := ⟨b0, by simp [hs, hb0, hP0]⟩
  obtain ⟨m, hm, hmax⟩ := s.exists_max_image id hne
  have hm' : m < 32 ∧ P m := by simpa [hs] using hm
  have e2 : sq^[m] (∑ b ∈ range 32, if P b then be b else 0) = 1 := by
    rw [sqn_sum, sum_eq_single m]
    · rw [if_pos hm'.2, h.top hm'.1]
    · intro b hb hbm
      by_cases hp : P b
      · have : b ≤ m := hmax b (by simp [hs, hp, mem_range.1 hb])
        rw [if_pos hp, h.gone hm'.1 (lt_of_le_of_ne this hbm)]
      · rw [if_neg hp, sqn_zero]
    · intro hn; exact absurd (mem_range.2 hm'.1) hn
  rw [e, sqn_zero] at e2
  exact absurd e2.symm one_ne_zero
theorem cp_eq (be : ℕ → Bf) (x : ℕ) : cp be x = ∑ b ∈ range 32, if (b = 31 ∨ x.testBit b) then be b else 0 := by
  rw [sum_range_succ, if_pos (Or.inl rfl), cp, add_comm]
  congr 1
  exact sum_congr rfl fun b hb => by simp only [show b ≠ 31 by have := mem_range.1 hb; omega, false_or]
theorem Basis.cp_ne (h : Basis be) (x : ℕ) : cp be x ≠ 0 := fun e =>
  h.indep (fun b => b = 31 ∨ x.testBit b) (by rw [← cp_eq, e]) 31 (by norm_num) (Or.inl rfl)
theorem Basis.cp_inj (h : Basis be) {x y : ℕ} (hx : x < 2 ^ 31) (hy : y < 2 ^ 31) (e : cp be x = cp be y) : x = y := by
  classical
  have k := h.indep (fun b => b ≠ 31 ∧ x.testBit b ≠ y.testBit b) (by
    have : cp be x + cp be y = 0 := by rw [e, dbl]
    rw [cp_eq, cp_eq, ← sum_add_distrib] at this
    refine (sum_congr rfl fun b _ => ?_).trans this
    by_cases hb : b = 31
    · simp [hb, dbl]
    · cases hx1 : x.testBit b <;> cases hy1 : y.testBit b <;> simp [hb, dbl])
  refine Nat.eq_of_testBit_eq fun b => ?_
  by_cases hb : b < 31
  · by_contra hc
    exact k b (by omega) ⟨by omega, hc⟩
  · rw [Nat.testBit_lt_two_pow (hx.trans_le (Nat.pow_le_pow_right two_pos (by omega))),
      Nat.testBit_lt_two_pow (hy.trans_le (Nat.pow_le_pow_right two_pos (by omega)))]
/-- cp x lies in the subfield of 2^32. -/
theorem Basis.be_sub (h : Basis be) {i : ℕ} (hi : i < 32) : be i ^ 2 ^ 32 = be i := by
  have e : sq^[32] (be i) = 0 := by
    rw [show 32 = (31 - i) + 1 + i by omega, Function.iterate_add_apply, h.top hi, Function.iterate_succ_apply, sq_one, sqn_zero]
  have e2 := sq_two_pow 5 (be i)
  rw [show (2 : ℕ) ^ 5 = 32 by norm_num, e] at e2
  linear_combination -e2 - (be i) * Bf.two_eq_zero
theorem Basis.cp_sub (h : Basis be) (x : ℕ) : cp be x ^ 2 ^ 32 = cp be x := by
  rw [cp_eq, sum_pow_char_pow]
  refine sum_congr rfl fun b hb => ?_
  split
  · exact h.be_sub (mem_range.1 hb)
  · exact zero_pow (by norm_num)
theorem Basis.cp_unit (h : Basis be) (x : ℕ) : cp be x ^ (2 ^ 32 - 1) = 1 := by
  have e := h.cp_sub x
  rw [show (2 : ℕ) ^ 32 = (2 ^ 32 - 1) + 1 by norm_num, pow_succ] at e
  exact mul_right_cancel₀ (h.cp_ne x) (e.trans (one_mul _).symm)
theorem pts_aux (h : Basis be) {x y i d : ℕ} (hx : x < 2 ^ 31) (hy : y < 2 ^ 31) (hd : d < 16) (e : T ^ (i + d) * cp be x = T ^ i * cp be y) : x = y ∧ d = 0 := by
  have e1 : T ^ d * cp be x = cp be y := by
    rw [pow_add, mul_assoc] at e
    exact mul_left_cancel₀ (pow_ne_zero _ T_ne_zero) e
  have hd0 : d = 0 := by
    by_contra hc
    have e2 := congrArg (fun z => z ^ (2 ^ 32 - 1)) e1
    simp only [mul_pow, h.cp_unit, mul_one, ← pow_mul] at e2
    exact primitive _ (Nat.mul_pos (by omega) (by norm_num)) (by omega) e2
  subst hd0
  rw [pow_zero, one_mul] at e1
  exact ⟨h.cp_inj hx hy e1, rfl⟩
theorem basis : Basis HashPts.be := ⟨rfl, by decide +kernel⟩
theorem points_apart : ∀ be, Basis be → ∀ x < 2 ^ 31, ∀ y < 2 ^ 31, ∀ i < 16, ∀ j < 16, T ^ i * cp be x = T ^ j * cp be y → x = y ∧ i = j := fun be h x hx y hy i hi j hj e => by
  rcases le_total i j with hij | hij
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
    obtain ⟨h1, h2⟩ := pts_aux h hy hx (d := d) (by omega) e.symm
    exact ⟨h1.symm, by omega⟩
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
    obtain ⟨h1, h2⟩ := pts_aux h hx hy (d := d) (by omega) e
    exact ⟨h1, by omega⟩
theorem pt_inj {a b i j : ℕ} (ha : a < 2 ^ 31) (hb : b < 2 ^ 31) (hi : i < 16) (hj : j < 16) (e : pt a i = pt b j) : a = b ∧ i = j := points_apart _ basis a ha b hb i hi j hj e
theorem pt_ne (a j : ℕ) : pt a j ≠ 0 := mul_ne_zero (pow_ne_zero _ T_ne_zero) (basis.cp_ne a)
end KL.Fold
