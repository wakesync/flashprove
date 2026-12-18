-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The carry-less product, from integer products of every fourth bit (ThirdParty/Half.lean, which names the sources of masks and split). A number is read as the polynomial of its bits. Cf. BoringSSL and BearSSL (Copyright (c) 2019, Google Inc.; Copyright (c) 2016 Thomas Pornin; ISC, MIT) for a part. -/
import FV.ThirdParty.Half
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.IntervalCases
open Polynomial Finset
namespace FV.Carryless

/-- The xor of a << i over the set bits i < n of b. -/
def carryless (a b : ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => carryless a b i ^^^ if b.testBit i then a <<< i else 0

noncomputable def poly (R : Type) [Semiring R] (n : ℕ) : R[X] := ∑ i ∈ range n, monomial i (if n.testBit i then 1 else 0)
local notation "P" => poly (ZMod 2)

theorem coeff_poly {R : Type} [Semiring R] (n i : ℕ) : (poly R n).coeff i = if n.testBit i then 1 else 0 := by
  simp only [poly, finset_sum_coeff, coeff_monomial, sum_ite_eq', mem_range]
  by_cases h : i < n
  · rw [if_pos h]
  · simp [h, Nat.testBit_lt_two_pow ((not_lt.1 h).trans_lt Nat.lt_two_pow_self)]

theorem poly_inj {a b : ℕ} (h : P a = P b) : a = b := Nat.eq_of_testBit_eq fun i => by
  have := congrArg (coeff · i) h
  simp only [coeff_poly] at this
  revert this; cases a.testBit i <;> cases b.testBit i <;> decide
theorem poly_xor (a b : ℕ) : P (a ^^^ b) = P a + P b := by
  ext i; simp only [coeff_add, coeff_poly, Nat.testBit_xor]; cases a.testBit i <;> cases b.testBit i <;> decide
theorem poly_shift (a k : ℕ) : P (a <<< k) = P a * X ^ k := by
  ext i; by_cases h : k ≤ i <;> simp [coeff_mul_X_pow', coeff_poly, h]
theorem poly_zero : P 0 = 0 := by simp [poly]

theorem poly_carryless (a b n : ℕ) : P (carryless a b n) = P a * P (b % 2 ^ n) := by
  have bits : P (b % 2 ^ n) = ∑ i ∈ range n, monomial i (if b.testBit i then 1 else 0) := by
    ext i; by_cases h : i < n <;> simp [coeff_poly, coeff_monomial, h]
  rw [bits]; clear bits
  induction n with
  | zero => simp [carryless, poly_zero]
  | succ n ih => rw [carryless, poly_xor, ih, sum_range_succ, mul_add]; split <;> simp [poly_shift, poly_zero, X_pow_eq_monomial]

theorem eval_two (Q : ℕ[X]) : Q.eval 2 = 2 * Q.divX.eval 2 + Q.coeff 0 := by
  conv_lhs => rw [← X_mul_divX_add Q]
  rw [eval_add, eval_mul, eval_X, eval_C]
theorem eval_poly (n : ℕ) : (poly ℕ n).eval 2 = n := by
  induction n using Nat.strong_induction_on with | _ n ih => ?_
  obtain rfl | pos := n.eq_zero_or_pos
  · simp [poly]
  have : (poly ℕ n).divX = poly ℕ (n / 2) := by ext i; simp only [coeff_divX, coeff_poly, Nat.testBit_succ]
  rw [eval_two, this, ih _ (by omega), coeff_poly]; simp only [Nat.testBit_zero, decide_eq_true_eq]; split <;> omega

/-- Coefficients under 16 at every fourth place carry nothing into the next such place. -/
theorem no_carry (p : ℕ) : ∀ (Q : ℕ[X]) (c : ℕ), (∀ k, Q.coeff k < 16) → (∀ k, Q.coeff k ≠ 0 → k % 4 = p % 4) → c < 2 ^ (p % 4) →
    (c + Q.eval 2).testBit p = decide (Q.coeff p % 2 = 1) := by
  induction p with
  | zero => intro Q c _ _ hc; rw [Nat.testBit_zero, eval_two, decide_eq_decide]; simp only [Nat.zero_mod] at hc; omega
  | succ p ih =>
    intro Q c small sparse hc
    rw [Nat.testBit_succ, eval_two, show (c + (2 * Q.divX.eval 2 + Q.coeff 0)) / 2 = (c + Q.coeff 0) / 2 + Q.divX.eval 2 by omega, ← coeff_divX]
    refine ih _ _ (fun k => by rw [coeff_divX]; exact small _) (fun k h => by have := sparse (k + 1) (by rwa [coeff_divX] at h); omega) ?_
    have := small 0; have := sparse 0
    obtain h | h | h | h : p % 4 = 0 ∨ p % 4 = 1 ∨ p % 4 = 2 ∨ p % 4 = 3 := by omega
    all_goals rw [Nat.add_mod, h] at hc; rw [h]; norm_num at hc; omega

/-- m has the bits under n that are i modulo 4. -/
def Mask (n i m : ℕ) : Prop := m < 2 ^ n ∧ ∀ p < n, m.testBit p = decide (p % 4 = i)
instance (n i m) : Decidable (Mask n i m) := by unfold Mask; infer_instance
theorem Mask.bit {n i m} (h : Mask n i m) (p : ℕ) : m.testBit p = decide (p < n ∧ p % 4 = i) := by
  by_cases c : p < n
  · simp [h.2 p c, c]
  · simp [c, Nat.testBit_lt_two_pow (h.1.trans_le (Nat.pow_le_pow_right two_pos (not_lt.1 c)))]

theorem holes (a b : ℕ) {i j x y z : ℕ} (hx : Mask 32 i x) (hy : Mask 32 j y) (hz : Mask 64 ((i + j) % 4) z) :
    P ((a &&& x) * (b &&& y) % 2 ^ 64 &&& z) = P (a &&& x) * P (b &&& y) := by
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = poly ℕ (a &&& x) * poly ℕ (b &&& y) := ⟨_, rfl⟩
  have term (s t) : (poly ℕ (a &&& x)).coeff s * (poly ℕ (b &&& y)).coeff t ≤ if (s < 32 ∧ s % 4 = i) ∧ t < 32 ∧ t % 4 = j then 1 else 0 := by
    simp only [coeff_poly, Nat.testBit_and, hx.bit, hy.bit, Bool.and_eq_true, decide_eq_true_eq]; split_ifs <;> first | omega | tauto
  have sparse (k) (h : Q.coeff k ≠ 0) : k < 64 ∧ k % 4 = (i + j) % 4 := by
    rw [hQ, coeff_mul] at h
    obtain ⟨⟨s, t⟩, m, h⟩ := exists_ne_zero_of_sum_ne_zero h
    have := mem_antidiagonal.1 m; have := term s t; dsimp only at *; split at this <;> omega
  have few (n) : ∑ s ∈ range n, (if s < 32 ∧ s % 4 = i then 1 else 0) ≤ (min n 32 + 3 - i) / 4 := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ]; split <;> omega
  have small (k) : Q.coeff k < 16 := by
    rw [hQ, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    exact ((sum_le_sum fun s _ => (term s _).trans (by split_ifs <;> omega)).trans (few _)).trans_lt (by omega)
  ext p
  have cast : (P (a &&& x) * P (b &&& y)).coeff p = (Q.coeff p : ℕ) := by simp only [hQ, coeff_mul, coeff_poly]; push_cast; rfl
  have value : (a &&& x) * (b &&& y) = 0 + Q.eval 2 := by rw [hQ, eval_mul, eval_poly, eval_poly, zero_add]
  rw [cast, coeff_poly, Nat.testBit_and, Nat.testBit_mod_two_pow, hz.bit, value]
  by_cases h : p < 64 ∧ p % 4 = (i + j) % 4
  · rw [no_carry p Q 0 small (fun k n => (sparse k n).2.trans h.2.symm) (Nat.two_pow_pos _), ← ZMod.natCast_mod]
    rcases Nat.mod_two_eq_zero_or_one (Q.coeff p) with e | e <;> simp only [e, h] <;> decide
  · rw [not_not.1 (mt (sparse p) h), decide_eq_false h]; simp

theorem poly_half (a b : ℕ) : P (half a b) = P (a % 2 ^ 32) * P (b % 2 ^ 32) := by
  have short : ∀ i < 4, Mask 32 i (0x11111111 <<< i) := by decide +kernel
  have long : ∀ i < 4, Mask 64 i (0x1111111111111111 <<< i) := by decide +kernel
  unfold half
  generalize 0x11111111 = m, 0x1111111111111111 = M at *
  have one (i j r) (h : i < 4 ∧ j < 4 ∧ (i + j) % 4 = r) :
      P ((a &&& m <<< i) * (b &&& m <<< j) % 2 ^ 64 &&& M <<< r) = P (a &&& m <<< i) * P (b &&& m <<< j) :=
    holes a b (short i h.1) (short j h.2.1) (by rw [h.2.2]; exact long r (by omega))
  have parts (n) : P (n % 2 ^ 32) = P (n &&& m <<< 0 ^^^ n &&& m <<< 1 ^^^ n &&& m <<< 2 ^^^ n &&& m <<< 3) := by
    refine congrArg _ (Nat.eq_of_testBit_eq fun p => ?_)
    simp (disch := decide) only [Nat.testBit_mod_two_pow, Nat.testBit_xor, Nat.testBit_and, fun i h => (short i h).bit]
    obtain h | h | h | h : p % 4 = 0 ∨ p % 4 = 1 ∨ p % 4 = 2 ∨ p % 4 = 3 := by omega
    all_goals simp [h, Bool.and_comm]
  simp (disch := decide) only [parts, Nat.and_xor_distrib_right, poly_xor, one]; ring

theorem karatsuba {a : ℕ} (h : a < 2 ^ 64) (b : ℕ) : carryless a b 64 =
    half a b ^^^ (half (a ^^^ a >>> 32) (b ^^^ b >>> 32) ^^^ half a b ^^^ half (a >>> 32) (b >>> 32)) <<< 32 ^^^ half (a >>> 32) (b >>> 32) <<< 64 := by
  have parts (n) : P (n % 2 ^ 64) = P (n % 2 ^ 32) + P (n >>> 32 % 2 ^ 32) * X ^ 32 := by
    rw [← poly_shift, ← poly_xor]
    refine congrArg _ (Nat.eq_of_testBit_eq fun p => ?_)
    simp only [Nat.testBit_mod_two_pow, Nat.testBit_xor, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
    by_cases c : p < 32
    · simp [c, show p < 64 by omega, not_le.2 c]
    · simp [c, not_lt.1 c, show p - 32 < 32 ↔ p < 64 by omega]
  have two (n) : P n + P n = 0 := by rw [← poly_xor, Nat.xor_self, poly_zero]
  have low := two (half a b); have high := two (half (a >>> 32) (b >>> 32)); have whole := parts a
  rw [Nat.mod_eq_of_lt h] at whole
  apply poly_inj
  simp only [poly_carryless, whole, parts, poly_xor, poly_shift, poly_half, Nat.xor_mod_two_pow] at low high ⊢
  linear_combination -X ^ 32 * (low + high)

end FV.Carryless
