-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
HashCoreProof/Fast/BinWord.lean: lemmas for the products by integer multiplication of ThirdParty/BoringSSL/Bin.lean.
The products rest on one fact: a product of two words below 2 ^ 32, taken class by class of their bits, has digits in base 16 below 16, so that a digit's low bit is the sum in GF(2).
-/
import HashCoreProof.Bin.Field
import Lean
import Plain.KSumLaw
namespace HashCore
open Hz.Fields Polynomial

namespace BinWord

/-- The number with digits c in base 16. -/
def E (c : ℕ → ℕ) (n : ℕ) : ℕ := ∑ k ∈ Finset.range n, c k * 16 ^ k

theorem E_succ (c : ℕ → ℕ) (n : ℕ) : E c (n + 1) = 2 ^ 4 * E (fun k => c (k + 1)) n + c 0 := by
  unfold E
  rw [Finset.sum_range_succ', Finset.mul_sum]
  simp only [pow_zero, mul_one]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [pow_succ]; ring

theorem E_testBit (c : ℕ → ℕ) (hc : ∀ k, c k < 16) (n j : ℕ) :
    (E c n).testBit j = if j < 4 * n then (c (j / 4)).testBit (j % 4) else false := by
  induction n generalizing c j with
  | zero => simp [E]
  | succ n ih =>
    rw [E_succ, Nat.testBit_two_pow_mul_add _ (by simpa using hc 0)]
    by_cases h : j < 4
    · rw [if_pos h, if_pos (by omega)]
      have e1 : j / 4 = 0 := by omega
      have e2 : j % 4 = j := by omega
      rw [e1, e2]
    · rw [if_neg h, ih (fun k => c (k + 1)) (fun k => hc _)]
      have e1 : (j - 4) / 4 + 1 = j / 4 := by omega
      have e2 : (j - 4) % 4 = j % 4 := by omega
      by_cases h2 : j - 4 < 4 * n
      · rw [if_pos h2, if_pos (by omega), e1, e2]
      · rw [if_neg h2, if_neg (by omega)]

theorem val_zero : val 0 = 0 := by simp [val]

theorem mulT_small {n : ℕ} (h : n < 2 ^ 63) : Hz.Fields.mulT n = 2 * n := by
  unfold Hz.Fields.mulT
  have hb : n.testBit 63 = false := Nat.testBit_lt_two_pow h
  rw [hb, Nat.mod_eq_of_lt (by omega)]
  simp

theorem val_shift (e n : ℕ) (h : 2 ^ e * n < 2 ^ 64) : val (2 ^ e * n) = t ^ e * val n := by
  induction e with
  | zero => simp
  | succ e ih =>
    have h0 : 2 ^ (e + 1) * n = 2 * (2 ^ e * n) := by rw [pow_succ]; ring
    have h1 : 2 ^ e * n < 2 ^ 63 := by omega
    have h2 : 2 ^ (e + 1) * n = Hz.Fields.mulT (2 ^ e * n) := by
      rw [mulT_small h1, pow_succ]; ring
    rw [h2, val_mulT, ih (by omega), pow_succ]; ring

/-- The sixteen bits at places 0, 4, .. -/
abbrev N0 : ℕ := 0x1111111111111111

theorem cast_mod2 (c : ℕ) : ((c % 2 : ℕ) : B) = (c : B) := by
  have h : (2 : B) = 0 := two_zero
  conv_rhs => rw [← Nat.div_add_mod c 2]
  push_cast
  rw [h]; simp

/-- The ring map that reads a polynomial at t ^ 4 in B. -/
noncomputable def ev : ℕ[X] →+* B := eval₂RingHom (Nat.castRingHom B) (t ^ 4)
/-- The bits of class r of a word. -/
abbrev N (r : ℕ) : ℕ := N0 * 2 ^ r

/-- Digit i of class r of x. -/
def dg (x r i : ℕ) : ℕ := (x.testBit (4 * i + r)).toNat

theorem dg_le (x r i : ℕ) : dg x r i ≤ 1 := by
  unfold dg; cases x.testBit (4 * i + r) <;> simp

theorem N_testBit : ∀ r < 4, ∀ j < 64, (N r).testBit j = decide (j % 4 = r) := by decide +kernel

theorem add_xor (a b k : ℕ) (hb : b < 2 ^ k) : 2 ^ k * a + b = (2 ^ k * a) ^^^ b := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_two_pow_mul_add _ hb, Nat.testBit_xor, Nat.testBit_two_pow_mul]
  by_cases h : j < k
  · simp [h, Nat.not_le.2 h]
  · have hz : b.testBit j = false := Nat.testBit_lt_two_pow
      (lt_of_lt_of_le hb (Nat.pow_le_pow_right (by norm_num) (by omega)))
    simp [h, hz, Nat.not_lt.1 h]

theorem val_div (n k : ℕ) (hn : n < 2 ^ 64) :
    val n = val (n % 2 ^ k) + t ^ k * val (n / 2 ^ k) := by
  have e : n = (2 ^ k * (n / 2 ^ k)) ^^^ (n % 2 ^ k) := by
    rw [← add_xor _ _ _ (Nat.mod_lt _ (by positivity)), Nat.div_add_mod]
  have hb : 2 ^ k * (n / 2 ^ k) < 2 ^ 64 := lt_of_le_of_lt (Nat.mul_div_le _ _) hn
  conv_lhs => rw [e]
  rw [val_xor, val_shift k _ hb]
  ring

/-- A shift by k on a word: what leaves comes back through t ^ 64. -/
theorem val_shl (x c c' : UInt64) (h0 : 0 < c.toNat) (h1 : c.toNat < 64)
    (h2 : c'.toNat = 64 - c.toNat) :
    t ^ c.toNat * val x.toNat = val (x <<< c).toNat + t ^ 64 * val (x >>> c').toNat := by
  have hn := x.toNat_lt
  set k := c.toNat with hk
  set n := x.toNat with hnn
  have e1 : (x <<< c).toNat = 2 ^ k * (n % 2 ^ (64 - k)) := by
    rw [UInt64.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt h1, ← hnn, mul_comm n]
    have : (2 : ℕ) ^ 64 = 2 ^ k * 2 ^ (64 - k) := by rw [← pow_add]; congr 1; omega
    rw [this, Nat.mul_mod_mul_left]
  have e2 : (x >>> c').toNat = n / 2 ^ (64 - k) := by
    rw [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow, h2, Nat.mod_eq_of_lt (by omega)]
  have hm : 2 ^ k * (n % 2 ^ (64 - k)) < 2 ^ 64 := by
    have h3 : n % 2 ^ (64 - k) < 2 ^ (64 - k) := Nat.mod_lt _ (by positivity)
    have : (2 : ℕ) ^ 64 = 2 ^ k * 2 ^ (64 - k) := by rw [← pow_add]; congr 1; omega
    rw [this]
    exact Nat.mul_lt_mul_of_pos_left h3 (by positivity)
  rw [e1, e2, val_shift k _ hm]
  have := val_div n (64 - k) hn
  have e3 : t ^ 64 = t ^ k * t ^ (64 - k) := by rw [← pow_add]; congr 1; omega
  rw [e3]
  conv_lhs => rw [this]
  ring

/-- The value of a wide word in B. -/
noncomputable def wv (w : Bf.Wd) : B := val w.lo.toNat + t ^ 64 * val w.hi.toNat

theorem wv_add (a b : Bf.Wd) : wv (a.add b) = wv a + wv b := by
  simp only [wv, Bf.Wd.add, UInt64.toNat_xor, val_xor]
  ring

theorem zsh (u a b : ℕ) (hu : u < 2 ^ 64) (h : 64 ≤ a + b) : (u >>> a) >>> b = 0 := by
  rw [← Nat.shiftRight_add, Nat.shiftRight_eq_div_pow]
  exact Nat.div_eq_of_lt (lt_of_lt_of_le hu (Nat.pow_le_pow_right (by norm_num) h))

/-- A reduced wide word has its value. -/
theorem val_red (w : Bf.Wd) : val w.red.toNat = wv w := by
  obtain ⟨lo, hi⟩ := w
  have hu := hi.toNat_lt
  have sr : ∀ (x : UInt64) (c : UInt64) (k : ℕ), c.toNat = k → k < 64 → (x >>> c).toNat = x.toNat >>> k := by
    intro x c k hc hk
    rw [UInt64.toNat_shiftRight, hc, Nat.mod_eq_of_lt hk]
  have e60 : (60 : UInt64).toNat = 60 := by decide +kernel
  have e61 : (61 : UInt64).toNat = 61 := by decide +kernel
  have e63 : (63 : UInt64).toNat = 63 := by decide +kernel
  have e1 : (1 : UInt64).toNat = 1 := by decide +kernel
  have e3 : (3 : UInt64).toNat = 3 := by decide +kernel
  have e4 : (4 : UInt64).toNat = 4 := by decide +kernel
  generalize hh : hi ^^^ (hi >>> 60) ^^^ (hi >>> 61) ^^^ (hi >>> 63) = h
  have ht : h.toNat = hi.toNat ^^^ (hi.toNat >>> 60) ^^^ (hi.toNat >>> 61) ^^^ (hi.toNat >>> 63) := by
    rw [← hh]
    simp only [UInt64.toNat_xor, sr hi 60 60 e60 (by norm_num), sr hi 61 61 e61 (by norm_num), sr hi 63 63 e63 (by norm_num)]
  have q60 : (h >>> 60).toNat = (hi >>> 60).toNat := by
    rw [sr h 60 60 e60 (by norm_num), sr hi 60 60 e60 (by norm_num), ht]
    simp only [Nat.shiftRight_xor_distrib, zsh _ 60 60 hu (by norm_num), zsh _ 61 60 hu (by norm_num),
      zsh _ 63 60 hu (by norm_num), Nat.xor_zero]
  have q61 : (h >>> 61).toNat = (hi >>> 61).toNat := by
    rw [sr h 61 61 e61 (by norm_num), sr hi 61 61 e61 (by norm_num), ht]
    simp only [Nat.shiftRight_xor_distrib, zsh _ 60 61 hu (by norm_num), zsh _ 61 61 hu (by norm_num),
      zsh _ 63 61 hu (by norm_num), Nat.xor_zero]
  have q63 : (h >>> 63).toNat = (hi >>> 63).toNat := by
    rw [sr h 63 63 e63 (by norm_num), sr hi 63 63 e63 (by norm_num), ht]
    simp only [Nat.shiftRight_xor_distrib, zsh _ 60 63 hu (by norm_num), zsh _ 61 63 hu (by norm_num),
      zsh _ 63 63 hu (by norm_num), Nat.xor_zero]
  have s1 := val_shl h 1 63 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have s3 := val_shl h 3 61 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have s4 := val_shl h 4 60 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [e1, q63] at s1
  rw [e3, q61] at s3
  rw [e4, q60] at s4
  have hv : val h.toNat = val hi.toNat + val (hi >>> 60).toNat + val (hi >>> 61).toNat + val (hi >>> 63).toNat := by
    rw [← hh]
    simp only [UInt64.toNat_xor, val_xor]
  have red_e : (Bf.Wd.mk lo hi).red = lo ^^^ h ^^^ (h <<< 1) ^^^ (h <<< 3) ^^^ (h <<< 4) := by
    simp only [Bf.Wd.red, hh]
  rw [red_e]
  simp only [wv, UInt64.toNat_xor, val_xor]
  linear_combination (-1 : B) * s1 - s3 - s4 - val h.toNat * t64 + t ^ 64 * hv

end BinWord

end HashCore
