-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
HashCoreProof/F128/Prime.lean: the prime 2^128 - 9 2^32 + 1, by Pratt certificates, its size facts, and the points w_n.
-/
import HashCoreProof.RS.Points
import HashCoreProof.Base.Chance
set_option autoImplicit false

namespace HashCore.Primes
theorem prime_106377301 : Nat.Prime 106377301 :=
  pratt _ 2 [2, 2, 3, 3, 3, 3, 5, 5, 23, 571]
    (by simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true]; norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem prime_641110271 : Nat.Prime 641110271 :=
  pratt _ 7 [2, 5, 67, 956881]
    (by simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true]; norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem prime_329982387703 : Nat.Prime 329982387703 :=
  pratt _ 6 [2, 3, 11, 47, 106377301]
    (by simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, prime_106377301]; norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem prime_340282366920938463463374607393113505793 : Nat.Prime 340282366920938463463374607393113505793 :=
  pratt _ 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 11, 167, 239, 853, 641110271, 329982387703]
    (by simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, prime_641110271, prime_329982387703]; norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end HashCore.Primes

namespace HashCore.F128
/-- The prime. -/
def p128 : ℕ := 2 ^ 128 - 9 * 2 ^ 32 + 1
theorem p128_eq : p128 = 340282366920938463463374607393113505793 := by decide +kernel
theorem p128_prime : p128.Prime := p128_eq ▸ Primes.prime_340282366920938463463374607393113505793
instance : Fact p128.Prime := ⟨p128_prime⟩
theorem p128_gt : 2 ^ 127 + 2 < p128 := by decide +kernel
theorem p128_lt : p128 < 2 ^ 128 := by decide +kernel

/-! ## The points w_n, for any prime with a non-square g and p - 1 a multiple of 2 ^ 32 -/

section
variable {P : ℕ} [Fact P.Prime]

/-- The point w_n, n = 2 ^ l. -/
def root (g : ZMod P) (l : ℕ) : ZMod P := g ^ ((P - 1) / 2 ^ l)

/-- **w_n has order n.** -/
theorem isPrimitiveRoot_root {g : ZMod P} {L l : ℕ} (hd : 2 ^ L ∣ P - 1) (hg : g ^ ((P - 1) / 2) = -1) (h2 : 2 < P) (h : l ≤ L) :
    IsPrimitiveRoot (root g l) (2 ^ l) := by
  have g0 : g ≠ 0 := fun e => by
    have : (P - 1) / 2 ≠ 0 := by omega
    rw [e, zero_pow this] at hg
    exact one_ne_zero (neg_eq_zero.1 hg.symm)
  rcases l with _ | l
  · have : root g 0 = 1 := by rw [root, pow_zero, Nat.div_one]; exact ZMod.pow_card_sub_one_eq_one g0
    rw [this]; exact IsPrimitiveRoot.one
  have e : (P - 1) / 2 ^ (l + 1) * 2 ^ l = (P - 1) / 2 := by
    obtain ⟨d, hd⟩ : 2 ^ (l + 1) ∣ P - 1 := (pow_dvd_pow 2 h).trans hd
    rw [hd, Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)]
    exact (Nat.div_eq_of_eq_mul_left two_pos (by ring)).symm
  have h1 : root g (l + 1) ^ 2 ^ l = -1 := by rw [root, ← pow_mul, e, hg]
  rw [IsPrimitiveRoot.iff_orderOf]
  refine orderOf_eq_prime_pow (p := 2) (fun c => ?_) (by rw [pow_succ, pow_mul, h1]; simp)
  have two : (2 : ZMod P) ≠ 0 := fun e => by
    have := congrArg ZMod.val e
    rw [ZMod.val_zero, show (2 : ZMod P) = ((2 : ℕ) : ZMod P) by norm_num, ZMod.val_natCast, Nat.mod_eq_of_lt h2] at this
    omega
  exact two (by linear_combination h1 - c)

/-- The points of a tree's leaves, shifted by s. -/
def pts (g s : ZMod P) (l : ℕ) : Fin (2 ^ l) → ZMod P := fun t => s * root g l ^ bitrev l t

theorem pts_injective {g s : ZMod P} {L l : ℕ} (hd : 2 ^ L ∣ P - 1) (hg : g ^ ((P - 1) / 2) = -1) (h2 : 2 < P) (h : l ≤ L) (hs : s ≠ 0) :
    Function.Injective (pts g s l) := fun a b e => Fin.ext (by
  have e := mul_left_cancel₀ hs e
  have := mod_eq_of_bitrev ((isPrimitiveRoot_root hd hg h2 h).pow_inj (bitrev_lt _ _) (bitrev_lt _ _) e)
  rwa [Nat.mod_eq_of_lt a.2, Nat.mod_eq_of_lt b.2] at this)
end

theorem three_pow_half : (3 : ZMod p128) ^ ((p128 - 1) / 2) = -1 := by
  have k := Primes.powMod_cast p128 160 3 ((p128 - 1) / 2) (by decide +kernel)
  rw [Nat.cast_ofNat] at k
  rw [← k]
  have : Primes.powMod p128 160 3 ((p128 - 1) / 2) + 1 = p128 := by decide +kernel
  have := congrArg (Nat.cast : ℕ → ZMod p128) this
  rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_self] at this
  linear_combination this

theorem two_pow_dvd_p128 : 2 ^ 32 ∣ p128 - 1 := by decide +kernel

theorem pts_p128 {s : ZMod p128} {l : ℕ} (h : l ≤ 32) (hs : s ≠ 0) : Function.Injective (pts (3 : ZMod p128) s l) :=
  pts_injective two_pow_dvd_p128 three_pow_half (by decide +kernel) h hs
end HashCore.F128
