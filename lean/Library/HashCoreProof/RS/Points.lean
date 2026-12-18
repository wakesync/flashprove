-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import HashCoreProof.RS.Decode
import HashCoreProof.Base.Field
import Plain.KSumLaw
import HashCore.Code

/-! Lemmas on bit reversal (bitrev), for the points of the leaves. -/

open Polynomial Finset

namespace HashCore

theorem bitrev_succ (n t : ℕ) : bitrev (n + 1) t = 2 * bitrev n t + t / 2 ^ n % 2 := by
  simp [bitrev, List.range_succ]

theorem bitrev_lt (n t : ℕ) : bitrev n t < 2 ^ n := by
  induction n with
  | zero => simp [bitrev]
  | succ n ih => rw [bitrev_succ, pow_succ]; omega

theorem mod_eq_of_bitrev {n s t : ℕ} (h : bitrev n s = bitrev n t) : s % 2 ^ n = t % 2 ^ n := by
  induction n with
  | zero => simp [Nat.mod_one]
  | succ n ih =>
    rw [bitrev_succ, bitrev_succ] at h
    rw [Nat.mod_pow_succ, Nat.mod_pow_succ, ih (by omega), show s / 2 ^ n % 2 = t / 2 ^ n % 2 by omega]

end HashCore
