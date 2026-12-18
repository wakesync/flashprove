-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ThirdCoin.lean: what the strings give: coins in G, exponents, a net's buckets. -/
import KL.ThirdField
namespace KL
/-- A string's coin in G, as a number: the first half that is neither 0 nor 1 without its top bit, or T. -/
def coinG (x : ℕ) : ℕ := if 1 < x % 2 ^ 127 then x % 2 ^ 127 else if 1 < x / 2 ^ 128 % 2 ^ 127 then x / 2 ^ 128 % 2 ^ 127 else 2
def expoOf (x : ℕ) : ℕ := 1 + x % (2 ^ 127 - 2)
def netRows (n q : ℕ) : ℕ := (n + (q - 2)) / (q - 1)
/-- Rows of q - 1 places, each shifted by its string. -/
def bucketOf (n q : ℕ) (x : ℕ → ℕ) (trial place : ℕ) : ℕ := (place % (q - 1) + x (trial * netRows n q + place / (q - 1)) % q) % q
theorem coinG_range (x : ℕ) : 2 ≤ coinG x ∧ coinG x < 2 ^ 127 := by unfold coinG; split_ifs <;> omega
theorem expoOf_range (x : ℕ) : 1 ≤ expoOf x ∧ expoOf x < ell := by unfold expoOf ell; omega
theorem ofNat_unit {n : ℕ} (h : 2 ≤ n ∧ n < 2 ^ 127) : Gf.ofNat n ≠ 0 ∧ Gf.ofNat n ≠ 1 := by
  have e : (Gf.ofNat n).toNat = n := (Gf.toNat_ofNat n).trans (Nat.mod_eq_of_lt h.2)
  exact ⟨fun z => by rw [z, show Gf.toNat 0 = 0 from rfl] at e; omega, fun z => by rw [z, show Gf.toNat 1 = 1 from rfl] at e; omega⟩
theorem coinG_unit (x : ℕ) : Gf.ofNat (coinG x) ≠ 0 ∧ Gf.ofNat (coinG x) ≠ 1 := ofNat_unit (coinG_range x)
theorem expoOf_ne (x : ℕ) : (expoOf x : ZMod ell) ≠ 0 := fun e => by
  have := expoOf_range x
  have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff _ _).1 e)
  omega
theorem bucketOf_lt {q : ℕ} (h : 0 < q) (n x trial place) : bucketOf n q x trial place < q := Nat.mod_lt _ h
theorem row_lt {n q place : ℕ} (hq : 2 ≤ q) (h : place < n) : place / (q - 1) < netRows n q := by
  unfold netRows
  rw [Nat.lt_iff_add_one_le, ← Nat.add_div_right _ (by omega)]
  exact Nat.div_le_div_right (by omega)
end KL
