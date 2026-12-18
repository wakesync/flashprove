-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
HashCoreProof/FS/TablesLeaf.lean: two lemmas on bytes read little-endian.
-/
import HashCoreProof.FS.Inputs
noncomputable section
open scoped Classical ENNReal
namespace HashCore.Game
variable {X : Bytes → List Dig} {f : Fn} {H : Log}

theorem ofLE_lt : ∀ b : Bytes, ofLE b < 256 ^ b.length
  | [] => by simp [ofLE]
  | a :: r => by
    have := ofLE_lt r
    have h := a.toNat_lt
    rw [ofLE_cons, List.length_cons, pow_succ']
    simp -failIfUnchanged only [UInt8.size] at h
    omega

theorem le_ofLE {k : ℕ} {n : ℕ} (h : n < 256 ^ k) : ofLE (le k n) = n := by
  rw [ofLE_le, Nat.mod_eq_of_lt h]

end HashCore.Game
