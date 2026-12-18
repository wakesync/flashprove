-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- QuickProof/WdPut.lean: a law on writing words. -/
import Quick.Wd
import QuickProof.RunHash
namespace Quick.Run
open HashCore

theorem usize_n (b : ByteArray) (h : b.size < 2 ^ 32) : b.usize.toNat = b.size := by
  have := System.Platform.numBits_eq
  simp only [ByteArray.usize, USize.toNat_ofNat']
  rcases this with h | h <;> rw [h] <;> omega

theorem uadd_n (o k : USize) (n : Nat) (hk : k.toNat = n) (h : o.toNat + n < 2 ^ 32) : (o + k).toNat = o.toNat + n := by
  have := System.Platform.numBits_eq
  rw [USize.toNat_add, hk]
  rcases this with h | h <;> rw [h] <;> omega

/-- b is p, then n zeros. -/
def Upto (b : ByteArray) (p : Bytes) (n : Nat) : Prop := L b = p ++ List.replicate n 0 ∧ p.length + n < 2 ^ 32

end Quick.Run
