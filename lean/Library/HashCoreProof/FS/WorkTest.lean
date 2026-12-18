-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
HashCoreProof/FS/WorkTest.lean: the count behind the test of work: one in 2^bw of the words of n bits has its low bw bits 0.
-/
import HashCoreProof.FS.Bits
import HashCoreProof.Base.Chance

set_option autoImplicit false

namespace HashCore
open Finset VerifiableInference
open scoped ENNReal

/-- The words of n bits with their low bw bits 0: one in 2^bw. -/
theorem card_low {n bw : ℕ} (hb : bw ≤ n) :
    Fintype.card {d : BitVec n // d.toNat % 2 ^ bw = 0} = 2 ^ (n - bw) := by
  have hpow : 2 ^ bw * 2 ^ (n - bw) = 2 ^ n := by rw [← pow_add]; congr 1; omega
  have hlt : ∀ k : Fin (2 ^ (n - bw)), k.val * 2 ^ bw < 2 ^ n := fun k => by
    calc k.val * 2 ^ bw < 2 ^ (n - bw) * 2 ^ bw := Nat.mul_lt_mul_of_pos_right k.isLt (by positivity)
      _ = 2 ^ n := by rw [mul_comm, hpow]
  let f : Fin (2 ^ (n - bw)) → {d : BitVec n // d.toNat % 2 ^ bw = 0} := fun k => ⟨BitVec.ofNat n (k.val * 2 ^ bw), by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hlt k)]
    exact Nat.mul_mod_left _ _⟩
  have hf : Function.Bijective f := by
    constructor
    · intro a b e
      have e1 := congrArg (fun d : {d : BitVec n // d.toNat % 2 ^ bw = 0} => d.1.toNat) e
      simp only [f, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hlt a), Nat.mod_eq_of_lt (hlt b)] at e1
      exact Fin.ext (Nat.eq_of_mul_eq_mul_right (by positivity) e1)
    · rintro ⟨d, hd⟩
      have hdv : d.toNat / 2 ^ bw < 2 ^ (n - bw) := by
        rw [Nat.div_lt_iff_lt_mul (by positivity), mul_comm, hpow]
        exact d.isLt
      refine ⟨⟨d.toNat / 2 ^ bw, hdv⟩, Subtype.ext ?_⟩
      show BitVec.ofNat n (d.toNat / 2 ^ bw * 2 ^ bw) = d
      rw [Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hd)]
      exact BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt d.isLt])
  rw [← Fintype.card_of_bijective hf, Fintype.card_fin]

end HashCore
