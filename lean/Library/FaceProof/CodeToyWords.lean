-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
FaceProof/CodeToyWords.lean: a lemma on bytes.
-/
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Lagrange
import Face.RoundByRound
import Face.CompilerComplete

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical

namespace FlashProve.Compiler.CodeToy
open VerifiableInference

theorem number_littleEndian : ∀ k n : ℕ, number (littleEndian k n) = n % 256 ^ k
  | 0, n => (Nat.mod_one n).symm
  | k + 1, n => by
    have step : littleEndian (k + 1) n = n.toUInt8 :: littleEndian k (n / 256) := by
      simp only [littleEndian, List.range_succ_eq_map, List.map_cons, List.map_map]
      refine congrArg _ (List.map_congr_left fun i _ => ?_)
      show (n >>> (8 * (i + 1))).toUInt8 = ((n / 256) >>> (8 * i)).toUInt8
      rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, Nat.mul_succ, pow_add, mul_comm]
      rfl
    rw [step, pow_succ', Nat.mod_mul]
    exact congrArg₂ (· + 256 * ·) (by simp) (number_littleEndian k _)

theorem digestBytes_injective : Function.Injective digestBytes := fun a b same => by
  have value (d : Digest) : number (digestBytes d) = Nat.ofBits d :=
    (number_littleEndian _ _).trans (Nat.mod_eq_of_lt ((Nat.ofBits_lt_two_pow d).trans_eq (pow_mul 2 8 32)))
  have : Nat.ofBits a = Nat.ofBits b := by rw [← value, ← value, same]
  funext i
  rw [← Nat.testBit_ofBits_lt a i i.2, ← Nat.testBit_ofBits_lt b i i.2, this]

end FlashProve.Compiler.CodeToy
