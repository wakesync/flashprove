-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Blake2b
import Face.Hash

/-! The page's BLAKE2b is the implementation's. -/

namespace Proofs.Hash
open Statements

theorem blake2b_eq (bytes : List UInt8) : KL.Eval.blake2b bytes = (_root_.Run.Blake2b.Spec.blake2b #[] bytes.toArray 64).toList := KL.Eval.Blake2b.Same.blake2b_eq bytes

theorem number_testBit (l : List UInt8) (i : ℕ) : (number l).testBit i = l[i / 8]!.toNat.testBit (i % 8) := by
  induction l generalizing i with
  | nil => simp [number, show (default : UInt8) = 0 from rfl]
  | cons b l ih =>
    rw [show number (b :: l) = 2 ^ 8 * number l + b.toNat from Nat.add_comm _ _, Nat.testBit_two_pow_mul_add _ b.toNat_lt]
    split_ifs with h
    · simp [Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h]
    · rw [ih, show i / 8 = (i - 8) / 8 + 1 by omega, show i % 8 = (i - 8) % 8 by omega]; simp

theorem blake2bHash_eq : blake2bHash = FlashProve.blake2b := by
  funext bits i
  have get (j : ℕ) : bits[j]! = bits.getD j false := by simp
  simp only [blake2bHash, FlashProve.blake2b, number_testBit, blake2b_eq, Array.getElem!_toList, get,
    FlashProve.spreadBytes, List.append_assoc]

end Proofs.Hash
