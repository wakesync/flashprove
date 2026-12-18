-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Face/WorkEnd.lean: the rule by which verifier, bit check and honest service read the test of a proof of work, so that a search never fails: the last number passes if no smaller one does.
-/
import Face.Through

set_option autoImplicit false

namespace FlashProve.Compiler
open VerifiableInference

/-- The last number that a proof of work of so many bits may take. -/
def lastNumber (bits : ℕ) : ℕ := 2 ^ (bits + 9) - 1

/-- Whether none of so many numbers from first on passes the test of so many bits at the state. -/
def nonePasses (bits : ℕ) (state : Bytes) : ℕ → ℕ → DeterministicOracleAlgorithm Bool
  | 0, _ => pure true
  | tries + 1, first => do
    let test ← hash (tagged 44 (state ++ littleEndian 8 first))
    if number test % 2 ^ bits = 0 then pure false else nonePasses bits state tries (first + 1)

/-- The bits of bytes as digestOf asks them, and the first 32 bytes of bits. -/
def bitsOf (input : Bytes) : BitString := input.flatMap fun byte => (List.range 8).map byte.toNat.testBit
def stateOf (input : BitString) : Bytes :=
  (List.range 32).map fun i => (Nat.ofBits fun j : Fin 8 => input.getD (8 * i + j) false).toUInt8

/-- The test of a last number, for 1 to 32 bits, reads as 0 if no smaller number passes these bits at the same state. Every other
query, and this one otherwise, has the answer of the hash function. -/
def endRule : HashRule := fun input =>
  match (List.range' 1 32).find? fun bits => input = bitsOf (tagged 44 (stateOf input ++ littleEndian 8 (lastNumber bits))) with
  | none => .query input .done
  | some bits => do
    if ← nonePasses bits (stateOf input) (lastNumber bits) 0 then pure fun _ => false else .query input .done

end FlashProve.Compiler
