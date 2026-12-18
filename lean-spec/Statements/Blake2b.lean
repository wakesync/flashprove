-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Oracle
import KL.EvalNoise
set_option autoImplicit false
open KL.Eval (blake2b)
namespace Statements

/-! **The concrete hash function, built from BLAKE2b.** The concrete hash function (`Hash`) reads a bit string as whole bytes, each with its lowest bit first, ignores leftover bits, and gives the first $256$ bits of their BLAKE2b digest. An input of odd length that ends in the byte $64$ first gets $41$ zero bytes and another byte $64$. This keeps it apart from the inputs from which noise numbers are computed (`KL.Eval.noiseNumber`). -/
def blake2bHash : Hash
  | bits, i =>
    let bit (j : ℕ) (k : Fin 8) := bits.getD (8 * j + k) false
    let byte (j : ℕ) := (Nat.ofBits (bit j)).toUInt8
    let bytes : Bytes := (List.range (bits.length / 8)).map byte
    let input := if bytes.length % 2 = 1 ∧ bytes.getLast? = some 64
      then bytes ++ List.replicate 41 0 ++ [64] else bytes
    (number (blake2b input)).testBit i

end Statements
