-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Face/Hash.lean: the first 32 bytes of BLAKE2b with a 64-byte digest and no key, in FlashProve 0.16.0's plain definition (adapted there from the BLAKE2
reference code), with some inputs moved first (spreadBytes), as a hash function on bit strings.
-/
import VerifiableInference.Statements
import ThirdParty.BLAKE2.Blake2bRef

set_option autoImplicit false

namespace FlashProve
open VerifiableInference

/-- An input of odd length that ends in the byte 64, as the noise's do (Face/Noise), gets 41 zero bytes and a byte 64 more; every other input stays. -/
def spreadBytes (bytes : List UInt8) : List UInt8 :=
  if bytes.length % 2 = 1 ∧ bytes.getLast? = some 64 then bytes ++ (List.replicate 41 0 ++ [64]) else bytes

/-- The first 256 bits of BLAKE2b with a 64-byte digest on the whole bytes of a bit string, as spreadBytes places them, each byte with its lowest bit first. The committers, the verifier, the bit check and the compiled prover that the compiler makes query whole bytes only. This is not plain BLAKE2b: spreadBytes moves some inputs. A program that lacks the move computes the same only where no moved input is asked, which is not proved for every algorithm. That the plain definition is the BLAKE2b of RFC 7693 is not a theorem. -/
def blake2b : Hash := fun bits i =>
  let bytes := (List.range (bits.length / 8)).map fun j => (Nat.ofBits fun k : Fin 8 => bits[8 * j + k.val]!).toUInt8
  (Run.Blake2b.Spec.blake2b #[] (spreadBytes bytes).toArray 64)[i.val / 8]!.toNat.testBit (i.val % 8)

end FlashProve
