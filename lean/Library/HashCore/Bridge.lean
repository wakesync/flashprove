-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
HashCore/Bridge.lean: maps between bytes and bits, low bit first, and between this protocol's digests and the library's.
-/
import HashCore.Fast.Defs
import VerifiableInference.AtEveryRequest

open VerifiableInference

namespace HashCore

/-- The bits of a byte string, each byte low bit first. -/
def bitsOfBytes (b : Bytes) : BitString :=
  b.flatMap fun byte => (List.range 8).map fun i => byte.toNat.testBit i

/-- The digest of the library as a digest of this protocol: bit i of the library's is bit i of the
256-bit little-endian number. -/
def digOfDigest (d : Digest) : Dig :=
  (BitVec.ofBoolListLE (List.ofFn d)).cast List.length_ofFn

/-- A digest of this protocol as a digest of the library. -/
def digestOfDig (d : Dig) : Digest := fun i => d.getLsbD i

/-- The byte whose bits, low bit first, begin the list. -/
def byteOfBits (l : BitString) : UInt8 :=
  ((l.take 8).foldr (fun (b : Bool) acc => b.toNat + 2 * acc) 0).toUInt8

/-- The whole bytes of a bit string. -/
def bytesOfBits (l : BitString) : Bytes :=
  (List.range (l.length / 8)).map fun i => byteOfBits (l.drop (8 * i))

end HashCore
