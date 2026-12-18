-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Cf. the BLAKE2 reference code (Copyright 2012, Samuel Neves; CC0-1.0) for a part.
HashCore/Hash64.lean: BLAKE2b with a 64-byte digest and no key, for the hashed noise alone. It is the function of which
HashCore/Hash.lean's blake2b takes the first 32 bytes (FlashProve 0.16.0's lean/Run/Blake2b files; their source and notice are named in HashCore/Hash.lean and
ThirdParty/BLAKE2/Compress.lean): the same first parameter word, all eight words of the last chaining value, and no escape. No program asks it of the oracle: the noise is a
public function that both sides compute.
-/
import HashCore.Hash
set_option autoImplicit false
namespace HashCore

/-- The last chaining value of BLAKE2b with a 64-byte digest and no key. -/
def blake2bWide (l : Bytes) : _root_.Run.Blake2b.ChainingValue :=
  let data := l.toByteArray
  (_root_.Run.Blake2b.message (fun j => Blake.blockPlain data (128 * j)) data.size (_root_.Run.Blake2b.firstState 0 64)).h

/-- The 64 bytes of a chaining value as a number, the first byte lowest. -/
def wideNat (s : _root_.Run.Blake2b.ChainingValue) : Nat :=
  s.h0.toNat + (s.h1.toNat <<< 64) + (s.h2.toNat <<< 128) + (s.h3.toNat <<< 192) +
    (s.h4.toNat <<< 256) + (s.h5.toNat <<< 320) + (s.h6.toNat <<< 384) + (s.h7.toNat <<< 448)

/-- BLAKE2b with a 64-byte digest and no key, as a number below 2^512, the first byte lowest. -/
def blake2b64 (l : Bytes) : Nat := wideNat (blake2bWide l)

/-- The u32 number j of the digest, little-endian, j from 0 to 15. -/
def wide32 (n j : Nat) : Nat := n / 2 ^ (32 * j) % 2 ^ 32

end HashCore
