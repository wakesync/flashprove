-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- From FlashProve 0.16.0, lean/Run/Blake2b/SpecFast.lean, unchanged but for this line and the imports. Paths and line numbers in comments are that release's. Cf. the BLAKE2 reference code (Copyright 2012, Samuel Neves; CC0-1.0) for a part.
import ThirdParty.BLAKE2.Blake2bRef
import ThirdParty.BLAKE2.Hash
/-!
# Passages between structures and arrays

Spec.lean works with arrays of long words and arrays of bytes, and Compress.lean and Hash.lean with
structures and ByteArray. This file has the passages between a chaining value (ChainingValue) or a block (MessageBlock)
as a structure and as an array of long words.
-/
namespace Run.Blake2b

/-- A chaining value as the array h of eight long words in Spec.lean's blake2b_state. -/
def ChainingValue.arr (s : ChainingValue) : Array UInt64 := #[s.h0, s.h1, s.h2, s.h3, s.h4, s.h5, s.h6, s.h7]

/-- A block as the array m of sixteen long words in Spec.blake2b_compress. -/
def MessageBlock.arr (b : MessageBlock) : Array UInt64 :=
  #[b.m0, b.m1, b.m2, b.m3, b.m4, b.m5, b.m6, b.m7, b.m8, b.m9, b.m10, b.m11, b.m12, b.m13, b.m14,
    b.m15]

end Run.Blake2b
