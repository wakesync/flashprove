-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
HashCoreProof/Complete/Bridge.lean: a hash function of the library, on bytes.
-/
import HashCoreProof.Base.Chance
import HashCore.Oracle
import HashCoreProof.FS.Bits
namespace HashCore
open VerifiableInference
variable {α β : Type}

/-- A hash function of the library, on bytes. -/
def bytesHash (hash : Hash) : Bytes → Dig := fun b => digOfDigest (hash (bitsOfBytes b))

end HashCore
