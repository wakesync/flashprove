-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Labels and codes of a key. -/
import Protocol.Key
namespace Readable
open KL
/-- The radius of list decoding. -/
def codeOf (n len skip : ℕ) : Code := ⟨n, len, n - ((1025 ^ 2 * (len - 1) * n).sqrt / 1024 + 1), 1024, skip⟩
def Committed.code (C : Committed) (n : ℕ) : Code := codeOf n (C.columns + C.tails) C.skipped
def Key.side (K : Key) (guard : Bool) : Committed := bif guard then K.safeguard else K.weights
/-- What is hashed first, by secret (true for the safeguard), and the circuits' files. -/
structure Labels where
  (label proofLabel indexLabel : Bool → List UInt8) (batchLabel states batchIndexLabel : List UInt8)
  files : ℕ → ByteArray
end Readable
