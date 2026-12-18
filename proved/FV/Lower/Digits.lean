-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Numbers as bytes (numbers.rs), and files of sections (sections.rs). -/
import Mathlib.Data.Nat.Notation
namespace FV.Low
namespace Encode

def highDigits (n : ℕ) (rest : List UInt8) : List UInt8 := if n = 0 then rest else highDigits (n / 64) (.ofNat (192 + n % 64) :: rest)
/-- Digits in base 64 from 192 on, the highest first, and then a last one in base 192. -/
def digits (n : ℕ) : List UInt8 := highDigits (n / 192) [.ofNat (n % 192)]
/-- A run has the place of its base, the distance from it, and its length. -/
def spread (bases runs : List ℕ) : List ℕ := let (b, a) := (bases.toArray, runs.toArray)
  (List.range (a.size / 3)).flatMap fun r => .range' (b.getD (a.getD (3 * r) 0) 0 + a.getD (3 * r + 1) 0) (a.getD (3 * r + 2) 0)
end Encode

/-- A file for sections.rs: each part behind its length. -/
def pack (parts : List ByteArray) : Except String ByteArray := pure (parts.foldl (fun a p => a ++ (Encode.digits p.size).toByteArray ++ p) .empty)
end FV.Low
