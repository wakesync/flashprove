-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
HashCore/Code.lean: bit reversal, for the Reed-Solomon code of the lists.
-/
import HashCore.Fast.Defs
namespace HashCore

/-- The low n bits of t in reverse order. -/
def bitrev (n t : Nat) : Nat :=
  (List.range n).foldl (fun r i => 2 * r + (t / 2 ^ i) % 2) 0

end HashCore
