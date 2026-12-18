-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Quick/Wd.lean: the words of a draw's cells.
-/
import Quick.RunHash
namespace Quick
open HashCore

/-- The bytes of g n, .., g (n + m - 1) behind b. -/
def bytesGo (g : @& (Nat → Dig4)) : Nat → Nat → ByteArray → ByteArray
  | 0, _, b => b
  | m + 1, n, b => bytesGo g m (n + 1) (Run.push32 b (g n))

namespace Run

def cellsGo (hf : Nat) (k : DrawKind) (h : @& Dig4) (tag : Nat) : Nat → Nat → ByteArray → ByteArray
  | 0, _, b => b
  | m + 1, n, b => cellsGo hf k h tag m (n + 1) (push32 b (cellW hf k h tag n))

end Run
end Quick
