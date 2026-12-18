-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KindParse.lean: kinds of check matrices as text. Untrusted. -/
import KL.KindRun
import KL.Parse
namespace KL.Parse
open KL.Run
/-- A first word of 2 or 3 announces the last two fields. -/
instance : Text MatKind := ⟨do
    let w ← nat; let k : MatKind := ⟨w % 2 = 1, ← get, ← get, ← get, ← get, ← get, ← get, ← get, 0, []⟩
    if w < 2 then pure k else pure { k with skip := ← get, more := ← get },
  fun k => s!"{k.offsets.toNat + 2} {put (k.slots, k.dealings, k.range, k.width, k.tries, k.sides, k.places, k.skip, k.more)}"⟩
end KL.Parse
