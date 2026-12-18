-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The numbers that a late claim carries on. -/
import Floats.Carried
noncomputable section
namespace Readable.Direct
/-- Word k of an integer. -/
def wordAt (n : ℤ) (k : ℕ) : ℤ := if k < 7 then n / 2 ^ (72 * k) % 2 ^ 72 else (n / 2 ^ (72 * k)).bmod (2 ^ 73)
@[den] theorem den_foldOfCells [Setting] {ω} {a : Option (LateClaim × List ((Ix → Ex) × (Ix → Ex)))} {b} : den ω a b →
    den ω (unseen "fold of cells" a) (b.elim 0 fun y => y.1.folded y.2) := fun _ => trivial
variable [Setting] {ω : World}
def _root_.Readable.Carried.V.words (y : Carried.V) (Θ : Tabs Dya) (card : ℕ) : ℕ → ℤ := wordAt ((y.sum Θ card).rat * 2 ^ 133).num
/-- The words of the new numbers, on (card, number, word). -/
def newWords (x : LateClaim.V) (θ : Tabs F) (l : List ℕ) : ℤ :=
      x.carried[l[1]!]?.elim (x.unseen θ l).valMinAbs (·.words (exactly x.named θ) l[0]! l[2]!)
@[den] theorem den_numbers {a : LateClaim × Secret} {b} : den ω a b →
    den ω (hint "numbers" a) (V.ghost fun m => m.fill b.2 fun h l => newWords b.1 (m.get "table" · h) l) := fun _ => den_hint
end Readable.Direct
