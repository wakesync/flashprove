-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The numbers of the carry. -/
import Chain.Implied
import Floats.Lead
noncomputable section
namespace Readable.Chain
open Direct
variable [M : Far]
/-- Card 0 has both numbers, on (card, number, word). -/
def Fold.V.unseen [Setting] (x : Fold.V) (region : ℕ) (θ : Tabs Direct.F) (l : List ℕ) : Direct.F :=
  let n := x.implied fun l => (θ region l).valMinAbs
  if l[0]! = 0 then Direct.wordOf (if l[1]! = x.low.place then n % 2 ^ 512 else n / 2 ^ 512) l[2]! else 0
end Chain
namespace Direct.Mod
open Chain
variable [Setting] {ω : World}
instance : Sem Fold Fold.V := .of _
@[denM] theorem den_foldedNumbers [Far] {a : ℕ × Fold} {b} : den ω a b → den ω (unseen "folded numbers" a) (b.2.unseen b.1) :=
  fun _ => trivial
end Readable.Direct.Mod
