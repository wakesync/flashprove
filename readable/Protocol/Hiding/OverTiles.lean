-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- A step of the opening of tensors in tiles. -/
import Protocol.Sheet
namespace Readable
open List

def Kept.claimed (k : Kept) (x : List (ℕ × Summand)) : List Area := (k.tiling.getD []).filter (·.tensors.any (·.2 ∈ x.map (·.1)))
def Kept.onAreas (k : Kept) (x : List (ℕ × Summand)) (left : List Reduced) (r : List Coin) : P (List (ℕ × Summand)) :=
  (k.claimed x).mapM fun y => return (y.first, ← y.onRows ((x.zipWith (·.1, ·.coef) left).filter (·.1 ∈ y.tensors.map (·.2))) r)
/-- One more sum-check, over the places of tensors in tiles. -/
def overTiles (closing : List Kept) (summands : List (List (ℕ × Summand))) : O (List (List (ℕ × Summand))) := do
  if summands.flatten.isEmpty then return summands
  let least := ((closing.zipWith Kept.claimed summands).flatten.map (·.bits)).foldl max 0 + log2 (← cards)
  let ⟨r, left, _, _⟩ ← move (summands.flatten.map (·.2)) (least := least)
  (closing.zip (summands.zip ((summands.map length).splitLengths left))).mapM fun (k, x, left) => k.onAreas x left r
end Readable
