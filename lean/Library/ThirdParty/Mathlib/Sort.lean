/-
Copyright (c) 2016 Jeremy Avigad. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Avigad, Wrenna Robson
-/
/-
Adapted from Mathlib (https://github.com/leanprover-community/mathlib4), file Mathlib/Data/List/Sort.lean, commit 0df444a3.
Licence: Apache-2.0, see ThirdParty/Mathlib/LICENSE.
Modified by Anthropic, December 2026 (renamed, with the order as a function or fixed).
-/
/- ThirdParty/Mathlib/Sort.lean: List.orderedInsert and insertionSort. -/
import Mathlib
namespace KL.Even
def insertBy {α : Type} (le : α → α → Bool) (a : α) : List α → List α
  | [] => [a]
  | b :: l => if le a b then a :: b :: l else b :: insertBy le a l
def sortBy {α : Type} (le : α → α → Bool) (l : List α) : List α := l.foldr (insertBy le) []
end KL.Even
namespace KL.Run
def slot {α : Type} (a : ℕ × α) : List (ℕ × α) → List (ℕ × α) | [] => [a] | b :: l => if a.1 ≤ b.1 then a :: b :: l else b :: slot a l
end KL.Run
