-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Face/LanguageModel.lean: what replies and verdicts read of a model. They do not look at how it computes.
A word is a token: a number.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Ring.Int

set_option autoImplicit false

namespace FlashProve

/-- A vector of integers. Only the entries below the size at hand are read. -/
abbrev Row : Type := ℕ → ℤ

/-- The first index below n at which the row is largest. -/
def firstMaximum (n : ℕ) (row : Row) : ℕ := (List.range n).foldl (fun best i => if row i > row best then i else best) 0

/-- The largest of the first n entries. -/
def largest (n : ℕ) (row : Row) : ℤ := row (firstMaximum n row)

structure LanguageModel where
  (positions usedVocabulary layers : ℕ)
  /-- The numbers of a reply rule, and its noise, count in multiples of this unit. -/
  logitUnit : ℤ
  /-- The scores of the words that may follow a position. -/
  logits : (tokens : List ℕ) → (position : ℕ) → Row
  /-- What a probe reads at the entry of a layer. -/
  probeReading : (tokens : List ℕ) → (layer position : ℕ) → (probe : Row) → ℤ
  /-- Whether the model records a saturation at a position: a clamped value or a large shift (small shifts and rounding are not recorded).
  It may depend on whether the position's logits are read. -/
  cappedAt : (tokens : List ℕ) → (position : ℕ) → (logitsRead : Bool) → Bool
  /-- The mark of ends: whether the server takes this output to this prompt as ended; no relation reads it.
  The mark is no part of the weights and nothing commits to it. Only the score that an honest writer tells reads it (Face/Score). SameModel ignores it. By default every output counts as ended. -/
  endsHere : (prompt output : List ℕ) → Bool := fun _ _ => true

end FlashProve
