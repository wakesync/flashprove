-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Face/Classes.lean: the classes of a score. At a mode with classes a request may claim one; the claim
stands in the number of its seed (Face/Noise).
-/
import Mathlib.Algebra.Order.Ring.Int

set_option autoImplicit false

namespace FlashProve

/-- The price of a reply: costs in 1/1024 bits by gap class (0 to 5) and rank (0 to "ranks"), and the budget: "once" bits for the
reply and "perWord" 1/1024 bits for each counted word. "table" is the number of the table of costs. -/
structure PriceList where
  (table ranks : ℕ)
  cost : ℕ → ℕ → ℕ
  (once perWord : ℕ)

/-- The score's edges: of the sum of the cut gaps, t_1, t_2, … in 2^-14 nat with a pad of n0 words, at 2^shift logit units a nat; of the
number of gaps above the cut, k_1, k_2, …, each a limit of k · (1 + n / span) among n words, the quotient rounded down (farLimit). A last class of each has no edge. -/
structure Classes where
  (number shift pad span : ℕ)
  (sums fars : List ℕ)
  /-- Whether the score also tells if the gap of the last counted word is within the rule's limit for it (ReplyRule.endLimit). -/
  ends : Bool := false
  /-- The costs of words, if the score also tells which budget the reply keeps, and these budgets, each as "once" and "perWord" of a price
  list. A last class has no budget, and a reply of best words only keeps every budget. The list's own once and perWord are not used by the score: each price class puts its own budget in their place (pricesAt). -/
  prices : Option PriceList := none
  budgets : List (ℕ × ℕ) := []

end FlashProve
