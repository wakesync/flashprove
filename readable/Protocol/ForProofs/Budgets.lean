-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The budgets of a key. -/
import Protocol.Key
namespace Readable
open KL List

def Counts.toil (c : Counts) : ℕ := c.effort + c.strings + c.moves
def Key.batches (K : Key) : ℕ := if K.strings = [] then 2 ^ 12 else 2 ^ 13
/-- **The budgets**: hash calls, risks, and the places that random columns hide,
for a link and 2 ^ 13 batches a copy, or 2 ^ 12 twins. -/
def Key.small (K : Key) : Bool :=
  let W := K.weights; let G := K.safeguard; let b := K.batch.counts
  let all := [W.commit, W.link, G.commit, G.link, K.batch].map (·.counts)
  (∀ c ∈ all, c.moves ≤ 2 ^ 23 ∧ c.asks + c.strings ≤ 2 ^ 43) ∧ (all.map (·.spent)).sum + 2 ^ 67 ≤ 23 * 2 ^ 76 ∧
  (all.dropLast.map (·.toil)).sum ≤ 7 * 2 ^ 44 ∧ b.toil < 2 ^ 51 ∧ (K.strings.map (·.2)).sum ≤ 2 ^ 40 ∧ 0 < K.slots ∧
  K.slots ≤ 2 ^ 24 ∧
  0 < b.first ∧ ∀ C ∈ [W, G], C.commit.counts.second + C.link.counts.second = 0 ∧ 0 < C.link.counts.first ∧
    K.batches * max b.first b.second + C.commit.counts.first + W.link.counts.first + G.link.counts.first + 16 ≤ C.skipped
end Readable
