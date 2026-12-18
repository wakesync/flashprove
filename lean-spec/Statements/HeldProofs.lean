-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.PublishedMasters
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ENNReal Classical
namespace Statements

/-! **Algorithms with recorded draws.** An algorithm _with recorded draws_ makes the same queries and random draws as the given one, and returns its result together with the numbers drawn, in order. -/
def RandomizedAlgorithm.withDraws {α : Type} :
    RandomizedAlgorithm α → RandomizedAlgorithm (α × List ℕ)
  | .done result => .done (result, [])
  | .query input next => .query input fun answer => (next answer).withDraws
  | .sample bound next => .sample bound fun draw => do
      let (result, later) ← (next draw).withDraws
      pure (result, draw.val :: later)

end Statements
