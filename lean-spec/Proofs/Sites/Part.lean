-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Earlier.Together

/-! One service's part of a view, where an ask gets the openings of all slots. -/

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements

def ServiceView.partBelow {ι : Type} [DecidableEq ι]
    {P : ι → HolographicProtocol}
    (view : ServiceView (jointInterface P)) (i : ι) :
    ServiceView (P i).interface.withRenewals :=
  let turns := view.batches.map (·.1.1)
  { commitment := (view.published i).1
    published := (view.published i).2
    batches := view.batches.filterMap fun (⟨i', mode⟩, shown) =>
      if h : i' = i then some (h ▸ mode, shown) else none
    asks := view.asks.filterMap fun (turn, asked) =>
      if turns[turn]? = some i
      then some ((turns.take turn).count i, asked) else none }

end Statements
