-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Masks and operands over G. -/
import Prover.Third.Mind
import Third.Bracket
import Prover.LateMasks
noncomputable section
namespace Readable.Direct.Thd
namespace Sumcheck
open KL Finset Readable.Chain Chain
open Classical in
/-- The prover's masks. -/
def _root_.Readable.Chain.Third.V.pairs [Setting] (G : Third.V) (h : Hid) : Values :=
  fun l => if InBox l [G.masks] then h.pair (lateKey G.poolTable.id (l.headD 0)) else 0
@[denT] theorem den_masks [Setting] {ω} {a : Chain.Third} {b} : den ω a b →
    den ω (hint "masks" a) (V.ghost (·.set "secret" b.key b.pairs)) :=
  fun _ => den_hint
end Sumcheck
variable [Setting]
abbrev Load (α := F) := Tabs Direct.F → α
abbrev Operands := ℕ → Load Values
/-- The prover computes operands from its tables. -/
def V.operands (y : ℕ → Operands) : V Unit :=
  V.think fun m => { m with third := Mind.operands m.third fun n i h => y n i (m.get "table" · h) }
end Readable.Direct.Thd
