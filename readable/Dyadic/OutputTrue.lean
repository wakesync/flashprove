-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- What a private output says. -/
import Dyadic.Ledger
import Dyadic.Twins.Head
noncomputable section
namespace Readable.Direct.Dy
open Readable.Model Model
variable [Setting] [M : Bfloat]
/-- **What an output says**: at the holder's request each part is the holder's own array. Requests go by slot and names. -/
def _root_.Readable.Direct.Dy.Model.Output.V.True (o : Output.V) (names : Axes) (θ : Tabs F) (own : String → Values) : Prop :=
  ∀ p ∈ o.parts, ∀ η, InRange η → Vanishes (sumOn (names ++ [o.slots]) (fun ξ =>
    own o.holder [Readable.volume names * (o.first + ξ o.slots) + index names ξ] *
      ((if p.2.1 = 0 then sumOn (o.groups.headD ([Model.card].diff names)) (p.2.2.val θ) else p.2.2.val θ) ξ -
        own p.1 ((o.groups.take p.2.1).map (index · ξ)))) η)
structure _root_.Readable.Direct.Dy.Model.Output.V.Good (o : Output.V) (names : Axes) : Prop where
  (parts : ∀ p ∈ o.parts, p.2.2.Good ∧ p.2.1 ≤ o.groups.length) (groups : o.groups.length ≤ 2)
  (axes : Proper (o.slots :: names ++ o.groups.flatten)) (slots : o.first + o.slots.size ≤ M.slots)
def Both.own (x : Both) (key : String) : Values := fun l => x.W ⟨.own, 0, key⟩ l
end Readable.Direct.Dy
