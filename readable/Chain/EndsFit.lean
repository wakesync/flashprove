-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The function that a batch of long requests proves, and what its outputs say of dyadic tables. -/
import Chain.Said
import Chain.HeldRules
import Dyadic.Ends
noncomputable section
namespace Readable.Chain
open KL KL.Spec Direct Direct.Dy
variable [M : Far]
def far : KL.Far.Whole := ⟨M.frame, M.setting, whole.blocks, whole.entries, M.piece, M.cards, clients, M.terms.rows / 32, M.terms.toManner, M.packed⟩
class Lengthy : Prop extends Dy.Short where
  (ok : far.ok) (flat : M.packed = false) (seats : far.B = slotted) (terms : far.ends.toTerms = M.terms) (near : Dy.Slotted)
attribute [instance] Lengthy.near
variable [Setting] (y : Dy.Model.Output.V)
def SaidBy (x : Dy.Both) : Prop := ∀ p ∈ y.parts, ∀ η, InRange η →
  Vanishes (lack (x.own y.holder) (x.own p.1) (p.2.2.val x.θ) y.first y.groups.flatten p.2.1 η)
def SayableBy : Prop := Tellable y.holder y.slots y.groups (y.parts.map fun p => (p.1, p.2.1)) ∧ ∀ p ∈ y.parts, p.2.2.Good
end Readable.Chain
