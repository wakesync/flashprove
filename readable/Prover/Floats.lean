-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The prover's tables in a batch in bf16. -/
import Floats.Refs
import Floats.Leafy
import Prover.Offer
noncomputable section
open scoped Classical
namespace Readable.Direct
open KL List
variable [Setting]
/-- All tables, by the witness. -/
def Mind.tablesBy (P : Leaves F → Tabs F → Prop) (m : Mind) : Mind :=
  { m with get := Function.update m.get "table" fun id h => Offer.pick h.leaves Offer.joined (P h.leaves) id }
def _root_.Readable.Table.V.Neat (t : Table.V) (θ : Tabs F) : Prop :=
  clip (t.slab.shape cardCount) (θ t.id) = θ t.id ∧ t.Clean θ ∧ ∀ l, Bit (θ t.id l)
section
variable (more : List Table.V) (exact : List Dy.Tensor.V) (named : List Dy.Atom.V)
/-- T keeps what the exact constraints read of θ, and its further tables meet these. -/
def Extends (θ T : Tabs F) : Prop := (∀ a ∈ exact, ∀ i ∈ Dy.Tensor.reads.V a, i ∉ more.map (·.id) → T i = θ i) ∧
  (∀ t ∈ more, t.Neat T) ∧ ∀ a ∈ exact, ∀ η, InRange η → a.val (up named T) η = 0
def Mind.seconds (m : Mind) : Mind :=
  let table id h := if id ∈ more.map (·.id) then
    Offer.pick h.leaves Offer.joined (Extends more exact named (m.get "table" · h)) id else m.get "table" id h
  { m with get := Function.update m.get "table" table }
end
namespace Dy
@[denD] theorem den_seconds {ω} {a : List Table × List Tensor × List Atom} {b} :
    den ω a b → den ω (hint "second tables" a) (V.ghost (Mind.seconds b.1 b.2.1 b.2.2)) := fun _ => den_hint
/-- The function's tables meet all constraints. -/
structure Filled [Bfloat] (first : ℕ) (all : List Bfloat.Site.V) (named : List Atom.V) (integers : List ℕ)
    (plans : List Bfloat.Plan.V) (θ : Tabs Direct.F) : Prop where
  (bits : ∀ i l, l.length = 5 → Direct.Bit (θ i l)) (neat : ∀ y ∈ closings plans, y.toGrid.table.Neat θ)
  (met : ∀ x ∈ plans, x.Met (up named θ) true) (grids : Grids first all (up named θ)) (limbed : Limbed named θ)
  (short : ∀ a ∈ named, a.carried → a.Short (up named θ)) (whole : ∀ i ∈ integers, tabsP (up named θ) i = θ i)
end Dy
end Readable.Direct
