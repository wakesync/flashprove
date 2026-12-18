-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The prover of a batch: tables that meet all constraints and serve the readers, and the readers' masks. -/
import Prover.Mind
import Prover.Offer
import Direct.BatchWeights
import Direct.Output
noncomputable section
namespace Readable.Direct
open KL Model Finset
variable [Setting]
section
variable [M : Outline] (Q : Seating.V)
/-- The arrays are a reader's in the witness's list x(reader, array, entry). -/
def Rolled (x : Values) (a : Arrays) : Prop := ∃ j ≤ requests.V Q * (42 + verdicts), ∀ k, ∀ q ∈ (ownArrays.V Q)[k]?,
  ∀ l, In l (tops q.2.shape) → x [j, k, KL.flat (tops q.2.shape) l] = a q.1 l
/-- The mask of the value that this holder receives, by the notes on its slot; numbers is the tape by slot and index. -/
def maskAt (numbers : ℕ → ℕ → F) (holder slot : ℕ) (names : List ℕ) : F := let x := Setting.future [holder, slot, 0]
  Q.received (x[3]! ≠ 0) slot names fun c i => numbers (2 * x[0]! + 2) (x[1]! + x[2]! * c + i)
def maskOf (own : String → Own) (numbers : ℕ → ℕ → F) (mine : Holder) : F := (["number", "reveal"].map fun name =>
  let n := (own name).number; ∑ s ∈ range M.slots, overAll (sizes Q.names) fun is =>
    mine n [Readable.volume Q.names * s + flat.V Q.names is] * maskAt Q numbers n s is).sum
end
section
variable [Outline] (Q : Seating.V) (Z : Leaves F → Tabs F → Prop) (plans : List Planned.V)
structure Fulfils (σ : Leaves F) (θ : Tabs F) : Prop where
  (stocks : Z σ θ) (met : ∀ x ∈ plans, x.Met θ true)
  filled : ∀ y ∈ closings plans, (∃ P, θ y.id = y.toGrid.fill P) ∧ y.toGrid.Dark θ
  told : ∀ x ∈ plans, ∀ o ∈ x.outputs, ∀ own a, Output.fits.V Q o own → Rolled Q (σ 14) a → o.Told Q θ a
def tablesFor (σ : Leaves F) : Tabs F := Offer.pick σ Offer.joined (Fulfils Q Z plans σ)
def Mind.tabled (m : Mind) : Mind := { m with get := Function.update m.get "table" fun id h => tablesFor Q Z plans h.leaves id }
end
abbrev inStock [Model] (oracles : List ℕ) (σ : Leaves F) (θ : Tabs F) := Stocks oracles θ (σ wts) (σ guardWts)
abbrev Mind.withTables [Model] (Q : Seating.V) (oracles : List ℕ) := Mind.tabled Q (inStock oracles)
end Readable.Direct
