-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The states of a batch between stages and behind root A, for soundness. -/
import Direct.Ground
import Direct.StagePage
import Direct.Descent
import Direct.Twins.RunStage
import Direct.Reference
import Direct.CopiesRuled
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable.Direct
open Stand
variable [Setting]
/-- The constraints of a table hold, and its whole tensors are small. -/
def _root_.Readable.Ruled.V.Obeyed (z : Ruled.V) (θ : Tabs F) : Prop := ∀ η, InRange η → z.toGrid.live η → z.Met θ false η
structure _root_.Readable.Ruled.V.Shaped (z : Ruled.V) : Prop where
  (rules : ∀ a ∈ z.rules, a.Sound) (sized : Fitted (Grid.sized.V z.toGrid)) (wholes : ∀ a ∈ z.wholes, a.1.Good)
  under : ∀ a ∈ z.rules, z.toGrid.Under (among (Grid.sized.V z.toGrid) a.axes)
  dark : ∀ a ∈ z.wholes, ∀ θ η, InRange η → ¬z.toGrid.live η → a.1.val θ (a.1.axes.map η) = 0
abbrev Serves' (T : Values) (q μ Ω u) := Serving T (takeRows.V q) ((Registered.kept.V q).elim (pure ()) Kept.close.V) μ Ω u (Registered.tree.V q)
/-- Behind (γ, w₁, d₁), at the tables γ.θ: a true claim gives A. -/
structure Inside (γ : Ghost) (w₁ : All) (d₁ : Descent.V) (A : Prop) (d : Descent.V) (w : All) : Prop where
  (near : d₁.Near d) (fine : d.Fine) (serving : ∀ n, ∀ q ∈ d.commitments n, Serves' (γ.θ n) q γ.μ γ.Ω w₁.2) 
  (firm : Ground γ w₁ A d.readings w d.owed)
/-- What is fixed for a batch: its start, the references by the bits under the roots, and the premise of one setting. -/
structure Course where
  (γ : Ghost) (w : All) (Ref : Hashes → Tabs F) (One : Prop)
/-- Between stages. The roots hold H with the bits of Ω; only K is read, where tables are their references. -/
structure Course.Resting (X : Course) (Ω : Hashes) (H : List Hashed) (K : ℕ → Prop) (A : Prop) (d : Descent.V) (w : All) (γ : Ghost) : Prop where
  (later : X.w.2.Past X.γ.μ X.γ.Ω γ.μ γ.Ω w.2) (base : γ.base = X.γ.base) (fine : γ.Fine w) (between : Between γ w)
  roots : ∀ h ∈ H, w.Held h ∧ (γ.roots w).bits h = Ω.bits h
  refs : ∀ i, K i → i ≺ γ.base ∧ γ.θ i = X.Ref Ω i
  (terms : d.Fine) (alone : d.shared = []) (serving : ∀ n, ∀ q ∈ d.commitments n, K n ∧ Serves' (X.Ref Ω n) q X.γ.μ X.γ.Ω X.w.2)
  reads : ∀ t ∈ d.waiting ++ d.large, ∀ f ∈ t.factors, ∀ i ∈ f.1.reads, K i
  rows : ∀ i, i ≺ γ.base → ∀ y, w.1.Has i y → K i
  shaped : ∀ z ∈ d.copies, z.Shaped
  copies : X.One → ∀ θ, (∀ i, K i → θ i = X.Ref Ω i) → (∀ z ∈ d.copies, z.Obeyed θ) →
    (∀ R ∈ w.1.regionCopies, R.Viewed θ ∧ R.Clean θ) → ∀ k ∈ w.1.copies, k.source.isSome → k.pieces.Clean θ → k.Is w.last θ γ.ref
  holds : γ.Holds w (d.owed γ.θ) → X.One → A
def Course.Rest (X : Course) (Ω : Hashes) (H : List Hashed) (K : ℕ → Prop) (A : Prop) (d : Descent.V) (w : All) : Prop := ∃ γ, X.Resting Ω H K A d w γ
/-- What the caller of runStage owes. -/
structure Course.Closes (X : Course) (closing : List Ruled.V) (due : List Tensor.V) (stays : ℕ → Bool) : Prop where
  nodup : (ids closing).Nodup
  tables : ∀ y ∈ closing, y.Good ∧ y.InPlace ∧ y.toGrid.card.size = cardCount ∧ y.toGrid.table.Housable ∧ y.id ≺ X.γ.base ∧
    (∀ Ω, y.toGrid.table.Refers Ω (X.Ref Ω) ∧ (y.hashed = false → y.toGrid.Dark (X.Ref Ω))) ∧ ∀ i ∈ y.reads, i = y.id ∨ stays i
  due : ∀ a ∈ due, a.Fair ∧ ∀ i ∈ Tensor.reads.V a, i ≺ X.γ.base
  stays : ∀ i, stays i → i ≺ X.γ.base ∧ i ∉ ids closing
  forced : X.One → ∀ Ω, ∀ y ∈ closing, y.hashed = false → ∀ θ η, InRange η → y.toGrid.live η →
    (∀ i ∈ y.reads, i ≠ y.id → θ i = X.Ref Ω i) → y.AtPlace θ false η →
    ∀ j < y.toGrid.table.width, y.toGrid.at θ η j = y.toGrid.at (X.Ref Ω) η j
end Readable.Direct
