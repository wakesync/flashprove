-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- How public tensors on positions are read at a request's own positions. -/
import Direct.Twins.Seating
import Direct.Relation
noncomputable section
namespace Readable.Direct
open KL KL.Spec Model Function
variable [Setting] [M : Outline] [P : Packing] (L : Starts)
/-- The first span of the request, and the indices with the span counted from it. -/
def firstSpan (η : Place) : ℕ := slotBatch.first L (η card) (η slot) (η span)
def seat (η : Place) : Place := update η span (η span - firstSpan L η)
structure Placing (Q : Seating.V) : Prop where
  byPosition {y A φ} : Shows y A φ → (∀ v ∈ A, stem v.name ≠ stem "listed_span") → ∀ θ, Has (Q.byPosition y) θ (φ ∘ seat L)
  once {y φ} : Shows y position φ → Makes (Q.once (Q.byPosition y)) (∀ θ, Has · θ (φ ∘ seat L))
  foreign {y ψ n} : let tile := axis "tile" n; let keys := axis "keyspan" M.spans; Shows y [tile, span, keys] ψ →
    Makes (Q.foreign y [tile] keys) (∀ θ, Has · θ (sumOn [span, keys] fun η => ψ η * if η keys < firstSpan L η then 1 else 0))
theorem placing_alone (flat : P.packed = false) : Placing L alone.V := by
  have s : seat L = id := by funext η; simp [seat, firstSpan, Batch.first, flat]
  refine ⟨fun h _ => s ▸ h.2, fun h => .pure (s ▸ h.2), fun _ => .pure fun θ => ?_⟩
  have h : Has 0 θ _ := Has.number (c := (0 : ℕ)) (by simp)
  simpa [firstSpan, Batch.first, flat, sumOn] using h
end Readable.Direct
