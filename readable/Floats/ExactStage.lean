-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- A stage with exact constraints, for soundness. -/
import Floats.Wide
noncomputable section
namespace Readable.Direct
open Stand List
attribute [local instance] strictWalk
variable [Setting] {lo : ℕ → Prop} {K : ℕ → Prop} {γ : Ghost} {s : Floats.V} {d : Descent.V} {w : All}
/-- **A stage.** -/
theorem AtRest.stage [Unclassed] (h : AtRest lo K γ s d w) (far : Distant) {x : Due.V} {ref after named} (R : Refs K γ w x.closing x.laid ref) (fine : x.Fine lo d w)
    (sub : weightsOf x.named ⊆ weightsOf named) (bits : ∀ Ω i, x.stays i → ∀ l, Bit (ref Ω i l)) (G : _ → Tabs F → Prop)
    (inner : ∀ γ w₁ d₁ A d w, Inside γ w₁ d₁ A d w → Goes after d w fun b => Inside γ w₁ d₁ (A ∧ G b γ.θ)) :
    wp (exactPlain.V x after () []) (s, d, w) fun y p => ∃ γ' Ω, p.2.1.commitments = d.commitments ∧
      AtRest lo (fun i => x.stays i ∨ (d.commitments i).isSome) γ' p.1 p.2.1 p.2.2 ∧ Crossed lo γ w x.closing x.laid (ref Ω) Ω γ' p.2.2 ∧
      y.1 = p.2.2.1.copies.filter (·.source.isSome) ∧ (∀ k ∈ y.1, ∀ t ∈ k.source, t ∈ x.closing) ∧
      (∀ z ∈ p.1.carried, (z ∈ s.carried ∨ z.x ∈ x.named) ∧ ∀ t ∈ x.closing, t.id ∉ z.x.reads) ∧
      (γ'.Holds p.2.2 (p.2.1.owed γ'.θ) → Limbed named γ'.θ → p.1.Owes (up named γ'.θ) γ'.μ →
        Back γ (d.owed γ.θ) w x.closing (ref Ω) γ'.θ ∧ (∀ a ∈ x.rules, a.Zero γ'.θ) ∧ (∀ a ∈ x.exact, ∀ η, InRange η → a.val (up named γ'.θ) η = 0) ∧
        G y.2.1.1 γ'.θ ∧ s.Owes (up named γ'.θ) γ.μ) := by
  let _ := checks
  refine wp_mono (h.riders ▸ h.wide far R { fine with held := rfl } sub bits lasting_nil (forall_mem_nil _) (fun _ _ _ => True) (fun b θ _ => G b θ) (r := 0)
    (fun _ _ _ _ I => ?_) (does_plain _)) fun y p ⟨γ', Ω, _, _, S, _, _, k⟩ => ⟨γ', Ω, S.same, S.rest, by simpa [fine.held] using S.crossed,
      S.copies, S.sources, S.carried, fun a b c => ?_⟩
  · rw [add_zero] at I ⊢
    exact (inner _ _ _ _ _ _ (astride_zero.1 I)).mono fun _ _ _ J => let ⟨γ₂, l, _, u⟩ := (astride_zero.2 J).anew; ⟨γ₂, l, J.near, trivial, u⟩
  have := k (by
    cases e : y.2.1.2; · simpa using a
    simpa [LateSum.V.pending, show LateSum.V.cells _ = [] from (S.late _ e).1.1] using a) b c fun _ _ => ⟨forall_mem_nil _, trivial⟩
  simp only [add_zero] at this; exact this.imp_right (.imp_right (.imp_right (.imp_right And.left)))
end Readable.Direct
