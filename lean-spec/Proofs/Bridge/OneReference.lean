-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Family.PublishedLinked
import Statements.Code.LinkedBoxes
/-! One reference serves all safeguards. -/
noncomputable section
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
open Statements Proofs Proofs.Front
namespace Proofs.Linked
variable {n : ℕ}
def OneReference (P T : Fin (n + 1) → HolographicProtocol) (number : Fin (n + 1) → ForBoth ℕ) (provers : Set ((∀ i, (P i).Secrets) × (T 0).Safeguard) → Set (LinkedProvers P T)) : Prop :=
  ∀ i w, ∃ m, ∀ g : ∀ j, Option (P j).Safeguard, Set.InjOn (number · |>.safeguard) {j | (g j).isSome} → ∃ x, (provers {(x, m)}).Nonempty ∧ (x i).weights = w ∧ ∀ j, ∀ own ∈ g j, (x j).safeguard = own
theorem OneReference.moved {P P' T T' : Fin (n + 1) → HolographicProtocol} {a : P = P'} {b : T = T'} {number f} (k : OneReference P' T' number f) : OneReference P T number (moved a b f) := by subst a b; exact k
theorem oneReference {s : Fin (n + 1) → Seated} {number chosen} (k : Facts s number chosen) : OneReference (s · |>.iop) (s · |>.comparison) number (provers s number) := fun i w => by
  obtain ⟨y, m, f₀, ⟨h₀, -⟩, -, e₀⟩ := exist_with k ⊥ i w nofun (fun _ => none) nofun
  refine ⟨m, fun g single => ?_⟩
  obtain ⟨x, m', f, ⟨h, a⟩, -, e⟩ := exist_with k ⊥ i w nofun g single
  refine ⟨x, ⟨_, f, rfl, ⟨_, rfl⟩, ?_⟩, a⟩
  rintro _ rfl
  refine ⟨h.1, h.2.1, fun j => ?_⟩
  have := h₀.2.2 j
  unfold SameWeightsVerifierDescription.Matches at this ⊢
  rw [show arrayOf (x j).1.1 = arrayOf (y j).1.1 from (e j).trans (e₀ j).symm]; exact this
end Proofs.Linked
def Statements.Bridge.OneReference : Prop := ∀ (files last) (name : Fin (last + 1) → PublishedSameWeights) (chosen number), PublishedSameWeights.RunTogether name chosen number →
    Linked.OneReference (fun i => ((publishedProtocols files).protocol (name i).claim.served).iop) (fun i => (sameWeightsProtocols files (name i)).iop) number (linkedProvers files name number).on
theorem Statements.Bridge.oneReference : Bridge.OneReference := fun files last name chosen number k => by
  letI : Aux := ⟨files⟩
  unfold linkedProvers linkedAt RealizedTwins.linked; dsimp only
  exact (Linked.oneReference (facts k)).moved
