-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Family.LinkedPublic
import Proofs.Family.PublishedLinked
import Proofs.Stated.PublishedLinkedLater

/-! Later disclosure and published reference weights for the published protocols. -/
noncomputable section
set_option maxRecDepth 100000
open Proofs Statements
theorem Proofs.Linked.along_moved {n} (φ : ∀ P T : Fin (n + 1) → HolographicProtocol, (∀ i, (P i).Secrets → ProofRequest → Prop) → (Set ((∀ i, (P i).Secrets) × (T 0).Safeguard) → Set (LinkedProvers P T)) → Prop)
    {P P' : Fin (n + 1) → Σ P : HolographicProtocol, P.Secrets → ProofRequest → Prop} (e : P = P') {T T' a} {b : T = T'} {f} (k : φ (P' · |>.1) T' (P' · |>.2) f) : φ (P · |>.1) T (P · |>.2) (Linked.moved a b f) := by subst e b; exact k

attribute [local irreducible] publishedProtocols sameWeightsProtocols StatefulProver.Hides StatefulProver.QueryBound StatefulProver.possibleRuns decides HolographicProtocol.checkAll DeterministicAlgorithm.evaluate HolographicProtocol.DisclosedPass linkedProvers
theorem Proofs.Linked.published (files) {last name chosen number} (φ : ∀ P T : Fin (last + 1) → HolographicProtocol, (∀ i, (P i).Secrets → ProofRequest → Prop) → (Set ((∀ i, (P i).Secrets) × (T 0).Safeguard) → Set (LinkedProvers P T)) → Prop)
    (k : PublishedSameWeights.RunTogether name chosen number) (all : ∀ {s}, Facts s number chosen → φ (s · |>.iop) (s · |>.comparison) (fun i x => (s i).c.onTensors.IsValid (Front.weightsOf (s i).c.V x.1) (Front.safeguardOf (s i).c.V x.2)) (provers s number)) :
    let P i := (publishedProtocols files).protocol (name i).claim.served; φ (P · |>.iop) (fun i => (sameWeightsProtocols files (name i)).iop) (P · |>.IsValid) (linkedProvers files name number).on := by
  letI : Aux := ⟨files⟩
  unfold linkedProvers linkedAt RealizedTwins.linked; dsimp only
  exact along_moved φ (funext (validAt <| name ·)) (all (facts k))
theorem Bridged.publishedReferenceWeightsMayBePublic : delta% Stated.publishedReferenceWeightsMayBePublic := fun files _ _ chosen _ coins k =>
  ⟨fun H secrets => ⟨Linked.outcomes H secrets coins, Linked.bounds H secrets coins⟩, Linked.published files (Linked.Issues · · · chosen · coins) k (Linked.issues · coins)⟩
theorem Bridged.publishedLinkedProversDiscloseLater : delta% Stated.publishedLinkedProversDiscloseLater := fun files _ _ chosen _ k => by
  intro N P T index
  generalize e : (fun (_ : Linked.StepOf (P · |>.iop)) => _) = read
  obtain rfl : read = Linked.readStep := e ▸ funext fun | .inl (.inl _) | .inl (.inr _) | .inr _ => rfl
  exact Linked.published files (Linked.Opens · · · chosen ·) k Linked.opens
