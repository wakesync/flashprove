-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Bridge.Names
import Proofs.Bridge.JointProvers
import Statements.Surface.Code.JointBoxes
import Statements.Surface.Code.RustBox
/-! The names and black boxes of the page are those of which Readable.IsPublished speaks. -/
open Statements
theorem Readable.boxesOfThePage : Function.Bijective Surface.ProtocolName.old ∧ ∀ files (n : Surface.ProtocolName), n.spec = n.old.claim.spec ∧
    Surface.publishedProtocols files n = ((publishedProtocols files).protocol n.old).slim ∧ (∀ i layout key C C' π, Surface.explicitVerifier files n i layout key C C' π = explicitSlotVerifier files n.old false i layout key C (π.old C')) ∧
    Surface.sameWeightsProtocols files n = (sameWeightsProtocols files n.old).slim ∧ (∀ C M r π part, Surface.sameWeightsVerifier files n C M r π part = sameWeightsVerifier files n.old false C M r (π.old M part.1) part.2) ∧
    Surface.rustVerifier files n = ⟨fun i keys layout C C' π => (rustVerifier files).batch n.old i keys layout C (π.old C'), fun i keys role => (rustVerifier files).commit n.old i keys role.flag,
      fun keys C M r π part => (rustVerifier files).sameWeights n.old keys C M r (π.old M part.1) part.2⟩ :=
  ⟨⟨fun a b e => a.new_old.symm.trans (e ▸ b.new_old), fun n => let ⟨m, e⟩ := Surface.ProtocolName.old_onto n; ⟨m, by first | exact e | exact e.symm⟩⟩, fun _ n => ⟨n.spec_eq, rfl, fun _ _ _ _ _ _ => rfl, rfl, fun _ _ _ _ _ => rfl, rfl⟩⟩
/-- The provers in groups, and the groups. -/
theorem Readable.groupsOfThePage (files) {last} (n : Fin (last + 1) → Surface.ProtocolName) (b number) :
    (Surface.ProtocolName.RunTogether n b ↔ Published.RunTogether (fun i => (n i).old) fun i => (b i).chosen) ∧
    (Surface.ProtocolName.RunLinked n b number ↔ PublishedSameWeights.RunTogether (fun i => (n i).old) (fun i => (b i).chosen) number) ∧
    (∀ s J, J ∈ (Surface.jointProvers files n).on s ↔ ∃ x ∈ (publishedProtocols files).jointProvers (fun i => (n i).old) s, J = x.slim) ∧
    (∀ s H, H ∈ (Surface.linkedProvers files n number).on s ↔ ∃ x ∈ (linkedProvers files (fun i => (n i).old) number).on s, H = x.slim) ∧
    ∀ H ∈ (Surface.restrictedProvers files (n 0)).provers, ∃ x ∈ (restrictedProvers files (n 0).old).pairs, H.toProvers = x.1.trim ∧ H.Provable = x.2 :=
  ⟨Bridge.together_iff, Bridge.linked_iff, fun _ _ => .rfl, fun _ _ => .rfl, fun _ ⟨x, m, e⟩ => ⟨x, m, e ▸ rfl, e ▸ rfl⟩⟩
