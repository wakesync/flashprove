-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Bridge.Forms
import Proofs.Bridge.Levels
import Proofs.Bridge.Stated.Claims
import Proofs.Stated.Published
import Proofs.Stated.PublishedGames
import Proofs.Stated.PublishedGamesClasses
import Proofs.Stated.PublishedRequests
import Proofs.Stated.PublishedSample
import Proofs.Stated.PublishedSlots
/-! The statements on claims in the page's form and in the earlier one. -/
set_option autoImplicit false
namespace Statements.Bridge
open Surface (ProtocolName)

theorem all_names {φ : Published → Prop} : (∀ n, φ n) ↔ ∀ n : ProtocolName, φ n.old := ⟨fun k _ => k _, fun k n => n.old_new ▸ k n.new⟩

theorem members_iff : Surface.New.publishedSecretsAreMembers ↔ Stated.publishedSecretsAreMembers := by
  refine forall_congr' fun files => .trans (forall_congr' fun name => ?_) all_names.symm
  unfold Surface.publishedProtocols; rw [← name.restricted_iff]; rfl
theorem blocks_iff : Surface.New.publishedBlocksShareValidRequest ↔ Stated.publishedBlocksShareValidRequest := by
  refine forall_congr' fun files => .trans (forall_congr' fun name => ?_) all_names.symm
  refine imp_congr (by cases name <;> simp [ProtocolName.old, Published.withSeveralBlocks]) ?_
  unfold Surface.publishedProtocols; rfl
theorem sublayers_iff : Surface.New.publishedSublayerTypesShareValidRequest ↔ Stated.publishedSublayerTypesShareValidRequest := by
  refine forall_congr' fun files => .trans (forall_congr' fun name => ?_) all_names.symm
  unfold Surface.publishedProtocols; rw [← name.restricted_iff]; rfl
theorem few_iff : Surface.New.publishedWeightsAreFew ↔ Stated.publishedWeightsAreFew := by
  refine forall_congr' fun files => .trans (forall_congr' fun name => ?_) all_names.symm
  rfl
theorem sample_iff : Surface.New.publishedClassIsTheSample ↔ Stated.publishedClassIsTheSample :=
  ⟨fun k => List.forall_mem_cons.2 ⟨k, List.forall_mem_singleton.2 k⟩, fun k => k _ (.head _)⟩
theorem follow_of (k : Stated.publishedRequestsFollowClaims) : Surface.New.publishedRequestsFollowClaims := fun files name => by
  obtain ⟨⟨D, shapes, a, b, c⟩, -⟩ := k files name.old
  unfold Surface.publishedProtocols; rw [← name.sizes_eq]
  exact ⟨D, shapes, ⟨a, levels_listed name.claim.className (name.class_spec ▸ c.1)⟩, forms_slim _ b, c⟩
theorem class_eq (n : ProtocolName) : Surface.publishedClasses n.claim.className = ⟨n.old.claim.definition, n.old.claim.contents⟩ := by
  rw [← n.definition_eq, ← n.contents_eq]
theorem files_of (k : Stated.publishedClassesAreOfFiles) (k' : Stated.publishedRequestsFollowClaims) : Surface.New.publishedClassesAreOfFiles := fun c => by
  obtain ⟨n, rfl⟩ := c.onto
  obtain ⟨a, b, d, e⟩ := k n.old
  refine ⟨fun _ m u => u ▸ (class_eq m).symm, ?_⟩
  rw [class_eq, ← n.digest_eq]
  exact ⟨a, b, d, e, (k' (fun _ => none) n.old).2⟩
end Statements.Bridge
