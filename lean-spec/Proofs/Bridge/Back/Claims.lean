-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Bridge.Blind
import Proofs.Bridge.ClaimsAlike
/-! The earlier statements on claims follow from those of the page. -/
set_option autoImplicit false
namespace Statements
open Bridge Surface

theorem Back.publishedSecretsAreMembers : New.publishedSecretsAreMembers → Stated.publishedSecretsAreMembers := members_iff.1
theorem Back.publishedBlocksShareValidRequest : New.publishedBlocksShareValidRequest → Stated.publishedBlocksShareValidRequest := blocks_iff.1
theorem Back.publishedSublayerTypesShareValidRequest : New.publishedSublayerTypesShareValidRequest → Stated.publishedSublayerTypesShareValidRequest := sublayers_iff.1
theorem Back.publishedWeightsAreFew : New.publishedWeightsAreFew → Stated.publishedWeightsAreFew := few_iff.1
theorem Back.publishedClassIsTheSample : New.publishedClassIsTheSample → Stated.publishedClassIsTheSample := sample_iff.1
theorem Back.publishedClassesAreOfFiles (k : New.publishedClassesAreOfFiles) : Stated.publishedClassesAreOfFiles := all_names.2 fun n => by
  have := (k n.claim.className).2
  rw [class_eq, ← n.digest_eq] at this
  exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2.1⟩
theorem Back.publishedRequestsFollowClaims (k : New.publishedRequestsFollowClaims) (k' : New.publishedClassesAreOfFiles) :
    Stated.publishedRequestsFollowClaims := fun files => all_names.2 fun n => by
  have a := k files n; have b := (k' n.claim.className).2
  unfold Surface.publishedProtocols at a; rw [← n.sizes_eq] at a; rw [class_eq] at b
  obtain ⟨D, shapes, x, y, z⟩ := a
  exact ⟨⟨D, shapes, x.1, forms_old _ (Statements.Bridge.blind files _) y, z⟩, b.2.2.2.2⟩
/-- Read off the tables. -/
theorem Back.publishedClaimsAreNotEmpty : Stated.publishedClaimsAreNotEmpty := by
  refine ⟨fun n => by cases n <;> exact ⟨nofun, by decide, by decide⟩, fun names links m => ?_⟩
  simp only [Published.together, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at m
  rcases m with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨nofun, fun n _ => by cases n <;> decide⟩
end Statements
