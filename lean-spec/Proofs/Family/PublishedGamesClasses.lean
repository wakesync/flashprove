-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Family.BatchRows
import Proofs.Family.ClosedRunning
import Proofs.Stated.PublishedGamesClasses

/-! The theorems on members with several architectures, from their earlier forms. -/

open Proofs Statements

theorem Bridged.publishedBlocksShareValidRequest [∀ n : Published, n.Expands] : delta% Stated.publishedBlocksShareValidRequest := fun files n m =>
  (Bridged.publishedBlocksHaveSecrets files n m).imp_right fun ⟨g, key, r, s, k⟩ => ⟨g, key, r, Family.serves_eq.mpr s, k⟩
theorem Bridged.publishedSublayerTypesShareValidRequest [∀ n : Published, n.Expands] : delta% Stated.publishedSublayerTypesShareValidRequest := fun files n m =>
  let ⟨g, key, r, s, k⟩ := Bridged.publishedSublayerKindsHaveSecrets files n m; ⟨g, key, r, Family.serves_eq.mpr s, k⟩
