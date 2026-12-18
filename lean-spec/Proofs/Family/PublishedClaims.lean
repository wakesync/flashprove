-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Family.Numbers
import Proofs.Family.Published

/-! The claims of the published protocols aren't empty. -/

open Proofs Statements in
theorem Bridged.publishedClaimsAreNotEmpty [∀ n : Statements.Published, n.Expands] : delta% Statements.Stated.publishedClaimsAreNotEmpty := by
  refine ⟨fun n => ?_, fun _ _ m => (Numbers.groups _ m).imp_left List.ne_nil_of_length_pos⟩
  cases n <;> exact ⟨nofun, by decide, by decide⟩
