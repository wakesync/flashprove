-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Earlier.Twins

/-! Numbers that are read off the claims. -/

namespace Proofs.Numbers
open Statements
theorem groups : ∀ g ∈ Published.together, 0 < g.1.length ∧ ∀ n ∈ g.1, g.2 ≤ n.claim.bound.links := by decide +kernel
theorem proofs (n : PublishedSameWeights) : 1 ≤ n.claim.proofs := by cases n <;> decide
end Proofs.Numbers
