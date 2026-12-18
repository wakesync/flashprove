-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Where a copy comes from. -/
import Mixed.Lodged
namespace Readable
open Direct List
variable [Setting]
/-- k copies a table of the stage, or a tenant. -/
def Copy.V.From (k : Copy.V) (q : Queries.V) (stage : ℕ) : Prop := k.Of q.toFolded.tables q.g stage ∨ ∃ (X : House.V) (x : Tenant.V) (d : Queried.V) (m : ℕ) (y : Tenant.V),
  X.Built ∧ X.outer = 1 ∧ (X.toTable.hashed = false ∧ X.ownWords = false) ∧ x ∈ X.tenants ∧ d.table ∈ q.toFolded.tables ∧ d.table.toTable = X.toTable ∧ d.stage = stage ∧ x.Copied X q d m k y
theorem Copy.V.From.same {k : Copy.V} {q stage} (h : k.From q stage) : k.pieces.id = k.whole.id ∧ ∀ t ∈ k.source, ∀ d ∈ k.queried, d.table.toTable.id = t.id := by
  obtain O | ⟨X, x, d, m, y, -, -, -, -, -, -, -, C⟩ := h
  · obtain ⟨_, -, e, -⟩ := O.pieces
    exact ⟨by rw [e], fun t m d u => congrArg Table.V.id (mem_singleton.1 ((O.own t m).1 ▸ mem_map_of_mem (f := fun d : Queried.V => d.table.toTable) u))⟩
  · refine ⟨by rw [C.whole.1], fun t m d u => ?_⟩
    rw [C.queried, mem_singleton] at u; rw [C.source] at m; split at m <;> cases m; rw [u]
end Readable
