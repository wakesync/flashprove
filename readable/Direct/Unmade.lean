-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Public sums that give way to their parts. -/
import Direct.TensorNames
import Protocol.Copies
noncomputable section
namespace Readable
open Direct TermOf
twin unmade
theorem unmade_parts [Setting] {t : TermV} (h : t.Good) {least} : Parts (unmade.V t least) t := by
  unfold unmade.V; rw [List.map_eq_flatMap]
  exact (opened_parts h fun a x => .inr fun e => by simp [e] at x).flatMap fun y _ g =>
    (single_parts g (·.hasLink = true)).trans canonical_parts
end Readable
