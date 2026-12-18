-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The twins of a page. -/
import Direct.Twins.Wholes
import Protocol.Rows
noncomputable section
namespace Readable.Direct
@[den] theorem den_requireRising [Setting] {ω all} : den ω (requireRising all) (V.require (rising all)) := by
  intro ω' _ s st a s' k last result means run go
  unfold requireRising at run; unfold V.require
  split at run
  · obtain ⟨y, -, e⟩ := List.any_eq_true.1 ‹_›
    cases run; rw [if_pos (eq_of_beq e ▸ y.2)]; exact go _ le_rfl _ _ rfl means
  · split at run <;> cases run
    rw [if_pos ‹_›]; exact go _ le_rfl _ _ rfl { means with }
twin_structure TwoRows
twin_page Protocol.Rows
end Readable.Direct
