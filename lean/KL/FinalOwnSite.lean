-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalOwnSite.lean: a kit under another provider on the same plans. -/
import KL.FinalKits
noncomputable section
namespace KL.Final.Site
variable (site : Site)
/-- Any provider of these rooms on the same plans and first rooms: its tables, end tokens, places and picks are its own. -/
def Other : Type := {other : site.rooms.Provider // other.plans = site.provider.plans ∧ other.first = site.provider.first}
variable (other : site.Other)
def staffOf : site.rooms.Staff := { other.1.toStaff with plans := site.provider.plans, first := site.provider.first, accepted := site.provider.accepted, meets := by obtain ⟨P, a, -⟩ := other; dsimp only; rw [← a]; exact P.meets }
theorem staffOf_eq : site.staffOf other = other.1.toStaff := by
  obtain ⟨_, ⟨⟨⟩⟩, _⟩ := site; obtain ⟨⟨⟨⟩⟩, a, b⟩ := other; cases a; cases b; rfl
/-- The same rooms and budget under that provider. -/
abbrev runBy : Site := ⟨site.rooms, { other.1 with toStaff := site.staffOf other, picks := by rw [staffOf_eq]; exact other.1.picks }, site.budget⟩
end KL.Final.Site
