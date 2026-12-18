-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Direct.RealizesTwins
import Proofs.Family.Built

/-! The twins of the published protocols. -/
noncomputable section
open scoped Classical
set_option maxRecDepth 100000
namespace Statements.Published
open Readable Sets
variable (files : AuxiliaryFiles) (n : Published)
theorem hasRoot [x : n.Expands] : n.family.HasRoot n.family.root n.family.proofs := x.root
theorem total [n.Expands] (m : n ∉ restricted) : (n.built files).closed.Whole := (n.built files).whole (n.kind.1 m)
theorem first_eq : n.rooms.2 0 = n.family.room 0 := by cases n <;> rfl
def expandedTwin [n.Expands] : ExpandedTwin (n.rooms.2 0) files.circuits := n.first_eq ▸ (n.built files).expandedTwin n.hasRoot (n ∈ restricted) (n.total files)
theorem twin_eq [n.Expands] (claim) : (n.expandedTwin files).protocol claim = ((n.built files).expandedTwin n.hasRoot (n ∈ restricted) (n.total files)).protocol claim := by
  have k {a b : Room} (e : a = b) (x : ExpandedTwin b files.circuits) : (e ▸ x : ExpandedTwin a _).protocol claim = x.protocol claim := by cases e; rfl
  exact k n.first_eq _
/-- All rooms write the twin of the first. -/
theorem twinning [x : n.Expands] (i) (files) : (n.family.room i).twinning files = (n.family.room 0).twinning files :=
  (n.family.formed x.keys files).2.2 i
end Statements.Published
