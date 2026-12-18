-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedRootHidden.lean: zero knowledge of the kits under one root whose batches hash a tag, up to the queries that indexer and pasting add. -/
import KL.KeyedRootGrove
import KL.KeyedRootHides
import KL.KeyedRootSlot
noncomputable section
namespace KL.Keyed.Tree
open KL.Klv KL.Final FlashProve FlashProve.Compiler VerifiableInference
open CommitAndProve.Preprocessing (ZeroKnowledge renewing)
open scoped ENNReal Classical
variable {T : Tree}
/-- The weights of a rule have the tensors of the rows. -/
theorem Rule.paired (rule : T.Rule) (rows : T.Model) : T.Of rows (rule.weights rows) := fun kit => ofTheRoot_ofEqual (T.under.taken kit) <| by
  have equal {setup base g} (t : Bound setup base g) (no : g = false) {y} (z : t.Hand y) : Bond.Equal t.root.pairs y.2.1.1 z.rows := by subst no; exact z.equal.2
  have := equal _ (T.twins kit).2.2 (rule.hand rows (T.twinOf kit))
  rw [rule.rows] at this; rw [(T.checks kit).1]
  have own (i) : ((rule.weights rows).1 i).1 = (((rule.weights rows).1 kit).at (T.under.room kit)).1 := ((rule.weights rows).2 i).trans ((rule.weights rows).2 kit).symm
  exact own _ ▸ this
end KL.Keyed.Tree
