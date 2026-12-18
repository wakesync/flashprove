-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The twins of a page. -/
import Direct.MoreLists
import Direct.Slab
import Direct.Twins.Words
import Protocol.Table
noncomputable section
namespace Readable.Direct
instance : Plain Readable.Form := {}
twin_structure Table
twin_structure RowValues
twin_structure Placed
twin_structure Folded
twin_structure PointOfU
twin_structure Queried
twin_structure Copy
twin_page Protocol.Table
variable [Setting]
def _root_.Readable.Table.V.slab (t : Table.V) (first := 0) : Slab := ⟨t.id, t.J1, t.A, t.J2, Table.rows.V t, first⟩
def _root_.Readable.Placed.V.slab (t : Placed.V) : Slab := t.toTable.slab t.first
end Readable.Direct
