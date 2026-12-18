-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The twins of a page. -/
import Dyadic.MoreLists
import Direct.Slab
import Protocol.Table
noncomputable section
namespace Readable.Direct.Dy
inherit_structureD Table Placed Queried Copy
inheritD Table.places Table.chunks Table.rows Table.blocks Placed.blockAt chunksOf
end Readable.Direct.Dy
