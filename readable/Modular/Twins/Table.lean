-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The twins of a page. -/
import Modular.MoreLists
import Direct.Slab
import Protocol.Table
noncomputable section
namespace Readable.Direct.Mod
inherit_structureM Table Placed Queried Copy
inheritM Table.places Table.chunks Table.rows Table.blocks Placed.blockAt chunksOf
end Readable.Direct.Mod
