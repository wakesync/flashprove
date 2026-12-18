-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The twin of Protocol/Long/Pieces. -/
import Direct.Twins.Schedule
import Protocol.Long.Pieces
noncomputable section
namespace Readable.Direct
open Model Long
instance : Plain KL.Ten.Join := {}
instance : Plain KL.Ten.Longer := {}
instance : Plain KL.Every.Widths := {}
instance : Plain KL.Every.Plan := {}
twin_structure Tiles Shared
twin Tiles.spread Tiles.gathered firstTiles tiles scoresUnder joinedPiece Long.shared attendByHeads Long.attention
end Readable.Direct
