-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The twins of a page. -/
import Direct.Twins.Tiles
import Direct.Twins.Sets
import Protocol.Hiding.Tests
noncomputable section
namespace Readable.Direct
open Menu
instance : Plain Chunk := {}
@[den] theorem den_ixSum [Setting] {ω} {l : List Ix} {m} (h : den ω l m) : den ω l.sum m.sum := by
  induction h; exacts [den_num, den_ixAdd ‹_› ‹_›]
twin tileMarks Chunk.claimLeaves Chunk.marked allWords liveTiles testTiles testPages weightsFor testZero testLabels bitTests testWords firstTests lastTests
end Readable.Direct
