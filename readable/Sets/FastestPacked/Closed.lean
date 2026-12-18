-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- plan fastest-packed
import Proofs.Family.IsPublished
import Proofs.Family.Expand
theorem Sets.FastestPacked.closed : Readable.IsPublished .fastestPacked Sets.FastestPacked.rooms := Statements.Published.isPublished _ (.refl _)
