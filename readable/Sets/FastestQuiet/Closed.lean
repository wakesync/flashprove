-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- plan fastest-quiet
import Proofs.Family.IsPublished
import Proofs.Family.Expand
theorem Sets.FastestQuiet.closed : Readable.IsPublished .fastestQuiet Sets.FastestQuiet.rooms := Statements.Published.isPublished _ (.refl _)
