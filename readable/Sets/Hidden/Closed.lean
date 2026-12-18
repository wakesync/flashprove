-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- plan hidden
import Proofs.Family.IsPublished
import Proofs.Family.Expand
theorem Sets.Hidden.closed : Readable.IsPublished .hidden Sets.Hidden.rooms := Statements.Published.isPublished _ (.refl _)
