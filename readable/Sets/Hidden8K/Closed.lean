-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- plan hidden-8K
import Proofs.Family.IsPublished
import Proofs.Family.Expand
theorem Sets.Hidden8K.closed : Readable.IsPublished .hidden8K Sets.Hidden8K.rooms := Statements.Published.isPublished _ (.refl _)
