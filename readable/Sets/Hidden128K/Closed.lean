-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- plan hidden-128K
import Proofs.Family.IsPublished
import Proofs.Family.Expand
theorem Sets.Hidden128K.closed : Readable.IsPublished .hidden128K Sets.Hidden128K.rooms := Statements.Published.isPublished _ (.refl _)
