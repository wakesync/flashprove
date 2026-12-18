-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- plan fastest-8K
import Proofs.Family.IsPublished
import Proofs.Family.Expand
theorem Sets.Fastest8K.closed : Readable.IsPublished .fastest8K Sets.Fastest8K.rooms := Statements.Published.isPublished _ (.refl _)
