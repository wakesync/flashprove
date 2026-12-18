-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- plan fastest-8K-packed
import Proofs.Family.IsPublished
import Proofs.Family.Expand
theorem Sets.Fastest8KPacked.closed : Readable.IsPublished .fastest8KPacked Sets.Fastest8KPacked.rooms := Statements.Published.isPublished _ (.refl _)
