-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- plan bf16-8K-packed
import Proofs.Family.IsPublished
import Proofs.Family.Expand
theorem Sets.Bf168KPacked.closed : Readable.IsPublished .bf168KPacked Sets.Bf168KPacked.rooms := Statements.Published.isPublished _ (.refl _)
