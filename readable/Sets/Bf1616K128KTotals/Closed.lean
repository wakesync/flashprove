-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- plan bf16-16K-128K-totals
import Proofs.Family.IsPublished
import Proofs.Family.Expand
theorem Sets.Bf1616K128KTotals.closed : Readable.IsPublished .bf1616K128KTotals Sets.Bf1616K128KTotals.rooms := Statements.Published.isPublished _ (.refl _)
