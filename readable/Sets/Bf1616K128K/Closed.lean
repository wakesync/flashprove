-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- plan bf16-16K-128K
import Proofs.Family.IsPublished
import Proofs.Family.Expand
theorem Sets.Bf1616K128K.closed : Readable.IsPublished .bf1616K128K Sets.Bf1616K128K.rooms := Statements.Published.isPublished _ (.refl _)
