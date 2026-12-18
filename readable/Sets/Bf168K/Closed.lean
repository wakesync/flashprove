-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- plan bf16-8K
import Proofs.Family.IsPublished
import Proofs.Family.Expand
theorem Sets.Bf168K.closed : Readable.IsPublished .bf168K Sets.Bf168K.rooms := Statements.Published.isPublished _ (.refl _)
