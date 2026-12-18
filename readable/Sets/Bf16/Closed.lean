-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- plan bf16
import Proofs.Family.IsPublished
import Proofs.Family.Expand
theorem Sets.Bf16.closed : Readable.IsPublished .bf16 Sets.Bf16.rooms := Statements.Published.isPublished _ (.refl _)
