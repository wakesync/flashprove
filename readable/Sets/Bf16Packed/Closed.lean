-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- plan bf16-packed
import Proofs.Family.IsPublished
import Proofs.Family.Expand
theorem Sets.Bf16Packed.closed : Readable.IsPublished .bf16Packed Sets.Bf16Packed.rooms := Statements.Published.isPublished _ (.refl _)
