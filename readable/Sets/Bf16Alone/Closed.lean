-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- plan bf16-alone
import Proofs.Family.IsPublished
import Proofs.Family.Expand
theorem Sets.Bf16Alone.closed : Readable.IsPublished .bf16Alone Sets.Bf16Alone.rooms := Statements.Published.isPublished _ (.refl _)
