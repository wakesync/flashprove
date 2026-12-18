-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- plan hidden-bf16
import Proofs.Family.IsPublished
import Proofs.Family.Expand
theorem Sets.HiddenBf16.closed : Readable.IsPublished .hiddenBf16 Sets.HiddenBf16.rooms := Statements.Published.isPublished _ (.refl _)
