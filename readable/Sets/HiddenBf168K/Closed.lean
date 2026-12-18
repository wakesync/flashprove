-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- plan hidden-bf16-8K
import Proofs.Family.IsPublished
import Proofs.Family.Expand
theorem Sets.HiddenBf168K.closed : Readable.IsPublished .hiddenBf168K Sets.HiddenBf168K.rooms := Statements.Published.isPublished _ (.refl _)
