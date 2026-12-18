-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- plan bf16-8K-alone
import Proofs.Family.IsPublished
import Proofs.Family.Expand
theorem Sets.Bf168KAlone.closed : Readable.IsPublished .bf168KAlone Sets.Bf168KAlone.rooms := Statements.Published.isPublished _ (.refl _)
