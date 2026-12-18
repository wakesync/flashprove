-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- plan fastest-256K
import Proofs.Family.IsPublished
import Proofs.Family.Expand
theorem Sets.Fastest256K.closed : Readable.IsPublished .fastest256K Sets.Fastest256K.rooms := Statements.Published.isPublished _ (.trans (.of_eq (by kern)) (List.reverse_perm _))
