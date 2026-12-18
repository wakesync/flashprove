-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- plan bf16-4K-classifier
import Proofs.Family.IsPublished
import Proofs.Family.Expand
theorem Sets.Bf164KClassifier.closed : Readable.IsPublished .bf164KClassifier Sets.Bf164KClassifier.rooms := Statements.Published.isPublished _ (.refl _)
