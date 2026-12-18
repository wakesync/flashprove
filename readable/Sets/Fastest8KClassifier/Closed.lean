-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- plan fastest-8K-classifier
import Proofs.Family.IsPublished
import Proofs.Family.Expand
theorem Sets.Fastest8KClassifier.closed : Readable.IsPublished .fastest8KClassifier Sets.Fastest8KClassifier.rooms := Statements.Published.isPublished _ (.refl _)
