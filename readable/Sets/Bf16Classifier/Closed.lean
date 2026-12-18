-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- plan bf16-classifier
import Proofs.Family.IsPublished
import Proofs.Family.Expand
theorem Sets.Bf16Classifier.closed : Readable.IsPublished .bf16Classifier Sets.Bf16Classifier.rooms := Statements.Published.isPublished _ (.refl _)
