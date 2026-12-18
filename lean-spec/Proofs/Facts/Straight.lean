-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Facts.StraightKit
import Proofs.Goals.EvalStructure

theorem Proved.codedRowsAreNearLinear : delta% Statements.Goal.codedRowsAreNearLinear := by
  intro code d τ divides u straight
  have := Proofs.Facts.near_linear code d τ divides u straight
  cases code <;> exact this
