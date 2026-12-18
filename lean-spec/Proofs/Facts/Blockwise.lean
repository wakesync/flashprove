-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Facts.BlockwiseKit
import Proofs.Goals.EvalLosses

open Statements Proofs.Facts

theorem Proved.blockwiseSoftmaxLosesLittle : delta% Statements.Goal.blockwiseSoftmaxLosesLittle := by
  intro passes t within score
  simp only [testFixedTables, Bool.and_eq_true] at passes
  exact hybrid_blockwise passes.1.2.1 t within score
