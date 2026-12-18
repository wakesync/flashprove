-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Parts are from Alessandro Chiesa, Giacomo Fenzi and Guy Weissenberg (CREDITS.md). Cf. VCV-io (Copyright (c) 2024 Devon Tuma; Apache-2.0) for a part.
import Statements.CommitAndProve
import ZKCP.Definitions
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ENNReal Classical
namespace Statements

/-! **Algorithms in the implementation's form.** The implementation has its own type for randomized oracle algorithms, and each tree is copied into it node by node. -/
def RandomizedAlgorithm.asOracleAlgorithm {α : Type} :
    RandomizedAlgorithm α → CommitAndProve.OracleAlgorithm 256 α
  | .done result => .pure result
  | .query input next =>
      .query input fun a => (next a).asOracleAlgorithm
  | .sample bound next =>
      .sample bound fun a => (next a).asOracleAlgorithm

end Statements
