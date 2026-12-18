-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Parts are from Alessandro Chiesa, Giacomo Fenzi and Guy Weissenberg (CREDITS.md).
import Statements.Integers
import Statements.Notion
import Statements.Placements
import Statements.SoundOnRequests
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements

/-! **Batch shapes of the length variants.** These consist of a number of length variants and a batch shape for each (`BatchShape`). -/
structure BatchShapes where
  variants : ℕ
  shape : (variant : ℕ) → BatchShape

/-! **The length bound of a length variant.** The _length bound_ of a length variant is the maximum sequence length (`BatchShape.longestIn`) for $m$ positions, where $m$ is the maximum request length of its batch shape (`BatchShape.reach`). -/
def BatchShapes.longest (par : BatchShapes) (i : ℕ) : ℕ :=
  (par.shape i).longestIn (par.shape i).reach

/-! **Proof bounds.** A _proof bound_ consists of a number of batches on one working copy and a number of link proofs. -/
structure ProofBound where
  (batches links : ℕ)

end Statements
