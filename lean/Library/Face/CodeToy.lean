-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Face/CodeToy.lean: the definition uniform.
The field's numbering is chosen, so nothing here runs as a program.
-/
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Lagrange
import Face.Unsalted

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical

namespace FlashProve.Compiler.CodeToy
open VerifiableInference

/-! ## 3. The honest side -/

/-- A uniform element of a finite type. -/
def uniform (α : Type) [Finite α] [Nonempty α] : RandomizedOracleAlgorithm α :=
  .sample (Nat.card α - 1) fun i => .done ((Finite.equivFinOfCardEq (Nat.sub_add_cancel Nat.card_pos).symm).symm i)

end FlashProve.Compiler.CodeToy
