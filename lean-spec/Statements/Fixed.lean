-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Attacks
import Statements.Batches
import Statements.ErrorFormula
import Statements.KeyedArgument
import Statements.SetupError
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements

/-! **Counted errors.** _Counted errors_ consist of three nonnegative rational numbers: the _error with proof-of-work credit_, the _round error without credit_, and the _error without proof-of-work credit_. -/
structure CountedErrors where
  (withWork roundWithoutWork withoutWork : ℚ≥0)

end Statements
