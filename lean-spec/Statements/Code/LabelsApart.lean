-- Copyright 2026 Anthropic PBC. Cf. VCV-io (Copyright (c) 2024 Devon Tuma; Apache-2.0) for a part.
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.Core
import Statements.LabelsApart
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Statements
variable {K : ValidityChecker} {T : Translator K}

/-! **Passing without a collision.** Take a hash function and two choices of separated parameters, each with the number of a length variant. Their domain separators _pass without a collision_ if both pass their check for these length variants (`Translator`), and the hash function is injective on the queries of the two checks (`DeterministicAlgorithm.asked`). -/
def PassWithoutCollision (hash : Hash) (pp pp' : SeparatedParameters K T)
    (i i' : ℕ) : Prop :=
  let A := T.checkSeparators pp.description pp.separators i
  let A' := T.checkSeparators pp'.description pp'.separators i'
  A.evaluate hash ∧ A'.evaluate hash ∧
    Set.InjOn hash (A.asked hash ∪ A'.asked hash)

end Statements
