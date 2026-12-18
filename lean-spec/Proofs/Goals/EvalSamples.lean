-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The types of theorems, for their proofs. -/
import Statements.SampleSpecs
import KL.EvalResolve
set_option autoImplicit false
open KL KL.Eval
namespace Statements

def Goal.maverickFits : Prop :=
    (∃ M, IsMember Sample.maverick M) ∧
    (∀ M, IsMember Sample.maverick M →
      IsMember Sample.llamaLike M ∧ IsMember Sample.mixed M) ∧
    ∀ s ∈ [Sample.maverick, Sample.llamaLike, Sample.mixed],
      resolve s [] = s

end Statements
