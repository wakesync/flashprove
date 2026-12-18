-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.SampleSpecs
import KL.EvalResolve
import Proofs.Further.TablesMaverick
set_option autoImplicit false
open KL KL.Eval
namespace Statements

/-! **Up to 8192 positions, the architecture of Llama 4 Maverick lies in two sample classes in bf16.** The sample class of the architecture (`Sample.maverick`) has a member (`KL.Eval.IsMember`).
Each of its members is a member of both sample classes with private sizes (`Sample.llamaLike`).
At the empty list of data files, each of the three sample classes is its own resolved class definition (`KL.Eval.resolve`). -/
theorem maverickFits :
    (∃ M, IsMember Sample.maverick M) ∧
    (∀ M, IsMember Sample.maverick M →
      IsMember Sample.llamaLike M ∧ IsMember Sample.mixed M) ∧
    ∀ s ∈ [Sample.maverick, Sample.llamaLike, Sample.mixed],
      resolve s [] = s := by
  with_reducible_and_instances exact @Proved.maverickFits

end Statements
