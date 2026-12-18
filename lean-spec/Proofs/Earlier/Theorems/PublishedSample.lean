-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.Earlier.Published
import Statements.SampleSpecs
import Proofs.Family.PublishedSample
set_option autoImplicit false
namespace Statements

/-! **The published model class in bf16 with private sublayer types has the members of a sample class.** The model class of `hiddenBf16` and of `hiddenBf168K` (`Published`) has the same members (`KL.Eval.IsMember`) as the second sample class with private sizes (`Sample.llamaLike`). -/
theorem publishedClassIsTheSample :
    ∀ name ∈ [Published.hiddenBf16, .hiddenBf168K],
      KL.Eval.IsMember name.claim.spec = KL.Eval.IsMember Sample.mixed := by
  with_reducible_and_instances exact @Bridged.publishedClassIsTheSample

end Statements
