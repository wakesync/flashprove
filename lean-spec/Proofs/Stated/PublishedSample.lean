-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The types of theorems of Theorems/PublishedSample.lean as the page states them, for the proofs in Proofs/Family. -/
import Statements.SampleSpecs
import Proofs.Earlier.Published
set_option autoImplicit false
namespace Statements

def Stated.publishedClassIsTheSample : Prop :=
    ∀ name ∈ [Published.hiddenBf16, .hiddenBf168K],
      KL.Eval.IsMember name.claim.spec = KL.Eval.IsMember Sample.mixed

end Statements
