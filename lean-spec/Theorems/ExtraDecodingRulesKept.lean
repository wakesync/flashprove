-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.DecodingRules
import Proofs.Extra.DecodingRules
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements
open KL KL.Eval

/-! **Score and safeguard bits take few values.** Fix a parsed class definition, a decoding rule that lists $a$ sum levels and $b$ outlier levels, a list of $k$ names, and a request up to its score. Consider the pairs of a score and safeguard bits with these names that make the request valid (`KL.Eval.IsValid`), for some model and some constraint set that includes the decoding rule. There are at most $2 a b\, 2^k$ of them. -/
theorem revealedValuesAreFew (spec : Dsl.Spec) (D : Scored)
    (names : List String) (r : Eval.Request) :
    {(score, bits) : Score × List (String × Bool) |
      bits.map (fun (name, _) => name) = names ∧
      ∃ M, ∃ B : ConstraintSet,
        (∃ name, (name, .scored D) ∈ B.items) ∧
        IsValid spec M B { r with score } bits}.encard ≤
      2 * D.sum_levels.length * D.outlier_levels.length *
        2 ^ names.length := by
  with_reducible_and_instances exact @Proved.revealedValuesAreFew spec D names r

end Statements
