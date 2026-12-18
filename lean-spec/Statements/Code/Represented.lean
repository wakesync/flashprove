-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.Derive
set_option autoImplicit false
noncomputable section
namespace Statements
variable {K : ValidityChecker} {T : Translator K}

/-! **Weights that represent a model.** Take separated parameters (`SeparatedParameters`), and read tensors at their resolved class definition (`TensorReaders`). Weights $w$ of the IOP _represent_ a model $M$ if the following holds for the model $M'$ that is read off their tensors.

- If $M$ isn't in bf16, then $M'$ has the written form of $M$ (`KL.Eval.Network.written`).
- For all constraints that are members of the served part of the model class (`Spec.served`), there is a safeguard $g$ of the IOP such that $M$ with these constraints is equivalent (`Spec.Equivalent`) to $M'$ with what is read off the tensors of $g$. -/
def SeparatedParameters.Represents (pp : SeparatedParameters K T)
    (w : pp.iop.Weights) (M : KL.Eval.LanguageModel) : Prop :=
  let s := pp.spec.served
  let text := pp.spec.resolvedText
  let M' := T.read.model text (pp.translated.weights w)
  let written : KL.Eval.LanguageModel → KL.Dsl.Model := fun
    | .transformer N | .hybrid N | .general N | .bf16 N => N.written
  ((written M).scheme ≠ .bf16 → written M' = written M) ∧
  ∀ values, specRelation.AreConstraints s values → ∃ g,
    s.Equivalent M values M'
      { set := T.read.constraints text (pp.translated.safeguard g)
        judges := [] }

end Statements
