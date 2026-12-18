-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Parts are from Alessandro Chiesa, Giacomo Fenzi and Guy Weissenberg (CREDITS.md).
import Statements.RarelyFooled
import KL.EvalOuter
import KL.EvalResolve
import KL.MemberKit
set_option autoImplicit false
noncomputable section
open scoped Classical
open KL
namespace Statements

/-! **Model classes.** A _model class_ has three components:

- a parsed class definition (`KL.Dsl.Spec`);
- its _file contents_, a list of named class expressions that stand for its data files;
- the _judge class definitions_ of its judge models, a list of parsed class definitions named by digests. -/
structure Spec extends Dsl.Spec where
  contents : List (String × Dsl.Value)
  models : List (String × Dsl.Spec)

/-! **The resolved class definition.** The _resolved class definition_ of a model class is its inner class definition (`KL.Dsl.Spec.inner`) with the file contents written out and the model variant applied (`KL.Eval.resolve`). -/
def Spec.resolvedText (s : Spec) : Dsl.Spec :=
  Eval.resolve s.inner s.contents

/-! **The resolved judge class definition.** For a digest, this is the model part (`KL.Dsl.Spec.modelAlone`) of the judge class definition named by the digest, resolved with the file contents of the model class. A missing judge class definition counts as one with no model block, and so has no members. -/
def Spec.judgeModel (s : Spec) (digest : String) : Dsl.Spec :=
  Eval.resolve ((s.models.lookup digest).getD { families := [] }).modelAlone
    s.contents

/-! **The served part of a model class.** The _served part_ of a model class is its inner class definition (`KL.Dsl.Spec.inner`) with the same file contents and no judge class definitions. -/
def Spec.served (s : Spec) : Spec := ⟨s.inner, s.contents, []⟩

/-! **Requests with safeguard bits.** A _request with safeguard bits_ is a request (`KL.Eval.Request`) together with the safeguard bits that the constraints reveal, each under its name. -/
structure Request extends Eval.Request where
  bits : List (String × Bool)

/-! **Constraint secrets.** _Constraint secrets_ consist of a constraint set (`KL.Eval.ConstraintSet`) and the secrets of the judge models (`KL.Eval.JudgeModels`). -/
structure ConstraintValues where
  set : Eval.ConstraintSet
  judges : Eval.JudgeModels

/-! **The relation of model classes.** This indexed relation (`IndexedRelation`) has the following members and valid requests for a model class.

- The models are the members of the resolved class definition (`KL.Eval.IsMember`).
- The constraints are constraint secrets. The resolved class definition has to have exactly one constraint block, and the constraint set is a member of it (`KL.Eval.ConstraintSet.IsMember`). The secrets of the judge models are a member for the resolved judge class definitions (`KL.Eval.JudgeModels`).
- The valid requests are those that are valid with judge models (`KL.Eval.IsValidWithJudgeModels`) for the whole parsed class definition, resolved with the file contents (`KL.Eval.resolve`). -/
abbrev specRelation : IndexedRelation where
  Spec := Spec
  Model := Eval.LanguageModel
  Constraints := ConstraintValues
  Request := Request
  IsModel s := Eval.IsMember s.resolvedText
  AreConstraints s values :=
    (∃ block, s.resolvedText.blocks = [block] ∧
      values.set.IsMember s.resolvedText block) ∧
    values.judges.IsMember s.toSpec s.judgeModel
  IsValid s M values r :=
    Eval.IsValidWithJudgeModels (Eval.resolve s.toSpec s.contents) s.judgeModel
      M values.set values.judges r.toRequest r.bits

/-! **Equivalent secrets.** Two pairs of a model and constraints are _equivalent_ for a model class if the models have equivalent model behaviors (`KL.Eval.Run.Equivalent`), and the same requests are valid for both pairs. -/
def Spec.Equivalent (s : Spec) (M : Eval.LanguageModel) (B : ConstraintValues)
    (M' : Eval.LanguageModel) (B' : ConstraintValues) : Prop :=
  (Eval.eval s.resolvedText M).Equivalent (Eval.eval s.resolvedText M') ∧
    specRelation.IsValid s M B = specRelation.IsValid s M' B'

/-! **The two committed secrets.** A committed secret is the model or the constraints. -/
inductive SecretKind | model | constraints

end Statements
