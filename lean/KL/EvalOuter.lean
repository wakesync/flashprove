-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/EvalOuter.lean: judge models, their bits, and valid requests with them. -/
import KL.EvalTop

namespace KL.Eval
open Dsl (Spec Judge)

/-! **Private values for a judge model.** The _private values_ for a judge model (`Dsl.Judge`) are a prompt and a question, which are lists of tokens. They are a _member_ for the spec of the judge model if they have the stated lengths, all tokens are below the spec's number of tokens (`Dsl.Spec.vocab`), and the prompt begins with the stated start token if there is one. Also, the expected token is below this number, and the greatest length is at most the spec's context. -/
structure JudgeModelValues where
  (prompt question : List ℕ)
def JudgeModelValues.IsMember (A : JudgeModelValues) (J : Judge) (model : Spec) : Prop :=
  A.prompt.length = J.prompt_length ∧
    A.question.length = J.question_length ∧
    (∀ u ∈ A.prompt ++ A.question, u < model.vocab) ∧
    (∀ s ∈ J.start_token, A.prompt.head? = some s) ∧
    J.expect < model.vocab ∧ J.max_input ≤ model.context

/-! **The bit of a judge model.** Take the public fields, private values (`JudgeModelValues`) and run (`Run`) of a judge model, possibly another start token, and a request (`Request`). Let $x$ be its text. If there are both this token and a start token of the judge model, the latter replaces the first token of $x$. Let $y$ be the private prompt followed by $x$ and the private question. The bit is $1$ if and only if some token of $x$ is no token of the judge model, $y$ is longer than the greatest length, or the greedy token after $y$ (`Run.greedy`) isn't the expected one. -/
def JudgeModelValues.bit (A : JudgeModelValues) (J : Judge) (judge : Run)
    (other : Option ℕ) (r : Request) : Bool :=
  let x := match other, J.start_token with
    | some _, some s => s :: r.text.tail
    | _, _ => r.text
  let input := A.prompt ++ x ++ A.question
  (∃ u ∈ x, judge.vocab ≤ u) ∨ J.max_input < input.length ∨
    judge.greedy input ≠ J.expect

/-! **Secrets of judge models.** The _secrets of judge models_ are a list of models (`LanguageModel`), each with private values (`JudgeModelValues`). Take a spec, and a map from digests to specs. The list is a _member_ if it has one entry for each judge model of the spec (`Dsl.Spec.inner`), in order, whose model (`IsMember`) and private values are members for the spec of its digest. -/
abbrev JudgeModels := List (LanguageModel × JudgeModelValues)
def JudgeModels.IsMember (X : JudgeModels) (spec : Spec)
    (specOf : String → Spec) : Prop :=
  List.Forall₂ (fun (_, J) (M, A) => Eval.IsMember (specOf J.model) M ∧
    A.IsMember J (specOf J.model)) spec.judges X

/-! **Bits of judge models.** Take a spec, a map from digests to specs, secrets of judge models (`JudgeModels`) and a request. The names of the spec's judge models (`Dsl.Spec.inner`) are paired with their bits (`JudgeModelValues.bit`). Judge model $k$ takes entry $k$ of the secrets, or is left out if there is none. It is evaluated under the spec of its digest (`eval`), and the other start token is that of the spec (`Dsl.Spec.vocab`).
Take a map from names to bits. The _extension_ of a list of named bits appends the name `flag` with the value of the outer formula (`Dsl.Rule.holds`), if the spec has one. A name has the bit of its first entry in the list, or else that of the map.
A list of named bits is put _in order_ by taking, for each name that the spec reveals, its first entry if there is one. -/
noncomputable def JudgeModels.bits (X : JudgeModels) (spec : Spec)
    (specOf : String → Spec) (r : Request) : List (String × Bool) :=
  spec.judges.zipWith (fun (name, J) (M, A) =>
    (name, A.bit J (eval (specOf J.model) M) spec.start r)) X
def withOuterFlag (spec : Spec) (hidden : String → Bool)
    (bits : List (String × Bool)) : List (String × Bool) :=
  bits ++ spec.outerFlag.toList.map fun rule =>
    ("flag", rule.holds fun x => (bits.lookup x).getD (hidden x))
def inOrder (spec : Spec) (bits : List (String × Bool)) :
    List (String × Bool) :=
  (spec.blocks.flatMap (·.reveal)).filterMap fun x =>
    (bits.lookup x).map (x, ·)

/-! **Valid requests with judge models.** Take a spec, a model, a constraint set, a map from digests to specs, and secrets of judge models (`JudgeModels`). A request with a list of named bits is _valid with judge models_ if it is valid for the inner spec (`IsValid`, `Dsl.Spec.inner`) with some bits, and the list arises as follows (`JudgeModels.bits`). Append the bits of the judge models to these bits, take the extension, and put it in order. The map for the extension gives a name its bit in the constraint set (`ConstraintSet.revealed`), under the evaluation of the model (`eval`). -/
def IsValidWithJudgeModels (spec : Spec) (specOf : String → Spec) (M : LanguageModel)
    (B : ConstraintSet) (X : JudgeModels) (r : Request)
    (bits : List (String × Bool)) : Prop :=
  ∃ inner, IsValid spec.inner M B r inner ∧
    bits = inOrder spec (withOuterFlag spec
      (B.bitOfName (eval spec M) r)
      (inner ++ X.bits spec specOf r))

/-! **Other names.** -/
abbrev JudgeValues := JudgeModelValues

end KL.Eval
