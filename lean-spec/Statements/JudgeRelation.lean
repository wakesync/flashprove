-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Batches
import Statements.JudgePrograms
import Statements.SpecSources
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements

/-! **The judge model of a model class on tensors.** If the constraints of a model class on tensors consist of one judge model (`KL.Dsl.Spec.judging`), this is the _judge model of the model class_. Its private parameters are read off tensors. -/
def SpecOnTensors.judge (s : SpecOnTensors) : Option KL.Dsl.Judge :=
  s.spec.judging.map fun (_, judge) => judge
def SpecOnTensors.judgeValues (s : SpecOnTensors) (G : Tensors) :
    KL.Eval.JudgeModelValues :=
  s.read.judge s.spec.toSpec G

/-! **Token sequences that a judge model can read.** The judge model of a model class _can read_ a token sequence if all tokens are below the vocabulary size of the model class, and the lengths of the judge prompt, the sequence and the judge question add up to at most the maximum input length (`KL.Dsl.Judge`). -/
def SpecOnTensors.Takes (s : SpecOnTensors) (text : List Token) : Prop :=
  ∃ J ∈ s.judge, (∀ u ∈ text, u < s.text.vocab) ∧
    J.prompt_length + text.length + J.question_length ≤ J.max_input

/-! **The judge bit on a token sequence.** The _judge bit_ on a token sequence is the safeguard bit of the judge model (`KL.Eval.JudgeModelValues.bit`) for the model behavior and the private parameters that are read off the tensors, no other start token, and a request whose prompt is the sequence and whose output is empty. It is $0$ if the model class has no judge model. -/
def SpecOnTensors.JudgeBit (s : SpecOnTensors) (W G : Tensors)
    (text : List Token) : Prop :=
  ∃ J ∈ s.judge, (s.judgeValues G).bit J (s.run W) none
    ⟨text, [], 0, 0, none, none, false⟩

/-! **The relation of judge models.** The _relation of judge models_ is an indexed relation (`IndexedRelation`) on model classes on tensors (`SpecOnTensors`).

- The member models are as in `SpecOnTensors.IsValid`.
- Tensors are member constraints if the model class has a judge model (`SpecOnTensors.judge`), and the private parameters that are read off them are a member (`KL.Eval.JudgeModelValues`).
- A request is a token sequence with a bit. It is valid if this bit is the judge bit on the sequence (`SpecOnTensors.JudgeBit`). -/
def judgeModelRelation : IndexedRelation :=
  ⟨SpecOnTensors, Tensors, Tensors, List Token × Bool, SpecOnTensors.IsModel,
    fun s G => ∃ J ∈ s.judge, (s.judgeValues G).IsMember J s.text,
    fun s W G (text, bit) => bit ↔ s.JudgeBit W G text⟩

/-! **The judge request for a token sequence.** For the model class of a judge model, the _judge request_ for a token sequence and given safeguard bits is the following request to prove (`ProofRequest`). Let $c$ be the length of the judge prompt.

- Seed and temperature are $0$, and the score number (`KL.Eval.Score.number`) is $20$.
- In place of the judge prompt, the tokens of the request's prompt begin with the judge model's start token, or $0$ if there is none, and $\max(c - 1, 0)$ tokens $0$. The sequence without its last token follows.
- The output is the last token of the sequence, or $0$ if the sequence is empty. -/
def SpecOnTensors.judgeRequest (s : SpecOnTensors) (text : List Token)
    (bits : ℕ) :
    ProofRequest :=
  let blank := (s.judge.bind (·.start_token)).getD 0 ::
    .replicate (s.judge.elim 0 (·.prompt_length) - 1) 0
  { prompt := .replicate 9 0 ++ blank ++ text.dropLast
    output := [text.getLastD 0], score := 20, bits }

/-! **Judged requests.** A request is a _judged request_ for a model class, weights and constraints if the following holds for some token sequence. The sequence has at least two tokens, and the judge model can read it (`SpecOnTensors.Takes`). The request is the judge request for the sequence, and the number that encodes its safeguard bits is the judge bit on the sequence (`SpecOnTensors.JudgeBit`). -/
def SpecOnTensors.IsJudged (s : SpecOnTensors) (W G : Tensors)
    (r : ProofRequest) : Prop :=
  ∃ text, 2 ≤ text.length ∧ s.Takes text ∧
    r = s.judgeRequest text (if s.JudgeBit W G text then 1 else 0)

/-! **The input of a judge model.** The input of a judge model (`KL.Dsl.Judge`) is the token sequence of a request, its prompt followed by its output, without judge prompt and judge question. If both the judge model and the model class have a start token, that of the judge model replaces the first token. -/
def judgeText (s : Spec) (J : KL.Dsl.Judge) (r : KL.Eval.Request) :
    List Token :=
  match s.start, J.start_token with
  | some _, some first => first :: r.text.tail
  | _, _ => r.text

/-! **Judged model classes.** A model class $s$ _is judged_ by a model class $t$, with a given name and judge model, if the following holds.

$s$ is regular (`Spec.IsRegular`) and has one constructor `Judge`, which is read as this judge model, and whose judge bit is revealed. If there is an outer formula (`KL.Dsl.Spec.inner`), the flag bit is revealed too, and each name that occurs in the formula is a revealed name of a constraint declaration that isn't a decoding rule.
The constraints of $t$ consist of this judge model (`KL.Dsl.Spec.judging`), and $t$ names no model variant. The model part of $t$ is the only judge class definition in $s$, under the digest that the judge model names, and is resolved alike in both (`Spec.judgeModel`). -/
def Spec.IsJudgedBy (s t : Spec) :
    String × KL.Dsl.Judge → Prop := fun (name, judge) =>
  (s.IsRegular ∧ (s.ofKind ["Judge"]).length = 1 ∧
    s.judges = [(name, judge)] ∧
    ∀ B ∈ s.blocks, name ∈ B.reveal ∧
      ∀ rule ∈ s.outerFlag, "flag" ∈ B.reveal ∧ ∀ y ∈ rule.reads,
        y ∈ B.reveal ∧ ∃ v ∈ B.items.lookup y, ¬ v.isNode "Scored") ∧
  (t.judging = some (name, judge) ∧ t.proves = none) ∧
  s.models = [(judge.model, t.modelAlone)] ∧
  t.resolvedText.modelAlone = s.judgeModel judge.model

end Statements
