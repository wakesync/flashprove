-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.SpecRelation
import Statements.Specs
import KL.ReadWire
set_option autoImplicit false
noncomputable section
open scoped Classical
open KL
namespace Statements

/-! **Protocol parameters.** _Protocol parameters_ are given by a class expression (`KL.Dsl.Value`). -/
structure ProtocolParameters where
  value : Dsl.Value

/-! **Fields of protocol parameters.** The _commitment parameters_ are the field `commitment` (`KL.Dsl.Value.field`), and their field `proofs` is the _number of proofs_. The _declared lengths_ are the fields `length` of the entries of the list `keys`. -/
def ProtocolParameters.commitment (par : ProtocolParameters) :=
  par.value.field "commitment"
def ProtocolParameters.proofs (par : ProtocolParameters) : ℕ :=
  (par.commitment.field "proofs").number
def ProtocolParameters.lengths (par : ProtocolParameters) :=
  (par.value.field "keys").items.map (·.field "length" |>.number)

/-! **Tensor readers.** For a resolved class definition, _tensor readers_ are three maps from tensors (`Tensors`): to a model, to a constraint set, and to the private parameters of a judge model. -/
structure TensorReaders where
  model : Dsl.Spec → Tensors → Eval.LanguageModel
  constraints : Dsl.Spec → Tensors → Eval.ConstraintSet
  judge : Dsl.Spec → Tensors → Eval.JudgeModelValues

/-! **The encoding of requests.** For a resolved class definition (`KL.Eval.resolve`), the _encoding_ of a request with safeguard bits is the request to prove (`ProofRequest`) whose score, prompt, output and safeguard bits are those of the serialized request (`KL.Eval.toWire`). -/
def encode (text : Dsl.Spec) (x : Request) : ProofRequest :=
  let ((words, output), bits) := Eval.toWire text x.toRequest x.bits
  { prompt := words.tail, output, score := words.headD 0, bits }

/-! **Underlying requests.** A request $x$ is an _underlying request_ of a request to prove $r$ if the output of $r$ isn't empty and $r$ is, but for its safeguard bits, the encoding of $x$ for the empty parsed class definition. -/
def ProofRequest.Carries (r : ProofRequest) (x : Eval.Request) : Prop :=
  r.output ≠ [] ∧ r =
    { encode { families := [] } { x with bits := [] } with bits := r.bits }

/-! **Model classes on tensors.** A _model class on tensors_ is a model class (`Spec`) together with tensor readers (`TensorReaders`). -/
structure SpecOnTensors where
  spec : Spec
  read : TensorReaders

/-! **A model class under tensor readers.** A model class and tensor readers give a model class on tensors. -/
abbrev Spec.onTensors (s : Spec) (read : TensorReaders) :
    Statements.SpecOnTensors :=
  ⟨s, read⟩

namespace SpecOnTensors
variable (s : SpecOnTensors) (W G : Tensors) (r : ProofRequest)

/-! **What is read off tensors.** For the resolved class definition (`Spec.resolvedText`), the tensor readers map tensors to a model, which has a model behavior (`KL.Eval.eval`), and to a constraint set, which is taken without judge models. -/
def text : Dsl.Spec := s.spec.resolvedText
def model : Eval.LanguageModel := s.read.model s.text W
def run : Eval.Run := Eval.eval s.text (s.model W)
def set : Eval.ConstraintSet := s.read.constraints s.text G
def values : ConstraintValues := { set := s.set G, judges := [] }

/-! **Members and valid requests on tensors.** Tensors are members if what is read off them is a member of the served part (`specRelation`, `Spec.served`). A request to prove is _valid_ if it is the encoding of a valid request. It _is satisfied_ if it is valid and both families of tensors are members. -/
def IsModel : Prop := specRelation.IsModel s.spec.served (s.model W)
def AreConstraints : Prop :=
  specRelation.AreConstraints s.spec.served (s.values G)
def IsValid : Prop := ∃ x, encode s.text x = r ∧
  specRelation.IsValid s.spec.served (s.model W) (s.values G) x
def Holds : Prop := s.IsModel W ∧ s.AreConstraints G ∧ s.IsValid W G r

/-! **Well-formed requests to prove.** A request to prove is _well formed_ up to a length $n$ if, whatever its score, it has an underlying request with the following properties. The temperature of the underlying request is at most $320$. The underlying request is well formed (`KL.Eval.Request.WellFormed`) for the start token of the resolved class definition, no added tokens, and all model behaviors with the vocabulary size of the resolved class definition and the context length $n$. -/
def WellFormed (length : ℕ) : Prop :=
  ∃ x, { r with score := 0 }.Carries x ∧ x.temperature ≤ 320 ∧
    ∀ R : Eval.Run, R.vocab = s.text.vocab → R.context = length →
      x.WellFormed R s.text.start 0

/-! **Scores of requests to prove.** The _decoding rules_ are those that are written in the resolved class definition (`KL.Eval.Constraint.written`).
A request to prove is _permitted_ if all decoding rules permit (`KL.Eval.Scored.Permits`) the score with the request's score number and the temperature, which follows the eight digits of the seed. Without a decoding rule, the score has to set no bound and the temperature has to be $0$. The _permitted scores_ are the score numbers below $42$ that are permitted at temperature $0$.
It _satisfies the decoding rules_ if it has an underlying request with the following properties.

- The underlying request is well formed for the model behavior, the start token of the resolved class definition, and the added tokens of the constraint set that is read off the zero tensors.
- It meets all decoding rules (`KL.Eval.Scored.IsMet`). Without a decoding rule, the score has to set no bound.

A request to prove _meets its score_ if it is permitted and satisfies the decoding rules. -/
def IsRule (D : Eval.Scored) : Prop :=
  ∃ B ∈ s.text.blocks, ∃ name, (name, D.written) ∈ B.items
def Permits : Prop := ∃ score : Eval.Score, score.number = some r.score ∧
  let x : Eval.Request := { prompt := [], reply := [], seed := 0
                            temperature := r.prompt.getD 8 0, score }
  (∀ D, s.IsRule D → D.Permits x) ∧
    ((¬ ∃ D, s.IsRule D) → score = ⟨none, none, false⟩ ∧ x.temperature = 0)
def scores : List ℕ := (List.range 42).filter (s.Permits ⟨[], [], ·, 0⟩)
def HasScore : Prop := ∃ x, r.Carries x ∧
  x.WellFormed (s.run W) s.text.start (s.set 0).addedTokens ∧
  (∀ D, s.IsRule D → D.IsMet (s.run W) x) ∧
  ((¬ ∃ D, s.IsRule D) → x.score = ⟨none, none, false⟩)
def MeetsScore : Prop := s.Permits r ∧ s.HasScore W r

/-! **The safeguard number of a request.** For a request to prove with an underlying request $x$, the _safeguard number_ is the number that holds the safeguard bits in the encoding of $x$ with the safeguard bits that the constraint set reveals (`KL.Eval.ConstraintSet.revealed`). Without an underlying request it is $0$. The _safeguard digit count_ is one more than the number of revealed names. -/
def bits : ℕ := sInf {n | ∃ x, r.Carries x ∧ n = (encode s.text
  { x with bits := (s.set G).revealed (s.run W) x }).bits}
def bitCount : ℕ := (s.text.blocks.map (·.reveal.length)).sum + 1

end SpecOnTensors

/-! **The relation on tensors.** This indexed relation (`IndexedRelation`) has model classes on tensors, tensors as secrets, and requests to prove. -/
def tensorRelation : IndexedRelation :=
  ⟨SpecOnTensors, Tensors, Tensors, ProofRequest,
    SpecOnTensors.IsModel, SpecOnTensors.AreConstraints, SpecOnTensors.IsValid⟩

end Statements
