-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Equality
import Statements.PartialProving
import Statements.Code.Earlier.PlainRunning
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements

/-! **The published same-weights protocols and their claims.** Each _published same-weights protocol_ has the name of a published protocol, which it serves, and a claim that consists of the following.

- A published protocol (`Published`), its _served protocol_.
- A _reference number_. Same-weights protocols with the same number are meant for one reference commitment.
- A number of same-weights proofs, which no theorem uses if the served protocol is restricted (`Published.restricted`). -/
def PublishedSameWeights := Published
structure SameWeightsClaim where
  served : Published
  (reference proofs : ℕ)
def PublishedSameWeights.claim (name : PublishedSameWeights) : SameWeightsClaim :=
  let numbers : ℕ × ℕ := match name with
    | .bf16 | .bf16Packed | .bf16Classifier | .bf168K | .bf168KPacked
    | .bf164KClassifier | .bf1616K128KTotals | .bf1616K128K => (1, 10341)
    | .bf16Alone | .bf168KAlone => (2, 10341)
    | .hiddenBf16 | .hiddenBf168K => (3, 7973)
    | .hidden => (4, 18990)
    | .hidden8K => (5, 18990)
    | .hidden128K => (6, 18990)
    | _ => (0, 18990)
  ⟨name, numbers.1, numbers.2⟩

/-! **Same-weights protocols.** A _same-weights protocol_ consists of the following.

- An IOP (`HolographicProtocol`), whose safeguards are called _reference weights_.
- Maps to models from its weights and from its reference weights.
- A set of secrets, its _domain_, and a set of honest provers with joined random tapes (`JoiningProvers`). -/
structure ExplicitSameWeights where
  iop : HolographicProtocol
  model : iop.Weights → KL.Eval.LanguageModel
  reference : iop.Safeguard → KL.Eval.LanguageModel
  domain : Set iop.Secrets
  provers : Set (JoiningProvers iop)

/-! **The relation of equal models.** In the _relation of equal models_ (`IndexedRelation`), models and constraints are both models, and all are members. Every request to prove is valid if both models are equal, and none otherwise. -/
abbrev equalModels : IndexedRelation where
  Spec := Unit
  Model := KL.Eval.LanguageModel
  Constraints := KL.Eval.LanguageModel
  Request := ProofRequest
  IsModel _ _ := True
  AreConstraints _ _ := True
  IsValid _ N N' _ := N = N'

/-! **Accepted same-weights proofs.** A _same-weights proof_ consists of a batch layout, a request to prove, a proof-string tuple (`ProofStrings`) and an opening. It is _accepted_ under digests $C$ for the weights and $M$ for the reference weights if the full request check (`HolographicProtocol.checkAll`) decides yes (`decides`) under the empty index key. -/
def ExplicitSameWeights.accepts (T : ExplicitSameWeights) (C M : Commitment) :
    T.iop.BatchLayout × ProofRequest × ProofStrings × Bytes →
      DeterministicAlgorithm Bool :=
  fun (p, r, strings, opening) =>
    decides (T.iop.checkAll C M r (p, {}, strings) opening)

/-! **Provers under a further condition.** Let $Z$ be a prover with a state, with predicate $\mathsf{Adm}$ (`StatefulProver`). Let $\mathsf{Alw}$ be a predicate on the same arguments: secrets $x$, a list $\vec y$ of earlier instances, an instance $y$ and a witness $u$. $Z$ _under the condition_ $\mathsf{Alw}$ acts as $Z$, and its predicate is
$$\mathsf{Adm}(x, \vec y, y, u) \wedge \mathsf{Alw}(x, \vec y, y, u).$$ -/
def StatefulProver.restrictedTo {Keys Published Instance Proof : Type}
    (Z : StatefulProver Keys Published Instance Proof)
    (Allows : Z.Secrets → (earlier : List Instance) → Instance → Z.Witness →
      Prop) : StatefulProver Keys Published Instance Proof :=
  { Z with
    Admits x earlier y u := Z.Admits x earlier y u ∧ Allows x earlier y u }

end Statements
