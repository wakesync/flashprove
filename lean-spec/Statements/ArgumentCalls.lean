-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Derive
import Statements.JudgeRelation
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Statements

/-! **Inputs of the verifier of an argument.** The _verifier inputs_ of an argument (`PreprocessingArgument`) are a commit key, a commitment and a commit proof for the model, the same three for the constraints, a verifier key, and a proof. The argument _accepts_ them for a request at a hash function if both commit proofs and the proof are accepted. -/
structure VerifierInputs {R} (A : PreprocessingArgument R) where
  (modelKey constraintsKey : A.CommitKey)
  (model constraints : A.Commitment)
  (modelProof constraintsProof : A.CommitProof)
  key : A.VerifierKey
  proof : A.Proof

def VerifierInputs.Accepted {R} {A : PreprocessingArgument R}
    (x : VerifierInputs A) (r : R.Request) (hash : Hash) : Prop :=
  (A.model.verify x.modelKey x.model x.modelProof).evaluate hash ∧
  (A.constraints.verify x.constraintsKey x.constraints
    x.constraintsProof).evaluate hash ∧
  (A.verify x.key x.model x.constraints r x.proof).evaluate hash

/-! **Verifier inputs from a proof-string tuple.** Take a compiled IOP (`KeyedIOP.compiled`), domain separators, a batch layout, a digest for the weights, a proof-string tuple (`ProofStrings`) and an opening. They give verifier inputs (`VerifierInputs`) as follows. The keys are the published keys (`KeyedIOP`). Each commit string is split into a commitment and a commit proof (`Encoding.split`). -/
def _root_.Statements.KeyedIOP.inputsOfCall {D R}
    (I : KeyedIOP D) (read : RelationReader R) (spec separators)
    (x : DomainSeparators) (p : I.iop.BatchLayout) (C : Commitment)
    (strings : ProofStrings) (opening : Bytes) :
    VerifierInputs (I.compiled read spec separators) :=
  let (modelKey, constraintsKey) :=
    x.commitKeys (I.commitKey p (ofSafeguard := false),
      I.commitKey p (ofSafeguard := true))
  let (model, modelProof) := I.iop.weights.split C strings.weights.commitString
  let (constraints, constraintsProof) := I.iop.safeguard.split
    strings.safeguardCommitment strings.safeguard.commitString
  { modelKey, constraintsKey, model, constraints, modelProof, constraintsProof
    key := (x, p, I.key p)
    proof := ⟨strings.weights.copy, strings.safeguard.copy, strings.batch,
      strings.slotString, opening⟩ }

end Statements
