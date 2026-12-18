-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Written by a script: the types of the theorems of Theorems/Surface/Joint.lean. -/
import Statements.Surface.Code.JointBoxes
import Statements.Surface.Enforcing

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements.Surface

def New.jointProversAreCompleteAndZeroKnowledge : Prop :=
  ∀ (files : AuxiliaryFiles) {last : ℕ}
    (name : Fin (last + 1) → ProtocolName) (bound),
    ProtocolName.RunTogether name bound →
    let P i := publishedProtocols files (name i)
    let iop i := (P i).iop
    let IsValid i := (P i).IsValid
    let index := allKeys iop
    let copies := ∑ i, ((bound i).links + 1)
    (∀ i w, ∃ weights : ∀ j, (iop j).Weights, weights i = w ∧
      ((jointProvers files name).on
        {x | ∀ j, (x j).weights = weights j}).Nonempty) ∧
    ∃ simulator, ∀ secrets, ∀ J ∈ (jointProvers files name).on secrets,
      let Z := jointProver iop IsValid bound J secrets
      let own (i) : (Σ j, DisclosedStep (iop j)) × StepAnswer →
          Option (DisclosedStep (iop i) × StepAnswer)
        | (y, response) => do pure (← stepOf i y, response)
      (∀ hash x published steps, let keys := index.evaluate hash
        (published, steps) ∈ Z.possibleRuns hash keys x → ∀ i,
        (published i).weightsCommitment = (published 0).weightsCommitment ∧
        (iop i).DisclosedPass (x.val i) hash (keys i) (published i)
          (steps.filterMap (own i))) ∧
      ∀ steps : StepCount, Z.IsZeroKnowledge index simulator
        (errorUpTo (steps : ℕ) (9 * (copies + 1) * (steps : ℕ) / 2 ^ 160))

def New.publishedSharedWeightsRepresentMembers : Prop :=
  ∀ (files : AuxiliaryFiles) {last : ℕ}
    (name : Fin (last + 1) → ProtocolName) (bound),
    ProtocolName.RunTogether name bound →
    let P i := publishedProtocols files (name i)
    let variant i := (P i).modelClass.definition.proves
    ∀ i M, KL.Eval.IsMember (P i).spec M →
    ∃ weights : ∀ j, (P j).iop.Weights,
      ((jointProvers files name).on
        {x | ∀ j, (x j).weights = weights j}).Nonempty ∧ ∀ j,
      (variant j = variant i → (P j).Represents (weights j) M) ∧
      (∀ N, M = .bf16 N → variant i ≠ some 1 → ∃ context softmax,
        (P j).Represents (weights j)
          (.bf16 (KL.Eval.Bf16.variant N context softmax))) ∧
      ∃ M', KL.Eval.IsMember (P j).spec M' ∧
        (P j).Represents (weights j) M'

def New.staggeredProversAreCompleteAndZeroKnowledge : Prop :=
  ∀ (files : AuxiliaryFiles) {last : ℕ}
    (name : Fin (last + 1) → ProtocolName) (bound),
    ProtocolName.RunTogether name bound →
    let P i := publishedProtocols files (name i)
    let iop i := (P i).iop
    let IsValid i := (P i).IsValid
    let index := allKeys iop
    let copies := ∑ i, ((bound i).links + 1)
    ∃ simulator, ∀ secrets, ∀ J ∈ (jointProvers files name).on secrets,
      let Z := staggeredProver iop IsValid bound J secrets
      (∀ hash x steps, let keys := index.evaluate hash
        ((), steps) ∈ Z.possibleRuns hash keys x →
        ∃ published : _ → Publication, ∀ i,
        (published i).weightsCommitment = (published 0).weightsCommitment ∧
        StaggeredPass iop i (x.val i) hash (keys i) (published i) steps) ∧
      ∀ steps : StepCount, Z.IsZeroKnowledge index simulator
        (errorUpTo (steps : ℕ) (9 * (copies + 1) * (steps : ℕ) / 2 ^ 160))

def New.jointProversMayDiscloseLater : Prop :=
  ∀ (files : AuxiliaryFiles) {last : ℕ}
    (name : Fin (last + 1) → ProtocolName) (bound),
    ProtocolName.RunTogether name bound →
    let P i := publishedProtocols files (name i)
    let iop i := (P i).iop
    let IsValid i := (P i).IsValid
    let index := allKeys iop
    let copies := ∑ i, ((bound i).links + 1)
    let Step := Σ i, DisclosedStep (iop i)
    ∃ simulator : StatefulSimulator _ _
        (Step × ℕ ⊕ ℕ × ℕ × ProofRequest) _,
      (∀ state step number number', let S := simulator.simulateProof state
        S (.inl (step, number)) = S (.inl (step, number'))) ∧
      ∀ secrets, ∀ J ∈ (jointProvers files name).on secrets,
      let Z := jointProver iop IsValid bound J secrets
      let read : Step → Divided Step (ℕ × ProofRequest)
        | ⟨i, step⟩ => (⟨i, step.read.common⟩, step.read.items)
      ∀ steps : StepCount,
        (Z.disclosingLater read id steps).IsZeroKnowledge index simulator
          (errorUpTo ⊤ (9 * (copies + 1) * (steps : ℕ) / 2 ^ 160))

def New.jointProversMayOpenSlots : Prop :=
  ∀ (files : AuxiliaryFiles) {last : ℕ}
    (name : Fin (last + 1) → ProtocolName) (bound),
    ProtocolName.RunTogether name bound →
    let P i := publishedProtocols files (name i)
    let iop i := (P i).iop
    let IsValid i := (P i).IsValid
    let index := allKeys iop
    let copies := ∑ i, ((bound i).links + 1)
    ∃ simulator, ∀ secrets, ∀ J ∈ (jointProvers files name).on secrets,
      let Step := Σ i, DisclosedStep (iop i)
      let disclosing : Step → List (ℕ × ProofRequest) → Step
        | ⟨i, step⟩, more => ⟨i, step.disclosing more⟩
      let Z :=
        (jointProver iop IsValid bound J secrets).openingSlots id disclosing
      let Response := StepAnswer × List Bytes
      let own (i) : (Step × List (ℕ × ℕ)) × Response →
          Option ((DisclosedStep (iop i) × List (ℕ × ℕ)) × Response)
        | ((y, opened), response) => do pure ((← stepOf i y, opened), response)
      (∀ hash x published steps, let keys := index.evaluate hash
        (published, steps) ∈ Z.possibleRuns hash keys x → ∀ i,
        (published i).weightsCommitment = (published 0).weightsCommitment ∧
        (iop i).OpenedPass (x.val i) hash (keys i) (published i)
          (steps.filterMap (own i))) ∧
      ∀ steps : StepCount, Z.IsZeroKnowledge index simulator
        (errorUpTo (steps : ℕ) (9 * (copies + 1) * (steps : ℕ) / 2 ^ 160))

def New.batchProversHaveQueryBounds : Prop :=
  ∀ (files : AuxiliaryFiles),
    (∀ name, let P := publishedProtocols files name
      ∀ H ∈ P.provers, ∀ IsValid bound,
        (P.iop.batchProver IsValid H bound).QueryBound (2 ^ 66) (2 ^ 55)) ∧
    ∀ last (name : Fin (last + 1) → ProtocolName) bound,
      ProtocolName.RunTogether name bound →
      let iop i := (publishedProtocols files (name i)).iop
      (allKeys iop).toRandomized.QueryBound (2 ^ 71) ∧
      ∀ secrets, ∀ J ∈ (jointProvers files name).on secrets, ∀ IsValid,
        (jointProver iop IsValid bound J secrets).QueryBound
          (2 ^ 66) (2 ^ 55) ∧
        (staggeredProver iop IsValid bound J secrets).QueryBound
          0 (2 ^ 56)

def New.onlyRenewalStepsChangeProverStates : Prop :=
    let Keeps {Keys Published Instance Proof : Type}
        (Z : StatefulProver Keys Published Instance Proof)
        (outside : Set Instance) : Prop :=
      ∀ hash keys state, ∀ x ∉ outside, ∀ u proof next, (proof, next) ∈
        ((Z.prove keys state x u).run hash).support → next = state
    (∀ (P : HolographicIOP) (H : P.Provers) (R : Relation)
        model constraints request bound,
      let prover : (P.compile (R := R) model constraints request).Prover :=
        H.compile
      let Z := prover.stateful bound
      Keeps Z {.renew} ∧ (∀ keys state p disclosed disclosed' u,
        discard (Z.prove keys state (.prove p disclosed) u) =
          discard (Z.prove keys state (.prove p disclosed') u)) ∧
      ∀ t, prover.QueryBound t → Z.QueryBound (2 * t) t) ∧
    (∀ (P : HolographicIOP) IsValid H bound,
      let Z := P.batchProver IsValid H bound
      Keeps Z {.renew} ∧ ∀ keys state p disclosed disclosed' u,
        discard (Z.prove keys state (.prove p disclosed) u) =
          discard (Z.prove keys state (.prove p disclosed') u)) ∧
    ∀ n (P : Fin n → HolographicIOP) IsValid bound J secrets,
      let Z := jointProver P IsValid bound J secrets
      Keeps Z {x | let ⟨_, step⟩ := x; step = .renew} ∧
      ∀ keys state i p disclosed disclosed' u,
        discard (Z.prove keys state ⟨i, .prove p disclosed⟩ u) =
          discard (Z.prove keys state ⟨i, .prove p disclosed'⟩ u)

def New.jointAndLinkedUsesExist : Prop :=
  ∀ (name : ProtocolName),
    (¬ name.IsRestricted → ∃ last names bound,
      ProtocolName.RunTogether (last := last) names bound ∧
      name ∈ Set.range names ∧ ∀ i, 0 < (bound i).batches) ∧
    ∃ bound number, ProtocolName.RunLinked ![name] ![bound] number ∧
      0 < bound.batches ∧ 0 < bound.links

end Statements.Surface
