-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Written by a script: the types of the theorems of Theorems/Surface/Linked.lean. -/
import Statements.Surface.Code.JointBoxes
import Statements.Surface.Enforcing

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements.Surface

def New.linkedProversAreCompleteAndZeroKnowledge : Prop :=
  ∀ (files : AuxiliaryFiles) {last : ℕ}
    (name : Fin (last + 1) → ProtocolName)
    (bound : Fin (last + 1) → ProofBound)
    (number : Fin (last + 1) → ForBoth ℕ),
    ProtocolName.RunLinked name bound number →
    let P i := publishedProtocols files (name i)
    let T i := sameWeightsProtocols files (name i)
    let iop i := (P i).iop
    let iop' i := (T i).iop
    let IsValid i := (P i).IsValid
    let index := allKeys iop
    let provers := (linkedProvers files name number).on
    let copies := ∑ i, ((bound i).links + 1)
    let error (steps : ℕ) : ℝ≥0∞ := (copies + 1) * steps / 2 ^ 156
    (index.toRandomized.QueryBound (2 ^ 60) ∧
      ∀ secrets, ∀ H ∈ provers secrets, H.draw.QueryBound 0 ∧
        (∀ reference, (H.committer reference).QueryBound 0) ∧
        ∀ i, ((H.provers i).sampleTape.QueryBound 0 ∧
            (H.provers i).sampleLinkTape.QueryBound 0 ∧
            ∀ p, ((H.provers i).sampleBatchTape p).QueryBound 0) ∧
          ∀ x tape reference ρ,
            (H.onlineProver i x tape reference ρ).QueryBound 0) ∧
    (∀ y ∈ (T 0).domain, ∃ x, (provers {(x, y.safeguard)}).Nonempty) ∧
    (let safeguardNumber j := (number j).safeguard
    ∀ i w, ∃ reference, ∀ g : ∀ j, Option (iop j).Safeguard,
      Set.InjOn safeguardNumber {j | (g j).isSome} →
      ∃ x, (provers {(x, reference)}).Nonempty ∧
        (x i).weights = w ∧
        ∀ j, ∀ own ∈ g j, (x j).safeguard = own) ∧
    ∃ simulator, ∀ secrets, ∀ H ∈ provers secrets,
      let Z := linkedProver iop iop' IsValid bound H secrets
      Z.QueryBound 0 (2 ^ 56) ∧
      (∀ hash x reference held steps, let keys := index.evaluate hash
      ((), steps) ∈ Z.possibleRuns hash keys ⟨(x, reference), held⟩ →
      ∃ (published : _ → Publication) (C C' : ℕ → Commitment)
        (randomness : (iop' 0).safeguard.EncodingRandomness × Salts),
      ∀ i, let ((D, D'), _) := published i
        (D = C (number i).weights ∧ D' = C' (number i).safeguard) ∧
        StaggeredPass iop i (x i) hash (keys i) (published i)
          (leftEntries steps) ∧
        let C₀ := ((iop' 0).commit (iop' 0).safeguard reference
          randomness).evaluate hash
        ∀ a, (.inr i, a) ∈ steps → ∃ strings part,
          a = (published i, (C₀, strings), [part]) ∧
          ((T i).accepts D C₀ ⟨H.batchLayout i, emptyRequest, strings,
            part⟩).evaluate hash = true) ∧
      ∀ steps : StepCount, Z.IsZeroKnowledge index simulator
        (errorUpTo (steps : ℕ) (error steps))

def New.linkedProversMayDiscloseLater : Prop :=
  ∀ (files : AuxiliaryFiles) {last : ℕ}
    (name : Fin (last + 1) → ProtocolName)
    (bound : Fin (last + 1) → ProofBound)
    (number : Fin (last + 1) → ForBoth ℕ),
    ProtocolName.RunLinked name bound number →
    let P i := publishedProtocols files (name i)
    let T i := sameWeightsProtocols files (name i)
    let iop i := (P i).iop
    let iop' i := (T i).iop
    let IsValid i := (P i).IsValid
    let index := allKeys iop
    let provers := (linkedProvers files name number).on
    let copies := ∑ i, ((bound i).links + 1)
    let error (steps : ℕ) : ℝ≥0∞ := (copies + 1) * steps / 2 ^ 156
    let Step := (Fin (last + 1) ⊕ Σ i, DisclosedStep (iop i)) ⊕ Fin (last + 1)
    let Common := Publication × Commitment × SharedProof
    ∃ simulator : StatefulSimulator _ _
        (Step × ℕ ⊕ ℕ × ℕ × (ProofRequest ⊕ ℕ))
        (Option Common × List SlotProof),
      (∀ state step batch batch', let S := simulator.simulateProof state
        S (.inl (step, batch)) = S (.inl (step, batch'))) ∧
      ∀ secrets, ∀ H ∈ provers secrets, ∀ steps : StepCount,
      let read : Step → Divided Step (ℕ × ProofRequest)
        | .inl (.inr ⟨i, step⟩) =>
          (.inl (.inr ⟨i, step.read.common⟩), step.read.items)
        | step => (step, [])
      let split : Publication × StepAnswer → Divided Common SlotProof
        | (shown, common, own) => ((shown, common), own)
      let Z := (linkedProver iop iop' IsValid bound H
        secrets).disclosingBitsLater read split steps
      let provingStep : (Step × ℕ ⊕ ℕ × ℕ × (ProofRequest ⊕ ℕ)) ×
          Option Common × List SlotProof → Option (Step × Option Common)
        | (.inl (step, _), common, _) => some (step, common)
        | (.inr _, _) => none
      (∀ hash, let keys := index.evaluate hash
      ∀ x instructions, ((), instructions) ∈ Z.possibleRuns hash keys x →
      let proved := instructions.filterMap provingStep
      ∀ (position slot bits : ℕ) common own,
        (.inr (position, slot, .inr bits), common, own) ∈ instructions →
        ∃ i p shown C' strings opening, proved[position]? =
            some (.inl (.inr ⟨i, .prove p []⟩), some (shown, C', strings)) ∧
          own = [([], opening)] ∧
          ((iop i).checkWithoutMessages shown.weightsCommitment C'
            ⟨slot, bits, opening⟩
            ⟨p, (keys i).verifierKey p, strings⟩).Passes hash) ∧
      Z.IsZeroKnowledge index simulator (errorUpTo ⊤ (error steps))

def New.linkedProversHideUnderPublishedReference : Prop :=
  ∀ (files : AuxiliaryFiles) {last : ℕ}
    (name : Fin (last + 1) → ProtocolName)
    (bound : Fin (last + 1) → ProofBound) (number : Fin (last + 1) → ForBoth ℕ)
    (coins : PublishedRandomness),
    ProtocolName.RunLinked name bound number →
    let P i := publishedProtocols files (name i)
    let T i := sameWeightsProtocols files (name i)
    let iop i := (P i).iop
    let iop' i := (T i).iop
    let IsValid i := (P i).IsValid
    let index := allKeys iop
    let provers := (linkedProvers files name number).on
    let copies := ∑ i, ((bound i).links + 1)
    let error (steps : ℕ) : ℝ≥0∞ := (copies + 1) * steps / 2 ^ 156
    let Z H secrets run := linkedProver iop iop' IsValid bound H secrets run
    (∀ H secrets,
      (∀ hash keys x, (Z H secrets coins.run).possibleRuns hash keys x ⊆
        (Z H secrets id).possibleRuns hash keys x) ∧
      ∀ t t', (Z H secrets id).QueryBound t t' →
        (Z H secrets coins.run).QueryBound t (t' + 2 ^ 45)) ∧
    ∀ given, ∀ H₀ ∈ provers given, ∀ reference, ∃ simulator, ∀ own : Set _,
      let secrets := own ×ˢ ({reference} : Set _)
      let alike := {H ∈ provers secrets | H.committer ≍ H₀.committer}
      ((provers secrets).Nonempty → alike.Nonempty) ∧
      ∀ H ∈ alike, ∀ steps : StepCount,
        (Z H secrets coins.run).IsZeroKnowledge index simulator
          (errorUpTo (steps : ℕ) (error steps))

def New.linkedProversFindBatchesProvable : Prop :=
  ∀ (files : AuxiliaryFiles) {last : ℕ}
    (name : Fin (last + 1) → ProtocolName)
    (bound : Fin (last + 1) → ProofBound)
    (number : Fin (last + 1) → ForBoth ℕ),
    ProtocolName.RunLinked name bound number →
    let iop i := (publishedProtocols files (name i)).iop
    let provers := (linkedProvers files name number).on
    (∀ secrets, ∀ H ∈ provers secrets, ∀ i x p requests,
      ¬ (name i).IsRestricted ∨
        (iop i).indexOf p < (name i).claim.lengthsAndBatchSizes.length →
      H.Provable i x p requests) ∧
    (∀ i own, ∃ x reference, x i = own ∧ ∃ H ∈ provers {(x, reference)},
      ∀ j p requests,
        (restrictedProvers files (name j)).Narrow (x j) p requests →
        H.Provable j (x j) p requests) ∧
    ∃ x, ∃ reference : (sameWeightsProtocols files (name 0)).iop.Safeguard,
      ∃ H ∈ provers {(x, reference)},
      ∀ i p requests, H.Provable i (x i) p requests

def New.restrictedProversAreCompleteAndZeroKnowledge : Prop :=
  ∀ (files : AuxiliaryFiles) (name : ProtocolName),
    name.IsRestricted →
    let P := publishedProtocols files name
    let restricted := (restrictedProvers files name).provers
    let Narrow := (restrictedProvers files name).Narrow
    ((∃ H ∈ restricted, ∀ x p requests,
        Narrow x p requests → H.Provable x p requests) ∧
      ∃ w, ∀ g p requests, Narrow (w, g) p requests) ∧
    (∃ shapes, P.FormsBatches shapes ∧ ∀ i < shapes.variants,
      ∃ j < shapes.variants, shapes.longest j = shapes.longest i ∧
        ∀ H ∈ restricted,
        ∀ x p requests, P.iop.indexOf p = j → H.Provable x p requests) ∧
    (∃ other : ProtocolName, ¬ other.IsRestricted ∧ other.claim = name.claim ∧
      ∀ i < name.claim.lengthsAndBatchSizes.length,
        explicitVerifier files other i = explicitVerifier files name i) ∧
    ∀ bound, name.claim.bound.Covers bound →
    ∃ simulator : StatefulSimulator _ _ (DisclosedStep P.iop) _,
      ∀ H ∈ restricted,
      let OnProvable x (_ : List (DisclosedStep P.iop)) step requests :=
        ∀ p disclosed, step = .prove p disclosed → H.Provable x p requests
      let Z := (P.iop.batchProver P.IsValid H.toProvers
        bound).restrictedTo OnProvable
      (Z.QueryBound (2 ^ 66) (2 ^ 55) ∧
        ∀ hash x published steps, let keys := P.iop.generateKeys.evaluate hash
          (published, steps) ∈ Z.possibleRuns hash keys x →
          P.iop.DisclosedPass x hash keys published steps) ∧
      let Hidden (steps : ℕ) error := Z.IsZeroKnowledge P.iop.generateKeys
        simulator (errorUpTo steps error)
      HoldsWithBatchErrors Hidden bound.links

end Statements.Surface
