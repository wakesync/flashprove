-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The types of theorems of Theorems/PublishedGamesJoint.lean as the page states them, for the proofs in Proofs/Family. -/
import Statements.Code.LinkedBoxes
import Proofs.Earlier.Page.PublishedGamesJoint
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements

def Stated.jointProversAreCompleteAndZeroKnowledge : Prop :=
  ∀
    (files : AuxiliaryFiles) {last : ℕ}
    (name : Fin (last + 1) → Published) (chosen),
    Published.RunTogether name chosen →
    let protocol i := (publishedProtocols files).protocol (name i)
    let P i := (protocol i).iop
    (∀ i, (name i).claim.commitments.weights =
      (name 0).claim.commitments.weights) ∧
    (∀ i w, ∃ weights : ∀ j, (P j).Weights, weights i = w ∧
      ((publishedProtocols files).jointProvers name
        {x | ∀ j, (x j).weights = weights j}).Nonempty) ∧
    ∃ simulator, ∀ secrets,
    ∀ J ∈ (publishedProtocols files).jointProvers name secrets,
      let indexer i := (P i).generateKeys
      let index := allIndexers indexer
      let IsValid i := (protocol i).IsValid
      let Z := jointProver P IsValid chosen J secrets
      let own (i) : (Σ j, DisclosedStep (P j)) × StepAnswer →
          Option (DisclosedStep (P i) × StepAnswer)
        | (y, response) => do pure (← stepOf i y, response)
      (∀ hash, ∀ keys ∈ index.evaluate hash, ∀ t k (session : Z.Session t k),
      ∀ view ∈ ((session.real keys).run hash).support, ∀ i,
        (view.key i).commitment = (view.key 0).commitment ∧
        (P i).DisclosedPass (session.secrets.val i) hash
          (keys i).commitKeys (keys i).indexKey
          { key := view.key i, proofs := view.proofs.filterMap (own i) }) ∧
      let copies := ∑ i, ((chosen i).links + 1)
      ∀ steps : StepCount, Z.IsZeroKnowledge index simulator steps
        (upTo64 (9 * (copies + 1) * (steps : ℕ) / 2 ^ 160))

def Stated.staggeredProversAreCompleteAndZeroKnowledge : Prop :=
  ∀
    (files : AuxiliaryFiles) {last : ℕ}
    (name : Fin (last + 1) → Published) (chosen),
    Published.RunTogether name chosen →
    let P i := (publishedProtocols files).protocol (name i)
    let iop i := (P i).iop
    let IsValid i := (P i).IsValid
    let indexer i := (iop i).generateKeys
    ∃ simulator, ∀ secrets,
    ∀ J ∈ (publishedProtocols files).jointProvers name secrets,
      let Z := staggeredProver iop IsValid chosen J secrets
      let index := allIndexers indexer
      let own (i) : (Fin (last + 1) ⊕ Σ j, DisclosedStep (iop j)) ×
          Publication × StepAnswer →
          Option (DisclosedStep (iop i) × StepAnswer)
        | (y, _, response) => do pure (← stepOf i (← y.getRight?), response)
      (∀ hash, ∀ keys ∈ index.evaluate hash, ∀ t k (session : Z.Session t k),
      ∀ view ∈ ((session.real keys).run hash).support,
      ∃ published : _ → Publication, ∀ i, let (C, strings) := published i
        C = (published 0).commitment ∧
        (strings.weights.key, strings.safeguard.key) = (keys i).commitKeys ∧
        ((iop i).checkPublished (C, strings.safeguardCommitment)
          strings).evaluate hash = true ∧
        (∀ a, (.inl i, a) ∈ view.proofs → a = (published i, strings, [])) ∧
        (∀ step shown response,
          (.inr ⟨i, step⟩, shown, response) ∈ view.proofs →
            shown = published i) ∧
        (iop i).DisclosedPass (session.secrets.val i) hash
          (keys i).commitKeys (keys i).indexKey
          { key := published i, proofs := view.proofs.filterMap (own i) }) ∧
      let copies := ∑ i, ((chosen i).links + 1)
      ∀ steps : StepCount, Z.IsZeroKnowledge index simulator steps
        (upTo64 (9 * (copies + 1) * (steps : ℕ) / 2 ^ 160))

def Stated.jointProversMayDiscloseLater : Prop :=
  ∀
    (files : AuxiliaryFiles) {last : ℕ}
    (name : Fin (last + 1) → Published) (chosen),
    Published.RunTogether name chosen →
    let P i := (publishedProtocols files).protocol (name i)
    let iop i := (P i).iop
    let IsValid i := (P i).IsValid
    let indexer i := (iop i).generateKeys
    let ProvingStep := Σ i, DisclosedStep (iop i)
    ∃ simulator : StatefulSimulator _ _
        (ProvingStep × ℕ ⊕ ℕ × ℕ × ProofRequest) _,
      (∀ state step number number', let S := simulator.simulateProof state
        S (.inl (step, number)) = S (.inl (step, number'))) ∧
      ∀ secrets,
      ∀ J ∈ (publishedProtocols files).jointProvers name secrets,
      let Z := jointProver iop IsValid chosen J secrets
      let read : ProvingStep → Divided ProvingStep (ℕ × ProofRequest)
        | ⟨i, step⟩ => (⟨i, step.read.common⟩, step.read.items)
      let copies := ∑ i, ((chosen i).links + 1)
      ∀ (steps : StepCount) instructions,
        (Z.disclosingLater read id steps).IsZeroKnowledge
          (allIndexers indexer) simulator instructions
          (upTo64 (9 * (copies + 1) * (steps : ℕ) / 2 ^ 160))

def Stated.jointProversMayOpenSlots : Prop :=
  ∀
    (files : AuxiliaryFiles) {last : ℕ}
    (name : Fin (last + 1) → Published) (chosen : _ → ChosenProofBound)
    (together : Published.RunTogether name chosen),
    let protocol i := (publishedProtocols files).protocol (name i)
    let P i := (protocol i).iop
    ∃ simulator, ∀ secrets,
    ∀ J ∈ (publishedProtocols files).jointProvers name secrets,
      let indexer i := (P i).generateKeys
      let index := allIndexers indexer
      let IsValid i := (protocol i).IsValid
      let ProvingStep := Σ i, DisclosedStep (P i)
      let disclosing : ProvingStep → List (ℕ × ProofRequest) → ProvingStep
        | ⟨i, step⟩, more => ⟨i, step.disclosing more⟩
      let Z :=
        (jointProver P IsValid chosen J secrets).openingSlots id disclosing
      let Response := StepAnswer × List Bytes
      let own (i) : (ProvingStep × List (ℕ × ℕ)) × Response →
          Option ((DisclosedStep (P i) × List (ℕ × ℕ)) × Response)
        | ((y, opened), response) => do pure ((← stepOf i y, opened), response)
      (∀ hash, ∀ keys ∈ index.evaluate hash, ∀ t k (session : Z.Session t k),
      ∀ view ∈ ((session.real keys).run hash).support, ∀ i,
        (view.key i).commitment = (view.key 0).commitment ∧
        (P i).OpenedPass (session.secrets.val i) hash (keys i) (view.key i)
          (view.proofs.filterMap (own i))) ∧
      let copies : ℕ := ∑ i, ((chosen i).links + 1)
      ∀ steps : StepCount, Z.IsZeroKnowledge index simulator steps
        (upTo64 (9 * (copies + 1) * (steps : ℕ) / 2 ^ 160))

def Stated.batchProversHaveQueryBounds : Prop :=
  ∀
    (files : AuxiliaryFiles),
    (∀ name, let P := (publishedProtocols files).protocol name
      ∀ x ∈ P.provers, ∀ IsValid chosen secrets,
        (P.iop.batchProver IsValid x.provers chosen secrets).QueryBound
          (2 ^ 66) (2 ^ 55)) ∧
    ∀ last (name : Fin (last + 1) → Published) chosen,
      Published.RunTogether name chosen →
      let P i := ((publishedProtocols files).protocol (name i)).iop
      let indexer i := (P i).generateKeys
      (allIndexers indexer).toRandomized.QueryBound (2 ^ 71) ∧
      ∀ secrets,
      ∀ J ∈ (publishedProtocols files).jointProvers name secrets, ∀ IsValid,
        (jointProver P IsValid chosen J secrets).QueryBound
          (2 ^ 66) (2 ^ 55) ∧
        (staggeredProver P IsValid chosen J secrets).QueryBound
          0 (2 ^ 56)

def Stated.linkedProversAreCompleteAndZeroKnowledge : Prop :=
  ∀
    (files : AuxiliaryFiles) {last : ℕ}
    (name : Fin (last + 1) → PublishedSameWeights)
    (chosen : Fin (last + 1) → ChosenProofBound)
    (number : Fin (last + 1) → ForBoth ℕ),
    PublishedSameWeights.RunTogether name chosen number →
    let copies := ∑ i, ((chosen i).links + 1)
    let P i := (publishedProtocols files).protocol (name i).claim.served
    let T i := sameWeightsProtocols files (name i)
    let iop i := (P i).iop
    let iop' i := (T i).iop
    let IsValid i := (P i).IsValid
    let indexer i := (iop i).generateKeys
    let index := allIndexers indexer
    let provers := (linkedProvers files name number).on
    (index.toRandomized.QueryBound (2 ^ 60) ∧
      ∀ secrets, ∀ H ∈ provers secrets, H.draw.QueryBound 0 ∧
        (∀ reference, (H.committer reference).QueryBound 0) ∧
        ∀ i, (H.provers i).DrawWithoutQueries ∧
          ∀ memory reference ρ,
            (H.onlineProver i memory reference ρ).QueryBound 0) ∧
    (∀ y ∈ (T 0).domain, ∃ x, (provers {(x, y.safeguard)}).Nonempty) ∧
    (let safeguardNumber j := (number j).safeguard
    ∀ i w (g : ∀ j, Option (iop j).Safeguard),
      Set.InjOn safeguardNumber {j | (g j).isSome} →
      ∃ x reference, (provers {(x, reference)}).Nonempty ∧
        (x i).weights = w ∧
        ∀ j, ∀ own ∈ g j, (x j).safeguard = own) ∧
    ∃ simulator, ∀ secrets, ∀ H ∈ provers secrets,
      let Z := linkedProver iop iop' IsValid chosen H secrets
      let ownStep (i : Fin (last + 1)) :
          ((Fin (last + 1) ⊕ Σ j, DisclosedStep (iop j)) ⊕ Fin (last + 1)) ×
            Publication × StepAnswer →
          Option (DisclosedStep (iop i) × StepAnswer)
        | (y, _, response) => do
          pure (← stepOf i (← (← y.getLeft?).getRight?), response)
      Z.QueryBound 0 (2 ^ 56) ∧
      (∀ hash, ∀ keys ∈ index.evaluate hash, ∀ t k (session : Z.Session t k),
      ∀ view ∈ ((session.real keys).run hash).support,
      ∀ x reference, session.secrets.val = (x, reference) →
      ∃ (published : _ → Publication) (C C' : ℕ → Commitment)
        (randomness : (iop' 0).safeguard.EncodingRandomness × Salts),
      ∀ i, let (own, strings) := published i
        (own, strings.safeguardCommitment) =
          (C (number i).weights, C' (number i).safeguard) ∧
        (strings.weights.key, strings.safeguard.key) = (keys i).commitKeys ∧
        ((iop i).checkPublished (own, strings.safeguardCommitment)
          strings).evaluate hash = true ∧
        (∀ a, (.inl (.inl i), a) ∈ view.proofs →
          a = (published i, strings, [])) ∧
        (∀ step shown response,
          (.inl (.inr ⟨i, step⟩), shown, response) ∈ view.proofs →
            shown = published i) ∧
        (iop i).DisclosedPass (x i) hash
          (keys i).commitKeys (keys i).indexKey
          { key := published i
            proofs := view.proofs.filterMap (ownStep i) } ∧
        let M := ((iop' 0).commitSafeguard reference randomness).evaluate hash
        ∀ a, (.inr i, a) ∈ view.proofs → ∃ strings slotString opening,
          a = (published i, strings, [(slotString, opening)]) ∧
          ((T i).accepts own M (H.batchLayout i, emptyRequest,
            { strings with slotString }, opening)).evaluate hash = true) ∧
      ∀ steps : StepCount, Z.IsZeroKnowledge index simulator steps
        (upTo64 ((copies + 1) * (steps : ℕ) / 2 ^ 156))

def Stated.linkedProversMayDiscloseLater : Prop :=
  ∀
    (files : AuxiliaryFiles) {last : ℕ}
    (name : Fin (last + 1) → PublishedSameWeights)
    (chosen : Fin (last + 1) → ChosenProofBound)
    (number : Fin (last + 1) → ForBoth ℕ),
    PublishedSameWeights.RunTogether name chosen number →
    let copies := ∑ i, ((chosen i).links + 1)
    let P i := (publishedProtocols files).protocol (name i).claim.served
    let T i := sameWeightsProtocols files (name i)
    let iop i := (P i).iop
    let iop' i := (T i).iop
    let IsValid i := (P i).IsValid
    let indexer i := (iop i).generateKeys
    let index := allIndexers indexer
    ∃ simulator : StatefulSimulator _ _ (_ × ℕ ⊕ _) _,
      (∀ state step batch batch', let S := simulator.simulateProof state
        S (.inl (step, batch)) = S (.inl (step, batch'))) ∧
      ∀ secrets,
      ∀ H ∈ (linkedProvers files name number).on secrets,
      ∀ steps : StepCount,
      let Step := (Fin (last + 1) ⊕ Σ i, DisclosedStep (iop i)) ⊕ Fin (last + 1)
      let Common := Publication × ProofStrings
      let read : Step → Divided Step (ℕ × ProofRequest)
        | .inl (.inr ⟨i, step⟩) =>
          (.inl (.inr ⟨i, step.read.common⟩), step.read.items)
        | step => (step, [])
      let split : Publication × StepAnswer → Divided Common (Bytes × Bytes)
        | (shown, strings, own) => ((shown, strings), own)
      let Z := (linkedProver iop iop' IsValid chosen H
        secrets).disclosingBitsLater read split steps
      let provingStep : (Step × ℕ ⊕ ℕ × ℕ × (ProofRequest ⊕ ℕ)) ×
          Option Common × List (Bytes × Bytes) → Option (Step × Option Common)
        | (.inl (step, _), common, _) => some (step, common)
        | (.inr _, _) => none
      (∀ hash, ∀ keys ∈ index.evaluate hash, ∀ t k (session : Z.Session t k),
      ∀ view ∈ ((session.real keys).run hash).support,
      let proved := view.proofs.filterMap provingStep
      ∀ position slot bits common own,
        (.inr (position, slot, .inr bits), common, own) ∈ view.proofs →
        ∃ i p shown strings opening, proved[position]? =
            some (.inl (.inr ⟨i, some (p, [])⟩), some (shown, strings)) ∧
          own = [([], opening)] ∧
          (decides ((iop i).checkWithoutMessages shown.commitment
            strings.safeguardCommitment ⟨slot, bits, opening⟩
            (p, (keys i).indexKey p, strings))).evaluate hash) ∧
      ∀ instructions, Z.IsZeroKnowledge index simulator instructions
        (upTo64 ((copies + 1) * (steps : ℕ) / 2 ^ 156))

def Stated.linkedProversHideUnderPublishedReference : Prop :=
  ∀
    (files : AuxiliaryFiles) {last : ℕ}
    (name : Fin (last + 1) → PublishedSameWeights)
    (chosen : Fin (last + 1) → ChosenProofBound)
    (number : Fin (last + 1) → ForBoth ℕ)
    (coins : PublishedRandomness),
    PublishedSameWeights.RunTogether name chosen number →
    let copies := ∑ i, ((chosen i).links + 1)
    let P i := (publishedProtocols files).protocol (name i).claim.served
    let T i := sameWeightsProtocols files (name i)
    let iop i := (P i).iop
    let iop' i := (T i).iop
    let IsValid i := (P i).IsValid
    let indexer i := (iop i).generateKeys
    let index := allIndexers indexer
    let provers := (linkedProvers files name number).on
    let Z H secrets run := linkedProver iop iop' IsValid chosen H secrets run
    (∀ H secrets,
      (∀ hash keys x, (Z H secrets coins.run).possibleRuns hash keys x ⊆
        (Z H secrets id).possibleRuns hash keys x) ∧
      ∀ a b, (Z H secrets id).QueryBound a b →
        (Z H secrets coins.run).QueryBound a (b + 2 ^ 45)) ∧
    ∀ given, ∀ H₀ ∈ provers given, ∀ reference, ∃ simulator, ∀ own : Set _,
      let secrets := own ×ˢ ({reference} : Set _)
      let alike := {H ∈ provers secrets | H.committer ≍ H₀.committer}
      ((provers secrets).Nonempty → alike.Nonempty) ∧
      ∀ H ∈ alike, ∀ steps : StepCount,
        (Z H secrets coins.run).IsZeroKnowledge index simulator steps
          (upTo64 ((copies + 1) * (steps : ℕ) / 2 ^ 156))

end Statements
