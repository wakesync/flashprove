-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Written by a script: the types of the theorems of Theorems/Surface/Enforcing.lean. -/
import Statements.Surface.Code.Boxes
import Statements.Surface.Enforcing

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements.Surface
open KL

def New.publishedSlotOpeningIsZeroKnowledge : Prop :=
  ∀ (files : AuxiliaryFiles) (name : ProtocolName),
    let P := publishedProtocols files name
    ∀ bound, name.claim.bound.Covers bound → ∃ simulator, ∀ H ∈ P.provers,
      let Z := (P.iop.batchProver P.IsValid H bound).openingSlots id
        DisclosedStep.disclosing
      (∀ hash, let keys := P.iop.generateKeys.evaluate hash
        ∀ x published steps, (published, steps) ∈ Z.possibleRuns hash keys x →
          P.iop.OpenedPass x hash keys published steps) ∧
      let Hidden (steps : ℕ) error := Z.IsZeroKnowledge P.iop.generateKeys
        simulator (errorUpTo steps error)
      HoldsWithBatchErrors Hidden bound.links

def New.publishedBoundEnforcingProversAreZeroKnowledge : Prop :=
  ∀ (files : AuxiliaryFiles) (name : ProtocolName),
    let P := publishedProtocols files name
    ∀ bound, name.claim.bound.Covers bound →
    ∃ simulator : StatefulSimulator _ _ (BatchInstruction P.iop) _,
      (∀ state p number number', let S := simulator.simulateProof state
        S (.inl (some (p, number))) = S (.inl (some (p, number')))) ∧
      ∀ H ∈ P.provers,
      let Z := P.iop.boundEnforcingProver P.IsCorrectlyScored H bound
      (∀ steps, (Z steps).QueryBound (2 ^ 66) (2 ^ 55) ∧
        ∀ hash, let keys := P.iop.generateKeys.evaluate hash
        ∀ x batches published instructions, (published, instructions) ∈
            (Z steps).possibleRuns hash keys (x, batches) →
          P.iop.InstructionsPass bound x hash keys published instructions) ∧
      let Hidden steps error := (Z steps).IsZeroKnowledge
        P.iop.generateKeys simulator (errorUpTo ⊤ error)
      HoldsWithBatchErrors Hidden bound.links

def New.publishedLateSlotOpeningIsZeroKnowledge : Prop :=
  ∀ (files : AuxiliaryFiles) (name : ProtocolName),
    let protocol := publishedProtocols files name
    let P := protocol.iop
    let bitsAt := publishedSlotBits files name
    (let revealed (block : Dsl.Constraints) := block.reveal.length
    ∀ p x messages slot, bitsAt p x messages slot <
      2 ^ ((protocol.spec.blocks.map revealed).sum + 1)) ∧
    ∀ bound, name.claim.bound.Covers bound →
    let Z (H : P.Provers) steps := P.slotOpeningProver
      protocol.IsCorrectlyScored bitsAt H bound steps
    (∀ H ∈ protocol.provers, ∀ steps,
      (Z H steps).QueryBound (2 ^ 66) (2 ^ 55) ∧
      ∀ hash, let keys := P.generateKeys.evaluate hash
      ∀ x named C C' first proofs, (((C, C'), first), proofs) ∈
          (Z H steps).possibleRuns hash keys (x, named) →
        let instructions := leftEntries proofs
        (((C, C'), first), instructions) ∈ (P.boundEnforcingProver
          protocol.IsCorrectlyScored H bound steps).possibleRuns hash keys
            (x, named) ∧
        let stringsOf : StepAnswer × Bytes → Commitment × SharedProof
          | ((strings, _), _) => strings
        ∀ i p slot bits answer,
          (.inr (i, p, slot, bits), answer) ∈ proofs → ∃ number earlier,
          (leftEntries instructions)[i]? = some (some (p, number), earlier) ∧
          earlier.map stringsOf = answer.map stringsOf ∧
          ∀ a ∈ answer, let (((_, strings), parts), _) := a
            ∃ opening read, parts = [([], opening)] ∧
            (P.checkWithoutMessages C C' ⟨slot, read, opening⟩
              ⟨p, keys.verifierKey p, strings⟩).Passes hash ∧
            (∀ r ∈ (named number)[slot]?, P.WellFormed r.prompt r.output →
              read = bits ∧ bits = r.bits) ∧
            ∀ r disclosed, (.inr (i, p, slot, r), some disclosed) ∈
                instructions → let ((_, parts), _) := disclosed
              ∃ slotString, parts = [(slotString, opening)] ∧
                slotNumber slotString = slot) ∧
    ∃ simulator : StatefulSimulator ..,
      (∀ state p number number',
        let S number := simulator.simulateProof state
          (.inl (.inl (some (p, number))))
        S number = S number') ∧
      ∀ H ∈ protocol.provers,
      let Hidden steps error := (Z H steps).IsZeroKnowledge P.generateKeys
        simulator (errorUpTo ⊤ error)
      HoldsWithBatchErrors Hidden bound.links

def New.disclosingAndOpeningNeedNoQueries : Prop :=
  ∀ (P : HolographicIOP)
    (IsValid bitsAt H bound) (steps : ℕ),
    (P.boundEnforcingProver IsValid H bound steps).WorksAtMost
      (.range .inr) steps ∧
    (P.slotOpeningProver IsValid bitsAt H bound steps).WorksAtMost
      (Set.range (.inl ∘ .inl))ᶜ steps

def New.missingProofsAreRejected : Prop :=
    (∀ (P : HolographicIOP) hash r,
      (∀ C C' (proof : P.Proof) part, proof.shared.batch = [] →
        ¬ (P.checkAll C C' r proof part).Passes hash) ∧
      ∀ p key cm cm' copy copy' part, (P.verifyRequest p key cm cm' r
        (copy, copy', []) part).evaluate hash = false) ∧
    ∀ (P : ExplicitProtocol) shapes, P.FormsBatches shapes →
    ∀ IsValid H bound x earlier p (kept : List (ℕ × ProofRequest)),
      let Z := P.iop.batchProver IsValid H bound
      let (slots, _) := kept.unzip
      bound.Admits earlier (ProvingStep.prove p kept) → slots.Nodup →
      (∀ item ∈ kept, ∃ batch, Z.Admits x earlier (.prove p [item]) batch) →
      ∃ batch, Z.Admits x earlier (.prove p kept) batch

end Statements.Surface
