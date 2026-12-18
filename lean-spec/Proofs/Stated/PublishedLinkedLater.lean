-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The types of theorems in an earlier form, for the proofs in Proofs/Family. -/
import Statements.Code.LinkedBoxes
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements

def Stated.publishedLinkedProversDiscloseLater : Prop :=
  ∀
    (files : AuxiliaryFiles) {last : ℕ}
    (name : Fin (last + 1) → PublishedSameWeights)
    (chosen : Fin (last + 1) → ChosenProofBound)
    (number : Fin (last + 1) → ForBoth ℕ),
    PublishedSameWeights.RunTogether name chosen number →
    let N := ∑ i, ((chosen i).links + 1)
    let P i := (publishedProtocols files).protocol (name i).claim.served
    let T i := sameWeightsProtocols files (name i)
    let index := allIndexers fun i => (P i).iop.generateKeys
    ∃ simulator : StatefulSimulator _ _ (_ × ℕ ⊕ _) _,
      (∀ state step batch batch', let S := simulator.simulateProof state
        S (.inl (step, batch)) = S (.inl (step, batch'))) ∧
      ∀ secrets,
      ∀ H ∈ (linkedProvers files name number).on secrets,
      ∀ t : StepCount,
      let Z := (linkedProver (P · |>.iop) (T · |>.iop) (P · |>.IsValid)
          chosen H secrets).disclosingBitsLater
        (fun | .inl (.inr ⟨i, step⟩) =>
                 (.inl (.inr ⟨i, step.read.common⟩), step.read.items)
             | step => (step, []))
        (fun (shown, strings, own) => ((shown, strings), own)) t
      (∀ hash, ∀ keys ∈ index.evaluate hash, ∀ n k (session : Z.Session n k),
      ∀ view ∈ ((session.real keys).run hash).support,
      let steps := view.proofs.filterMap fun (instruction, common, _) =>
        instruction.getLeft?.map fun (step, _) => (step, common)
      ∀ m slot bits common own,
        (.inr (m, slot, .inr bits), common, own) ∈ view.proofs →
        ∃ i p shown strings opening, steps[m]? =
            some (.inl (.inr ⟨i, some (p, [])⟩), some (shown, strings)) ∧
          own = [([], opening)] ∧
          (decides ((P i).iop.checkWithoutMessages shown.commitment
            strings.safeguardCommitment ⟨slot, bits, opening⟩
            (p, (keys i).indexKey p, strings))).evaluate hash) ∧
      ∀ instructions, Z.Hides index simulator instructions fun n _ =>
        if n ≤ 2 ^ 64 then (N + 1) * (t : ℕ) / 2 ^ 156 else 1

def Stated.publishedReferenceWeightsMayBePublic : Prop :=
  ∀
    (files : AuxiliaryFiles) {last : ℕ}
    (name : Fin (last + 1) → PublishedSameWeights)
    (chosen : Fin (last + 1) → ChosenProofBound)
    (number : Fin (last + 1) → ForBoth ℕ)
    (coins : PublishedRandomness),
    PublishedSameWeights.RunTogether name chosen number →
    let N := ∑ i, ((chosen i).links + 1)
    let P i := (publishedProtocols files).protocol (name i).claim.served
    let T i := sameWeightsProtocols files (name i)
    let index := allIndexers fun i => (P i).iop.generateKeys
    let provers := (linkedProvers files name number).on
    let Z H secrets run := linkedProver (P · |>.iop) (T · |>.iop)
      (P · |>.IsValid) chosen H secrets run
    (∀ H secrets,
      (∀ hash keys x, (Z H secrets coins.run).possibleRuns hash keys x ⊆
        (Z H secrets id).possibleRuns hash keys x) ∧
      ∀ a b, (Z H secrets id).QueryBound a b →
        (Z H secrets coins.run).QueryBound a (b + 2 ^ 45)) ∧
    ∀ given, ∀ H₀ ∈ provers given, ∀ m, ∃ simulator, ∀ own : Set _,
      let secrets := own ×ˢ ({m} : Set _)
      let alike := {H ∈ provers secrets | H.committer ≍ H₀.committer}
      ((provers secrets).Nonempty → alike.Nonempty) ∧
      ∀ H ∈ alike, ∀ t : StepCount,
        (Z H secrets coins.run).Hides index simulator t fun n _ =>
          if n ≤ 2 ^ 64 then (N + 1) * (t : ℕ) / 2 ^ 156 else 1

end Statements
