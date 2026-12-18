-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The types of theorems in an earlier form, for the proofs in Proofs/Family. -/
import Statements.Code.RestrictedBoxes
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements

def Stated.restrictedProversAreCompleteAndHide : Prop :=
  ∀
    (files : AuxiliaryFiles) (name : Published),
    name ∈ Published.restricted →
    let P := (publishedProtocols files).protocol name
    (∃ H Provable, (H, Provable) ∈ (restrictedProvers files name).pairs ∧
      ∃ w, ∀ g p requests, Provable (w, g) p requests) ∧
    (∃ shapes, P.FormsBatches shapes ∧ ∀ i < shapes.variants,
      ∃ j < shapes.variants, shapes.longest j = shapes.longest i ∧
        ∀ H Provable, (H, Provable) ∈ (restrictedProvers files name).pairs →
        ∀ x p requests, P.iop.indexOf p = j → Provable x p requests) ∧
    (∃ other ∉ Published.restricted, other.claim = name.claim ∧
      ∀ logging, ∀ i < name.claim.lengths.length,
        explicitVerifier files other logging i =
          explicitVerifier files name logging i) ∧
    ∀ chosen, name.claim.bound.Covers chosen →
    ∃ simulator : StatefulSimulator _ _ (DisclosedStep P.iop) _,
      ∀ H Provable, (H, Provable) ∈ (restrictedProvers files name).pairs →
      let Y := P.iop.batchProver P.IsValid H chosen .univ
      let Z := Y.restrictedTo fun x _ step requests =>
        ∀ p disclosed, step = some (p, disclosed) → Provable x.val p requests
      (Z.QueryBound (2 ^ 66) (2 ^ 55) ∧
        ∀ hash, ∀ keys ∈ P.iop.generateKeys.evaluate hash,
        ∀ n k (session : Z.Session n k),
        ∀ view ∈ ((session.real keys).run hash).support,
          P.iop.DisclosedPass session.secrets.val hash keys.commitKeys
            keys.indexKey view) ∧
      WithBatchErrors (Z.Hides P.iop.generateKeys simulator) chosen.links

def Stated.restrictedBoundEnforcingProversAreCompleteAndHide : Prop :=
  ∀
    (files : AuxiliaryFiles) (name : Published),
    name ∈ Published.restricted →
    let P := (publishedProtocols files).protocol name
    ∀ chosen, name.claim.bound.Covers chosen →
    ∃ simulator : StatefulSimulator _ _ (BatchInstruction P.iop) _,
      (∀ state p number number', let S := simulator.simulateProof state
        S (.inl (some (p, number))) = S (.inl (some (p, number')))) ∧
      ∀ H Provable, (H, Provable) ∈ (restrictedProvers files name).pairs →
      let Y := P.iop.boundEnforcingProver P.IsCorrectlyScored H chosen .univ
      let Z t := (Y t).restrictedTo fun (x, batches) earlier instruction _ =>
        ∀ p number, Sum.inl (some (p, number)) ∈ instruction :: earlier →
          Provable x.val p (batches number)
      (∀ t, (Z t).QueryBound (2 ^ 66) (2 ^ 55) ∧
        ∀ hash, ∀ keys ∈ P.iop.generateKeys.evaluate hash,
        ∀ own batches published instructions, (published, instructions) ∈
            (Z t).possibleRuns hash keys (own, batches) →
          P.iop.InstructionsPass chosen own.val hash keys published
            instructions) ∧
      WithBatchErrors (fun t error => ∀ instructions, (Z t).Hides
        P.iop.generateKeys simulator instructions error) chosen.links

end Statements
