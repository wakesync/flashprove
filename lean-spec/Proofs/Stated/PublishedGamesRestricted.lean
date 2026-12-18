-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The types of theorems of Theorems/PublishedGamesRestricted.lean as the page states them, for the proofs in Proofs/Family. -/
import Proofs.Earlier.Page.ArgumentGames
import Statements.Code.LinkedBoxes
import Statements.Code.RestrictedBoxes
import Proofs.Earlier.Page.GameErrors
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements

def Stated.restrictedProversAreCompleteAndZeroKnowledge : Prop :=
  ∀
    (files : AuxiliaryFiles) (name : Published),
    name ∈ Published.restricted →
    let P := (publishedProtocols files).protocol name
    let restricted := (restrictedProvers files name).pairs
    let Narrow := (restrictedProvers files name).Narrow
    ((∃ provers Provable, (provers, Provable) ∈ restricted ∧
      ∀ x p requests, Narrow x p requests → Provable x p requests) ∧
      ∃ w, ∀ g p requests, Narrow (w, g) p requests) ∧
    (∃ shapes, P.FormsBatches shapes ∧ ∀ i < shapes.variants,
      ∃ j < shapes.variants, shapes.longest j = shapes.longest i ∧
        ∀ provers Provable, (provers, Provable) ∈ restricted →
        ∀ x p requests, P.iop.indexOf p = j → Provable x p requests) ∧
    (∃ other ∉ Published.restricted, other.claim = name.claim ∧
      ∀ logging, ∀ i < name.claim.lengths.length,
        explicitVerifier files other logging i =
          explicitVerifier files name logging i) ∧
    ∀ chosen, name.claim.bound.Covers chosen →
    ∃ simulator : StatefulSimulator _ _ (DisclosedStep P.iop) _,
      ∀ provers Provable, (provers, Provable) ∈ restricted →
      let Y := P.iop.batchProver P.IsValid provers chosen .univ
      let Z := Y.restrictedTo fun x _ step requests =>
        ∀ p disclosed, step = some (p, disclosed) → Provable x.val p requests
      (Z.QueryBound (2 ^ 66) (2 ^ 55) ∧
        ∀ hash, ∀ keys ∈ P.iop.generateKeys.evaluate hash,
        ∀ t k (session : Z.Session t k),
        ∀ view ∈ ((session.real keys).run hash).support,
          P.iop.DisclosedPass session.secrets.val hash keys.commitKeys
            keys.indexKey view) ∧
      HoldsWithBatchErrors
        (Z.IsZeroKnowledge P.iop.generateKeys simulator) chosen.links

def Stated.restrictedBoundEnforcingProversAreZeroKnowledge : Prop :=
  ∀
    (files : AuxiliaryFiles) (name : Published),
    name ∈ Published.restricted →
    let P := (publishedProtocols files).protocol name
    ∀ chosen, name.claim.bound.Covers chosen →
    ∃ simulator : StatefulSimulator _ _ (BatchInstruction P.iop) _,
      (∀ state p number number', let S := simulator.simulateProof state
        S (.inl (some (p, number))) = S (.inl (some (p, number')))) ∧
      ∀ provers Provable,
        (provers, Provable) ∈ (restrictedProvers files name).pairs →
      let Y := P.iop.boundEnforcingProver P.IsCorrectlyScored provers chosen
        .univ
      let Z steps := (Y steps).restrictedTo
        fun (x, batches) earlier instruction _ => ∀ p number,
          Sum.inl (some (p, number)) ∈ instruction :: earlier →
          Provable x.val p (batches number)
      (∀ steps, (Z steps).QueryBound (2 ^ 66) (2 ^ 55) ∧
        ∀ hash, ∀ keys ∈ P.iop.generateKeys.evaluate hash,
        ∀ own batches published instructions, (published, instructions) ∈
            (Z steps).possibleRuns hash keys (own, batches) →
          P.iop.InstructionsPass chosen own.val hash keys published
            instructions) ∧
      let Hidden steps ζ := ∀ instructions, (Z steps).IsZeroKnowledge
        P.iop.generateKeys simulator instructions ζ
      HoldsWithBatchErrors Hidden chosen.links

def Stated.linkedProversFindBatchesProvable : Prop :=
  ∀
    (files : AuxiliaryFiles) {last : ℕ}
    (name : Fin (last + 1) → PublishedSameWeights)
    (chosen : Fin (last + 1) → ChosenProofBound)
    (number : Fin (last + 1) → ForBoth ℕ),
    PublishedSameWeights.RunTogether name chosen number →
    let served i := (name i).claim.served
    let iop i := ((publishedProtocols files).protocol (served i)).iop
    let provers := (linkedProvers files name number).on
    (∀ secrets, ∀ J ∈ provers secrets, ∀ i x p requests,
      served i ∉ Published.restricted ∨
        (iop i).indexOf p < (served i).claim.lengths.length →
      J.Provable i x p requests) ∧
    (∀ i own, ∃ z, z.1 i = own ∧ ∃ J ∈ provers {z}, ∀ j p requests,
      (restrictedProvers files (served j)).Narrow (z.1 j) p requests →
      J.Provable j (z.1 j) p requests) ∧
    ∃ x, ∃ reference : (sameWeightsProtocols files (name 0)).iop.Safeguard,
      ∃ J ∈ provers {(x, reference)},
      ∀ i p requests, J.Provable i (x i) p requests

end Statements
