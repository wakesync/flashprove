-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The types of theorems in an earlier form, for the proofs in Proofs/Family. -/
import Statements.Code.LinkedBoxes
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements

def Stated.publishedLinkedProversAreCompleteAndHide : Prop :=
  ∀
    (files : AuxiliaryFiles) {last : ℕ}
    (name : Fin (last + 1) → PublishedSameWeights)
    (chosen : Fin (last + 1) → ChosenProofBound)
    (number : Fin (last + 1) → ForBoth ℕ),
    PublishedSameWeights.RunTogether name chosen number →
    let N := ∑ i, ((chosen i).links + 1)
    let P i := (publishedProtocols files).protocol (name i).claim.served
    let T i := sameWeightsProtocols files (name i)
    let provers := (linkedProvers files name number).on
    ((allIndexers fun i =>
        (P i).iop.generateKeys).toRandomized.QueryBound (2 ^ 60) ∧
      ∀ secrets, ∀ H ∈ provers secrets, H.draw.QueryBound 0 ∧
        (∀ m, (H.committer m).QueryBound 0) ∧
        ∀ i, (H.provers i).DrawWithoutQueries ∧
          ∀ memory m ρ, (H.onlineProver i memory m ρ).QueryBound 0) ∧
    (∀ y ∈ (T 0).domain, ∃ x, (provers {(x, y.safeguard)}).Nonempty) ∧
    (∀ i w (g : ∀ j, Option (P j).iop.Safeguard),
      Set.InjOn (number · |>.safeguard) {j | (g j).isSome} →
      ∃ x m, (provers {(x, m)}).Nonempty ∧ (x i).weights = w ∧
        ∀ j, ∀ own ∈ g j, (x j).safeguard = own) ∧
    ∃ simulator, ∀ secrets, ∀ H ∈ provers secrets,
      let Z := linkedProver (P · |>.iop) (T · |>.iop) (P · |>.IsValid)
        chosen H secrets
      let index := allIndexers fun i => (P i).iop.generateKeys
      Z.QueryBound 0 (2 ^ 56) ∧
      (∀ hash, ∀ keys ∈ index.evaluate hash, ∀ n k (session : Z.Session n k),
      ∀ view ∈ ((session.real keys).run hash).support,
      let (x, m) := session.secrets.val
      ∃ (published : _ → Publication) (C C' : ℕ → Commitment) (randomness : _),
      ∀ i, let (own, strings) := published i
        (own, strings.safeguardCommitment) =
          (C (number i).weights, C' (number i).safeguard) ∧
        (strings.weights.key, strings.safeguard.key) = (keys i).commitKeys ∧
        ((P i).iop.checkPublished (own, strings.safeguardCommitment)
          strings).evaluate hash = true ∧
        (∀ a, (.inl (.inl i), a) ∈ view.proofs →
          a = (published i, strings, [])) ∧
        (∀ step shown answer,
          (.inl (.inr ⟨i, step⟩), shown, answer) ∈ view.proofs →
            shown = published i) ∧
        (P i).iop.DisclosedPass (x i) hash
          (keys i).commitKeys (keys i).indexKey
          { key := published i
            proofs := view.proofs.filterMap fun (step, _, answer) =>
              (step.getLeft?.bind (·.getRight?)).bind fun ⟨j, step⟩ =>
                if h : j = i then some (h ▸ step, answer) else none } ∧
        let M := ((T 0).iop.commitSafeguard m randomness).evaluate hash
        ∀ a, (.inr i, a) ∈ view.proofs → ∃ strings slotString opening,
          a = (published i, strings, [(slotString, opening)]) ∧
          ((T i).accepts own M (H.batchLayout i, emptyRequest,
            { strings with slotString }, opening)).evaluate hash = true) ∧
      ∀ t : StepCount, Z.Hides index simulator t fun n _ =>
        if n ≤ 2 ^ 64 then (N + 1) * (t : ℕ) / 2 ^ 156 else 1

end Statements
