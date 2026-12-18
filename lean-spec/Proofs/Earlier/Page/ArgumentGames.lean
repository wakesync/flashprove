-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Parts are from Alessandro Chiesa, Giacomo Fenzi and Guy Weissenberg (CREDITS.md).
import Proofs.Earlier.Page.Adversaries
import Proofs.Earlier.Page.BatchNotion
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements

/-! **Binding.** -/
def BatchArgument.Binding {R} (A : BatchArgument R)
    (E : A.Commitment → Trace → Option R.Model)
    (E' : A.Commitment → Trace → Option R.Constraints)
    (ε : (tC tP : ℕ) → ℝ≥0∞) : Prop :=
  (A.model.Binding A.index KeySet.modelKey E ε ∧
    A.constraints.Binding A.index KeySet.constraintsKey E' ε) ∧
  A.model.ProofsKnowledgeSound A.index KeySet.modelKey
    (R.IsModel A.spec) E ε ∧
  A.constraints.ProofsKnowledgeSound A.index KeySet.constraintsKey
    (R.AreConstraints A.spec) E' ε

/-! **Knowledge soundness.** -/
def BatchArgument.KnowledgeSound {R} (A : BatchArgument R)
    (E : A.Commitment → Trace → Option R.Model)
    (E' : A.Commitment → Trace → Option R.Constraints)
    (ε : (tC tP : ℕ) → ℝ≥0∞) : Prop :=
  ∀ (tC tP : ℕ) (adversary :
      StatefulAdversary A.Keys (A.Commitment × A.Commitment) tC
        (Bounded tP (A.CommitProof × A.CommitProof × Option A.Published ×
          A.KeyName × R.Request × A.Proof × A.Part))),
    Prob (do
        let (some (keys, (C, C'), state), tr) ←
          (afterIndexer A.index adversary.committer).withTrace | pure False
        let (π, π', renewal, key, request, proof, part) ←
          (adversary.prover state).val
        let ((D, _), D', _) := renewal.getD ((C, π), C', π')
        let committed ← (A.model.verify keys.modelKey C π).toRandomized
        let committed' ←
          (A.constraints.verify keys.constraintsKey C' π').toRandomized
        let linked ←
          (renewal.elim (pure true) (A.links keys C C')).toRandomized
        let accepted ← (A.verify (keys.verifierKey key) D D' request
          proof part).toRandomized
        pure (committed = true ∧ committed' = true ∧ linked = true ∧
          accepted = true ∧
          ¬ ∃ M ∈ E C tr, ∃ B ∈ E' C' tr, R.Holds A.spec M B request))
      {won | won} ≤ ε tC tP

/-! **The honest committer and prover.** -/
structure BatchArgument.Prover {R} (A : BatchArgument R) where
  (Model Constraints : Type)
  model : Model → R.Model
  constraints : Constraints → R.Constraints
  InDomain : Model → Constraints → Prop
  (ModelState State : Type)
  commitModel : A.CommitKey → Model →
    RandomizedAlgorithm ((A.Commitment × A.CommitProof) × ModelState)
  commitConstraints : A.CommitKey → ModelState → Constraints →
    RandomizedAlgorithm ((A.Commitment × A.CommitProof) × State)
  modelOpening : ModelState → A.model.Opening
  constraintsOpening : State → A.constraints.Opening
  renew : State → RandomizedAlgorithm (A.Published × State)
  prove : A.ProverKey → State → (batch : List (Option R.Request)) →
    RandomizedAlgorithm ((A.Proof × ((slot : ℕ) → A.Part)) × State)

/-! **Provers with few queries.** -/
def BatchArgument.Prover.QueryBound {R}
    {A : BatchArgument R} (prover : A.Prover) (t : ℕ) : Prop :=
  (∀ key w, (prover.commitModel key w).QueryBound t) ∧
  (∀ key state g,
    (prover.commitConstraints key state g).QueryBound t) ∧
  (∀ state, (prover.renew state).QueryBound t) ∧
  ∀ key state batch, (prover.prove key state batch).QueryBound t

/-! **Proving steps and their responses.** -/
abbrev BatchArgument.Step {R} (A : BatchArgument R) : Type :=
  Option (A.KeyName × List (ℕ × R.Request))
abbrev BatchArgument.Response {R} (A : BatchArgument R) : Type :=
  A.Published ⊕ A.Proof × List A.Part
def BatchArgument.latest {R} (A : BatchArgument R) (first : A.Published) :
    List (A.Step × A.Response) → A.Published
  | [] => first
  | (_, .inl renewed) :: later => A.latest renewed later
  | (_, .inr _) :: later => A.latest first later

/-! **The prover of an argument as a prover with a state.** -/
def BatchArgument.Prover.stateful {R}
    {A : BatchArgument R} (prover : A.Prover) (bound : ChosenProofBound) :
    StatefulProver A.Keys A.Published A.Step A.Response where
  Secrets := {x : prover.Model × prover.Constraints //
    let (w, g) := x; prover.InDomain w g}
  Witness := List (Option R.Request)
  State := prover.State
  start
    | keys, ⟨(w, g), _⟩ => do
      let (first, state) ← prover.commitModel keys.modelKey w
      let (second, state) ←
        prover.commitConstraints keys.constraintsKey state g
      pure ((first, second), state)
  prove
    | _, state, none, _ => do
      let (renewed, state) ← prover.renew state
      pure (.inl renewed, state)
    | keys, state, some (key, disclosed), batch => do
      let ((proof, part), state) ←
        prover.prove (keys.proverKey key) state batch
      let (slots, _) := disclosed.unzip
      pure (.inr (proof, slots.map part), state)
  Admits
    | ⟨(w, g), _⟩, earlier, step, batch =>
      bound.Admits earlier step ∧
      ∀ key disclosed, step = some (key, disclosed) → A.Serves key batch ∧
        (∀ r, some r ∈ batch →
          R.IsValid A.spec (prover.model w) (prover.constraints g) r) ∧
        ∀ slot r, (slot, r) ∈ disclosed → batch[slot]? = some (some r)

/-! **Completeness.** -/
def BatchArgument.Prover.Complete {R} {A : BatchArgument R}
    (prover : A.Prover) (bound : ChosenProofBound) : Prop :=
  ∀ hash : Hash, ∀ keys ∈ A.index.evaluate hash,
    (∀ w g, prover.InDomain w g →
      ∀ C π state, ((C, π), state) ∈
        ((prover.commitModel keys.modelKey w).run hash).support →
      ∀ C' π' state', ((C', π'), state') ∈
        ((prover.commitConstraints keys.constraintsKey state g).run
          hash).support →
      ∀ check ∈ [
          A.model.opens keys.modelKey C (prover.model w)
            (prover.modelOpening state),
          A.constraints.opens keys.constraintsKey C' (prover.constraints g)
            (prover.constraintsOpening state'),
          A.model.verify keys.modelKey C π,
            A.constraints.verify keys.constraintsKey C' π'],
        check.evaluate hash = true) ∧
    ∀ t k (session : (prover.stateful bound).Session t k),
      ∀ view ∈ ((session.real keys).run hash).support,
      ∀ earlier step response, earlier ++ [(step, response)] <+: view.proofs →
      let ((C, _), C', _) := view.key
      let ((D, _), D', _) := A.latest view.key earlier
      match step, response with
      | none, .inl renewed => (A.links keys C C' renewed).evaluate hash = true
      | some (key, disclosed), .inr (proof, parts) =>
        disclosed.length = parts.length ∧
        ∀ slot request part, ((slot, request), part) ∈ disclosed.zip parts →
          (A.verify (keys.verifierKey key) D D' request proof part).evaluate
            hash = true
      | _, _ => False

end Statements
