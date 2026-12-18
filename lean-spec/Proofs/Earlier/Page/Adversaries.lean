-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Parts are from Alessandro Chiesa, Giacomo Fenzi and Guy Weissenberg (CREDITS.md).
import Statements.Surface.Common
import Statements.Code.Earlier.OneArgument
import Statements.Repeated
import Statements.Stable
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements

/-! **Two-stage adversaries.** -/
structure StatefulAdversary (Input Commitments : Type) (tC : ℕ)
    (Prover : Type) where
  State : Type
  committer : Input → Bounded tC (Commitments × State)
  prover : State → Prover

/-! **Adaptive algorithms with bounds.** -/
abbrev BoundedAdaptive (t k : ℕ) (Submission Response : Type) : Type :=
  {prover : AdaptiveAdversary Submission Response // prover.Bound t k}

/-! **Binding of a commitment scheme.** -/
def CommitmentScheme.Binding {Secret Key Commitment Proof Keys : Type}
    (S : CommitmentScheme Secret Key Commitment Proof)
    (index : DeterministicAlgorithm (Option Keys)) (commitKey : Keys → Key)
    (extractor : Commitment → Trace → Option Secret)
    (ε : (tC tP : ℕ) → ℝ≥0∞) : Prop :=
  ∀ (tC tP : ℕ) (adversary :
      StatefulAdversary Keys Commitment tC
        (Bounded tP (Secret × S.Opening))),
    Prob (do
        let (some (keys, C, state), tr) ←
          (afterIndexer index adversary.committer).withTrace | pure False
        let (secret, opening) ← (adversary.prover state).val
        let opens ← (S.opens (commitKey keys) C secret opening).toRandomized
        pure (opens = true ∧ extractor C tr ≠ some secret))
      {won | won} ≤ ε tC tP

/-! **Knowledge soundness of commit proofs.** -/
def CommitmentScheme.ProofsKnowledgeSound
    {Secret Key Commitment Proof Keys : Type}
    (S : CommitmentScheme Secret Key Commitment Proof)
    (index : DeterministicAlgorithm (Option Keys)) (commitKey : Keys → Key)
    (IsMember : Secret → Prop)
    (extractor : Commitment → Trace → Option Secret)
    (ε : (tC tP : ℕ) → ℝ≥0∞) : Prop :=
  ∀ (tC tP : ℕ) (adversary :
      StatefulAdversary Keys Commitment tC (Bounded tP Proof)),
    Prob (do
        let (some (keys, C, state), tr) ←
          (afterIndexer index adversary.committer).withTrace | pure False
        let proof ← (adversary.prover state).val
        let accepted ← (S.verify (commitKey keys) C proof).toRandomized
        pure (accepted = true ∧ ¬ ∃ secret ∈ extractor C tr, IsMember secret))
      {won | won} ≤ ε tC tP

/-! **Binding to values.** -/
def BindingToValues {Secret Randomness Value : Type}
    (commit : Secret → Randomness → DeterministicAlgorithm Commitment)
    (value : Secret → Value)
    (extractor : Commitment → Trace → Option Value)
    (ε : (tC tP : ℕ) → ℝ≥0∞) : Prop :=
  ∀ (tC tP : ℕ) (adversary :
      StatefulAdversary Unit Commitment tC
        (Bounded tP (Secret × Randomness))),
    Prob (do
        let ((C, state), tr) ← (adversary.committer ()).val.withTrace
        let (secret, randomness) ← (adversary.prover state).val
        let recomputed ← (commit secret randomness).toRandomized
        pure (recomputed = C ∧ extractor C tr ≠ some (value secret)))
      {won | won} ≤ ε tC tP

/-! **The ideal execution of a session.** -/
def StatefulProver.Session.simulated {Keys Published Instance Proof}
    {Z : StatefulProver Keys Published Instance Proof} {t k}
    (session : Z.Session t k)
    (S : StatefulSimulator Keys Published Instance Proof) (keys : Keys) :
    RandomizedAlgorithm (InstanceView Published Instance Proof) := do
  let draw (bound : ℕ) := RandomizedAlgorithm.sample bound .done
  let answer (state : S.State) (input : BitString) := do
    match S.programmed state input with
    | some programmed => pure (programmed, state)
    | none => pure (← RandomizedAlgorithm.query input .done, state)
  let prove (state : S.State) (x : Instance) (_ : Z.Witness) :=
    S.simulateProof state x
  let (published, state) ← S.start keys
  (session.verifier published).steps draw answer prove
    session.environment session.proofs { key := published } state

/-! **Zero knowledge.** -/
def StatefulProver.IsZeroKnowledge {Keys Published Instance Proof : Type}
    (Z : StatefulProver Keys Published Instance Proof)
    (index : DeterministicAlgorithm (Option Keys))
    (S : StatefulSimulator Keys Published Instance Proof)
    (N : ℕ) (ζ : (t t' k : ℕ) → ℝ≥0∞) : Prop :=
  ∀ (t t' k : ℕ) (adversary : Keys → Bounded t (Z.Session t' (min k N))),
    let real := do
      let some (keys, session) ← afterIndexer index adversary | pure none
      let view ← session.real keys
      pure (some (keys, session, view))
    let ideal := do
      let some (keys, session) ← afterIndexer index adversary | pure none
      let view ← session.simulated S keys
      pure (some (keys, session, view))
    statisticalDistance (Prob real) (Prob ideal) ≤ ζ t t' k

end Statements
