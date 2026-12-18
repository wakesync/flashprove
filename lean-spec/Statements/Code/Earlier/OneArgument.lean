-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Parts are from Alessandro Chiesa, Giacomo Fenzi and Guy Weissenberg (CREDITS.md).
import Statements.Notion
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements

/-! **An adversary after the indexer.** An indexer runs, and then an adversary, which is given the keys. The result is the keys with the adversary's choice, or nothing if the indexer refuses. -/
def afterIndexer {Keys Choice : Type} {n}
    (index : DeterministicAlgorithm (Option Keys))
    (adversary : Keys → Bounded n Choice) :
    RandomizedAlgorithm (Option (Keys × Choice)) := do
  let some keys ← index.toRandomized | pure none
  pure (some (keys, ← (adversary keys).val))

/-! **Rarely fooled extractors.** Take a preprocessing argument with extractors $\mathcal E$. Let a check of _candidate forgeries_ be given, which may read the keys and both commitments, and a condition that says which candidate forgeries are _wrong_ for what is extracted. The extractors are _rarely fooled_ with error $\varepsilon$ if the following holds.
Let a committer be given the keys, make at most $n$ hash queries, and return commitments $C$, $C'$ and a cheating prover, which makes at most $n'$ queries and returns a candidate forgery.
The indexer and the committer run (`afterIndexer`), with query log $Q$ (`Trace`), then the prover, and then the check.
With probability at most $\varepsilon(n + n')$ (`Prob`), the check passes and the candidate forgery is wrong for what $\mathcal E$ extracts from $C$, $C'$ and $Q$. -/
def PreprocessingArgument.Extractor.RarelyFooled {R}
    {A : PreprocessingArgument R} (extractor : A.Extractor) (ε : ℕ → ℝ≥0∞)
    {Answer : Type}
    (check : A.Keys → (C C' : A.Commitment) → Answer →
      DeterministicAlgorithm Bool)
    (Wrong : Option R.Model → Option R.Constraints → Answer → Prop) : Prop :=
  ∀ (n n' : ℕ) (committer : A.Keys →
      Bounded n ((A.Commitment × A.Commitment) × Bounded n' Answer)),
    Prob (do
        let (some (keys, (C, C'), prover), Q) ←
          (afterIndexer A.index committer).withTrace | pure False
        let answer ← prover.val
        let passes ← (check keys C C' answer).toRandomized
        pure (passes = true ∧
          Wrong (extractor.model C Q) (extractor.constraints C' Q) answer))
      {won | won} ≤ ε (n + n')

/-! **Binding.** A preprocessing argument is _binding_ with extractors and error $\varepsilon$ if these are rarely fooled (`PreprocessingArgument.Extractor.RarelyFooled`) in four ways.
A commit proof passes for the model's commitment, or for the constraints', and no member of the model class is extracted from it.
A model with an opening opens the model's commitment, or constraints with an opening open theirs, and this secret isn't what is extracted. -/
def PreprocessingArgument.Extractor.Binding {R} {A : PreprocessingArgument R}
    (extractor : A.Extractor) (ε : ℕ → ℝ≥0∞) : Prop :=
  extractor.RarelyFooled ε
    (fun keys C _ => A.model.verify keys.modelKey C)
    (fun model _ _ => ¬ ∃ w ∈ model, R.IsModel A.spec w) ∧
  extractor.RarelyFooled ε
    (fun keys _ C' => A.constraints.verify keys.constraintsKey C')
    (fun _ constraints _ => ¬ ∃ g ∈ constraints, R.AreConstraints A.spec g) ∧
  extractor.RarelyFooled ε
    (fun keys C _ (w, opening) => A.model.opens keys.modelKey C w opening)
    (fun model _ (w, _) => model ≠ some w) ∧
  extractor.RarelyFooled ε
    (fun keys _ C' (g, opening) =>
      A.constraints.opens keys.constraintsKey C' g opening)
    (fun _ constraints (g, _) => constraints ≠ some g)

/-! **Soundness.** A preprocessing argument is _sound_ with extractors and error $\varepsilon$ if these are rarely fooled (`PreprocessingArgument.Extractor.RarelyFooled`) as follows.

- A candidate forgery consists of two commit proofs, a key name, a request and a proof.
- The check passes if both commit verifiers and the verifier accept.
- The candidate forgery is wrong unless a model and constraints are extracted for which the request is satisfied (`IndexedRelation.Holds`). -/
def PreprocessingArgument.Extractor.Sound {R} {A : PreprocessingArgument R}
    (extractor : A.Extractor) (ε : ℕ → ℝ≥0∞) : Prop :=
  extractor.RarelyFooled ε
    (fun keys C C' ((π, π'), (key : A.KeyName), request, proof) => do
      pure ((← A.model.verify keys.modelKey C π) &&
        (← A.constraints.verify keys.constraintsKey C' π') &&
        (← A.verify (keys.verifierKey key) C C' request proof)))
    fun model constraints (_, _, request, _) =>
      ¬ ∃ w ∈ model, ∃ g ∈ constraints, R.Holds A.spec w g request

/-! **Zero knowledge.** Take an indexer, a prover with a state (`StatefulProver`), a simulator $\mathcal S$ (`StatefulSimulator`) and a number $N$ of proofs. The prover has _zero knowledge_ by $\mathcal S$ with error $\zeta$ if we have this for each adversary that is given the keys, makes at most $n$ hash queries and returns a session within $n'$ queries and $\min(k, N)$ proofs (`StatefulProver.Session`).
In the real experiment, the indexer and the adversary run (`afterIndexer`), and then the session (`StatefulProver.Session.real`).
In the simulated experiment, both run as before. Then $\mathcal S$ takes the place of the prover. A query of the verifier gets the answer that $\mathcal S$ has programmed, or else that of the hash function.
The statistical distance (`statisticalDistance`) between the results, which consist of the keys, the session and the view, is at most $\zeta(n + n', k)$. -/
def StatefulProver.Hides {Keys Published Instance Proof : Type}
    (Z : StatefulProver Keys Published Instance Proof)
    (index : DeterministicAlgorithm (Option Keys))
    (S : StatefulSimulator Keys Published Instance Proof)
    (N : ℕ) (ζ : ℕ → ℕ → ℝ≥0∞) : Prop :=
  ∀ (n n' k : ℕ) (adversary : Keys → Bounded n (Z.Session n' (min k N))),
    let real := do
      let some (keys, session) ← afterIndexer index adversary | pure none
      pure (some (keys, session, ← session.real keys))
    let simulated := do
      let some (keys, session) ← afterIndexer index adversary | pure none
      let (published, state) ← S.start keys
      let view ← (session.verifier published).steps (.sample · .done)
        (fun state input => match S.programmed state input with
          | some a => pure (a, state)
          | none => .query input fun a => pure (a, state))
        (fun state x _ => S.simulateProof state x)
        session.environment session.proofs { key := published } state
      pure (some (keys, session, view))
    statisticalDistance (Prob real) (Prob simulated) ≤ ζ (n + n') k

end Statements
