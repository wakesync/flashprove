-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Parts are from Alessandro Chiesa, Giacomo Fenzi and Guy Weissenberg (CREDITS.md).
import Statements.Notion
/-! Earlier definitions, which only proofs use. -/
set_option backward.isDefEq.respectTransparency.types true
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ENNReal Classical
namespace Statements

/-! **Simulators that answer all queries.** An _answering simulator_ keeps a state. It produces the published value, answers each hash query, and produces each proof from its instance, all by drawing from distributions. -/
structure AnsweringSimulator (Published Instance Proof : Type) where
  State : Type
  start : PMF (Published × State)
  answerQuery : State → BitString → PMF (Digest × State)
  simulateProof : State → Instance → PMF (Proof × State)

/-! **Zero knowledge for inputs that are fixed ahead.** Take an indexer that never refuses, a prover with a state (`StatefulProver`) and an answering simulator $\mathcal S$ (`AnsweringSimulator`). The prover has _zero knowledge for inputs fixed ahead_, by $\mathcal S$, within $n$ queries and $k$ proofs and with error $\varepsilon$, if the following holds for every such session (`StatefulProver.Session`).
In the real experiment, the indexer runs, and then the session (`StatefulProver.Session.real`).
In the simulated experiment, $\mathcal S$ takes the place of the prover and of the hash function.
The statistical distance between the views is at most $\varepsilon$, and $\mathcal S$ never gives two answers to one query (`Trace.Consistent`). This is weaker than `StatefulProver.ZeroKnowledge` in that parameters and secrets don't depend on the hash function, $\mathcal S$ sees the verifier's queries, and the verifier isn't handed the keys, which it can compute by its own queries. -/
def StatefulProver.ZeroKnowledgeAhead {Keys Published Instance Proof}
    (index : DeterministicAlgorithm Keys)
    (Z : StatefulProver Keys Published Instance Proof)
    (S : AnsweringSimulator Published Instance Proof)
    (n k : ℕ) (ε : ℝ≥0∞) : Prop :=
  ∀ session : Z.Session n k,
    let real := Prob do session.real (← index.toRandomized)
    let simulated : PMF (InstanceView Published Instance Proof) := do
      let (published, state) ← S.start
      (session.verifier published).steps (fun _ => PMF.uniformOfFintype _)
        S.answerQuery (fun state x _ => S.simulateProof state x)
        session.environment session.proofs { key := published } state
    statisticalDistance real simulated.toOuterMeasure ≤ ε ∧
      ∀ view ∈ simulated.support, view.trace.Consistent

end Statements
