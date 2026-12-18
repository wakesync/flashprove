-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Notion
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements

/-! **Indistinguishable provers.** For each value of the public parameters, take an indexer, two provers with a state (`StatefulProver`) and a number $N$ of proofs. The provers are _indistinguishable_ with error $\delta$ if the following holds.
Let $n_0, n_1, n_2, k \in \mathbb{N}$, and take any parameter-choosing adversary (`ParameterAdversary`) with $n_0$ and $n_1$ queries whose second choice is a pair of sessions (`StatefulProver.Session`) as follows.

- There is one session with each prover, within $n_2$ queries and $\min(k, N)$ proofs.
- The sessions have the same verifier and the same number of proofs.
- At each view, their environments pick the same instance, or both pick none.
There is one experiment for each prover, in which the adversary runs, and then the session with this prover (`StatefulProver.Session.real`). Its result consists of the parameters, the keys, the verifier and the view, or is empty if the indexer refuses. The statistical distance (`statisticalDistance`) between the two results is at most $\delta(n_0 + n_1 + n_2, k)$. -/
def StatefulProver.Indistinguishable {Parameters : Type}
    {Keys Published Instance Proof : Parameters → Type}
    (index : ∀ pp, DeterministicAlgorithm (Option (Keys pp)))
    (Z Z' : ∀ pp, StatefulProver
      (Keys pp) (Published pp) (Instance pp) (Proof pp))
    (N : Parameters → ℕ) (δ : ℕ → ℕ → ℝ≥0∞) : Prop :=
  ∀ (n₀ n₁ n₂ k : ℕ),
    let Choice pp := {x : (Z pp).Session n₂ (min k (N pp)) ×
        (Z' pp).Session n₂ (min k (N pp)) // let (S, S') := x
      S.verifier = S'.verifier ∧ S.proofs = S'.proofs ∧
        ∀ view, S.nextInstance view = S'.nextInstance view}
    ∀ chooser : ParameterAdversary Keys Choice n₀ n₁,
    let real (second : Bool) : RandomizedAlgorithm (Option (Σ pp, Keys pp ×
        (Published pp → InstanceVerifier (Instance pp) (Proof pp)) ×
        InstanceView (Published pp) (Instance pp) (Proof pp))) := do
      let (some ⟨pp, keys, x⟩, _) ← chooser.run index | pure none
      let (S, S') := x.val
      let view ← if second then S'.real keys else S.real keys
      pure (some ⟨pp, keys, S.verifier, view⟩)
    statisticalDistance (Prob (real (second := false)))
      (Prob (real (second := true))) ≤ δ (n₀ + n₁ + n₂) k

end Statements
