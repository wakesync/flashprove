-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Earlier.Page.PublishedGames
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements

/-! **Indistinguishable provers.** Let $\mathcal I$ be an indexer, $Z_0$ and $Z_1$ provers with a state (`StatefulProver`) and $N \in \mathbb N$. The provers are _indistinguishable_ with error $\delta$ if the following holds for all $t$, $t'$, $k$ and $\mathcal A$.
For each $K$, $\mathcal A(K)$ is a $t$-query algorithm that returns sessions $(S_0, S_1)$ (`StatefulProver.Session`) as follows.

- $S_b$ is a session with $Z_b$, within $t'$ queries and $\min(k, N)$ proofs.
- $S_0$ and $S_1$ have the same verifier $\tilde{\mathcal V}$ and the same number of proofs.
- At each view they have the same next instance, or both have none.
For $b \in \{0, 1\}$, let $\mathcal L_b$ be the law of $(K, \tilde{\mathcal V}, v)$, or of $\bot$ if $\mathcal I$ refuses, in (`afterIndexer`, `StatefulProver.Session.real`)
$$(K, S_0, S_1) \gets (\mathcal I; \mathcal A)^H; \quad v \gets \mathsf{Real}^H(S_b, K).$$
In statistical distance (`statisticalDistance`),
$$\Delta(\mathcal L_0, \mathcal L_1) \le \delta(t, t', k).$$ -/
def StatefulProver.IsIndistinguishableFrom
    {Keys Published Instance Proof : Type}
    (Z Z' : StatefulProver Keys Published Instance Proof)
    (index : DeterministicAlgorithm (Option Keys))
    (N : ℕ) (δ : (t t' k : ℕ) → ℝ≥0∞) : Prop :=
  ∀ (t t' k : ℕ) (adversary : Keys → Bounded t
      {x : Z.Session t' (min k N) × Z'.Session t' (min k N) //
        let (S, S') := x
        S.verifier = S'.verifier ∧ S.proofs = S'.proofs ∧
          ∀ view, S.nextInstance view = S'.nextInstance view}),
    let first := do
      let some (keys, ⟨(S, _), _⟩) ← afterIndexer index adversary | pure none
      let view ← S.real keys
      pure (some (keys, S.verifier, view))
    let second := do
      let some (keys, ⟨(_, S'), _⟩) ← afterIndexer index adversary | pure none
      let view ← S'.real keys
      pure (some (keys, S'.verifier, view))
    statisticalDistance (Prob first) (Prob second) ≤ δ t t' k

end Statements
