-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.Shared
import Statements.SpecSources
import Proofs.Extra.Guess
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements

/-! **Leakage bound: instances with few possible values reveal little about the secrets.** Let $Z_0, \dots, Z_n$ be families of provers with a state. Let each have zero knowledge with error $\zeta$, for the same indexers, simulators and numbers $N$ of proofs (`StatefulProver.ZeroKnowledge`).
Take a parameter-choosing adversary (`ParameterAdversary`) with $n_0$ and $n_1$ queries, whose second choice is a session with each $Z_i$, within $n_2$ queries and $\min(k, N)$ proofs (`StatefulProver.Session`). Let these sessions have the following properties.

- They have the same verifier and the same number of proofs.
- At each view, their environments give at most $m$ different instances, where giving nothing counts as one.
Take any function from parameters, keys, a verifier and a view to $\{0, \dots, n\}$. For a uniform $i$ in this set, the adversary runs, and then the session with $Z_i$ (`StatefulProver.Session.real`). The probability that the indexer makes keys and the function returns $i$ on the parameters, keys, verifier and view of this execution is at most
$$\frac{m^k}{n + 1} + \zeta(n_0 + n_1 + n_2, k).$$ -/
theorem instancesTellLittle {Parameters : Type}
    {Keys Published Instance Proof : Parameters → Type} (index) (n : ℕ)
    (Z : Fin (n + 1) → ∀ pp, StatefulProver
      (Keys pp) (Published pp) (Instance pp) (Proof pp)) (simulator N ζ)
    (hides : ∀ i, StatefulProver.ZeroKnowledge index (Z i) simulator N ζ)
    (n₀ n₁ n₂ k m : ℕ) (chooser : ParameterAdversary Keys (fun pp =>
      {x : ∀ i, (Z i pp).Session n₂ (min k (N pp)) //
        (∀ i, (x i).verifier = (x 0).verifier ∧
          (x i).proofs = (x 0).proofs) ∧ ∀ view, (Set.range fun i =>
            (x i).nextInstance view).ncard ≤ m}) n₀ n₁)
    (guess : ∀ pp, Keys pp →
      (Published pp → InstanceVerifier (Instance pp) (Proof pp)) →
      InstanceView (Published pp) (Instance pp) (Proof pp) → Fin (n + 1)) :
    (∑ i, Prob (do
        let (some ⟨pp, keys, x⟩, _) ← chooser.run index | pure False
        let view ← (x.val i).real keys
        pure (guess pp keys (x.val i).verifier view = i)) {won | won}) /
      (n + 1) ≤ m ^ k / (n + 1) + ζ (n₀ + n₁ + n₂) k := by
  with_reducible_and_instances exact @Proved.instancesTellLittle Parameters Keys Published Instance Proof index n Z simulator N ζ hides n₀ n₁ n₂ k m chooser guess

end Statements
