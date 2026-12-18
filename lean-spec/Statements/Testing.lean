-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Running
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements

/-! **Testing provers.** Let $Z$ be a prover with a state (`StatefulProver`), and let $N \in \mathbb{N}$. The _testing prover_ tests each instance and witness itself, and refuses what $Z$ doesn't admit. It has the secrets and witnesses of $Z$, starts as $Z$ does, and stores the proved instances with their proofs.

- An instance is one of $Z$ with a truth value, the _proving decision_.
- The prover returns a proof or a _refusal note_. A refusal note is computed by a public deterministic oracle algorithm (`DeterministicAlgorithm`), which reads no secret, key or witness. Its inputs are the published value, the instances that were proved so far with their proofs, and the refused instance.
- After a list of proved instances, an instance and a witness _pass the admission test_ if the list has fewer than $N$ entries and $Z$ admits them after it.
If instance and witness pass the admission test, $Z$ proves them. Otherwise the prover returns the refusal note, and the state is unchanged. The proving decision isn't read.
An instance is admitted with a witness if its proving decision says whether they pass the admission test after the earlier instances whose proving decision is true. -/
def StatefulProver.testing {Keys Published Instance Proof Note : Type}
    (Z : StatefulProver Keys Published Instance Proof) (N : ℕ)
    (note : Published → List (Instance × Proof) → Instance →
      DeterministicAlgorithm Note) :
    StatefulProver Keys Published (Instance × Bool) (Proof ⊕ Note) :=
  let Passes secrets (proved : List Instance) x u :=
    proved.length < N ∧ Z.Admits secrets proved x u
  { Secrets := Z.Secrets
    Witness := Z.Witness
    State := Z.Secrets × Published × List (Instance × Proof) × Z.State
    start keys secrets := do
      let (published, state) ← Z.start keys secrets
      pure (published, secrets, published, [], state)
    prove := fun keys (secrets, published, proved, state) (x, _) u =>
      if Passes secrets (proved.map fun (y, _) => y) x u then do
        let (proof, state) ← Z.prove keys state x u
        pure (.inl proof, secrets, published, proved ++ [(x, proof)], state)
      else do
        pure (.inr (← (note published proved x).toRandomized),
          secrets, published, proved, state)
    Admits := fun secrets earlier (x, verdict) u => verdict ↔ Passes secrets
      (earlier.filterMap fun (y, passed) => if passed then some y else none)
      x u }

end Statements
