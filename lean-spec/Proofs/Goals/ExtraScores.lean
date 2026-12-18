-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The types of theorems, for their proofs. -/
import Statements.Code.FlashProveInterpreter
import Proofs.Earlier.Core
import Proofs.Earlier.Sites
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements

def Goal.instancesTellLittle : Prop :=
  ∀ {Parameters : Type}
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
      InstanceView (Published pp) (Instance pp) (Proof pp) → Fin (n + 1)),
    (∑ i, Prob (do
        let (some ⟨pp, keys, x⟩, _) ← chooser.run index | pure False
        let view ← (x.val i).real keys
        pure (guess pp keys (x.val i).verifier view = i)) {won | won}) /
      (n + 1) ≤ m ^ k / (n + 1) + ζ (n₀ + n₁ + n₂) k

end Statements
