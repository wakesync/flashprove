-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The types of theorems, for their proofs. -/
import Statements.Code.FlashProveInterpreter
import Statements.Code.VerifierCall
import Proofs.Earlier.Core
import Proofs.Earlier.Sites
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements

def Goal.hidingProversLookAlike : Prop :=
  ∀ {Parameters : Type}
    {Keys Published Instance Proof : Parameters → Type} (index)
    (Z Z' : ∀ pp, StatefulProver
      (Keys pp) (Published pp) (Instance pp) (Proof pp)) (simulator N ζ)
    (hides : StatefulProver.ZeroKnowledge index Z simulator N ζ)
    (hides' : StatefulProver.ZeroKnowledge index Z' simulator N ζ)
    (n₀ n₁ n₂ k : ℕ) (picker : ParameterAdversary Keys (fun pp =>
      {x : (Z pp).Session n₂ (min k (N pp)) ×
          (Z' pp).Session n₂ (min k (N pp)) //
        x.1.verifier = x.2.verifier ∧ x.1.proofs = x.2.proofs ∧ ∀ view,
          (x.1.environment view).map (·.1) =
            (x.2.environment view).map (·.1)}) n₀ n₁),
    let real (second : Bool) : RandomizedAlgorithm (Option (Σ pp, Keys pp ×
        (Published pp → InstanceVerifier (Instance pp) (Proof pp)) ×
        InstanceView (Published pp) (Instance pp) (Proof pp))) := do
      let (some ⟨pp, keys, x⟩, _) ← picker.run index | pure none
      let view ← if second then x.1.2.real keys else x.1.1.real keys
      pure (some ⟨pp, keys, x.1.1.verifier, view⟩)
    statisticalDistance (Prob (real false)) (Prob (real true)) ≤
      2 * ζ (n₀ + n₁ + n₂) k

def Goal.executableAcceptsHonestProofs : Prop :=
  ∀
    (pp : BatchProverParameters flashProveChecker flashProveTranslator)
    (published : pp.separators = pp.published.separators) (secrets)
    (x) (specified : x ∈ pp.translated.provers pp.proverDescription secrets)
    (keys) (made : keys ∈ pp.iop.generateKeys.evaluate blake2bHash)
    (same : ∀ p, let I := pp.translated
      I.key p = keys.indexKey p ∧
        (I.commitKey p (ofSafeguard := false),
          I.commitKey p (ofSafeguard := true)) = keys.commitKeys),
    let Z := pp.translated.batchProver pp.onTensors.IsValid x.provers
      pp.chosen secrets
    ∀ n k (session : Z.Session n k),
    ∀ view ∈ ((session.real keys).run blake2bHash).support,
    ∀ p disclosed strings own,
      (some (p, disclosed), strings, own) ∈ view.proofs →
    ∀ build logging (i : Fin pp.shapes.variants) bytes,
      pp.translated.batchLayout i bytes = some p →
      runVerifier pp.description build logging i bytes view.key.commitment
          strings (disclosed.zipWith (fun (_, r) pair => (r, pair)) own) =
        disclosed.map fun _ => true

end Statements
