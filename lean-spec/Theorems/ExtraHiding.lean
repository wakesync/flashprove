-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.DescriptionBoxes
import Statements.LookingAlike
import Proofs.Extra.Hiding
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements

/-! **Provers with the same simulators are indistinguishable, and so are batch provers on the same parameters.** Take two families of provers with the same indexers and numbers of proofs. If both have zero knowledge by the same simulators with error $\zeta$ (`StatefulProver.ZeroKnowledge`), then they are indistinguishable with error $2 \zeta$ (`StatefulProver.Indistinguishable`).
Take any two families of specified batch provers (`BatchProverParameters.batchProvers`) on the same parameters, each batch prover for any set of secrets. They are indistinguishable under the indexer's keys (`HolographicProtocol.generateKeys`), on disclosed requests that are valid for both, for up to $2^{64}$ hash queries, with error $2 \varepsilon$ in the following cases.

- Within $t$ proving steps (`StepCount`), $\varepsilon$ is the error with renewals (`renewalError`) plus $5 t^2 / 2^{183}$.
- If no chosen proof bound has a link proof, $\varepsilon = 2^{-146}$ within $2^{15}$ proving steps. -/
theorem proversAreIndistinguishable :
    (∀ (Parameters : Type)
      (Keys Published Instance Proof : Parameters → Type) index
      (Z Z' : ∀ pp, StatefulProver
        (Keys pp) (Published pp) (Instance pp) (Proof pp)) simulator N ζ,
      StatefulProver.ZeroKnowledge index Z simulator N ζ →
      StatefulProver.ZeroKnowledge index Z' simulator N ζ →
      StatefulProver.Indistinguishable index Z Z' N (2 * ζ · ·)) ∧
    ∀ (ι : Type) (pp : ι →
        BatchProverParameters validityChecker.core translator.core)
      (Z Z' : ∀ _, _),
      (∀ i, (∃ secrets, Z i ∈ (pp i).batchProvers secrets) ∧
        ∃ secrets, Z' i ∈ (pp i).batchProvers secrets) →
      let Alike (steps : ℕ) (ε : ℝ≥0∞) := StatefulProver.Indistinguishable
        (pp · |>.iop.generateKeys)
        Z Z' (fun _ => steps) fun n _ => 2 * if n ≤ 2 ^ 64 then ε else 1
      (∀ t : StepCount, Alike t (renewalError t + 5 * t ^ 2 / 2 ^ 183)) ∧
      ((∀ i, (pp i).chosen.links = 0) → Alike (2 ^ 15) (1 / 2 ^ 146)) := by
  with_reducible_and_instances exact @Proved.proversAreIndistinguishable _

end Statements
