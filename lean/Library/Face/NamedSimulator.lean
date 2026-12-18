-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Face/NamedSimulator.lean: the two zero-knowledge properties of FlashProve 0.16.0 with the simulator as an argument, so that one
simulator can be fixed for several systems.
-/
import VerifiableInference.AtEveryRequest
import VerifiableInference.SoundnessBindingAndZeroKnowledgeVariants

set_option autoImplicit false
open scoped ENNReal

namespace VerifiableInference
open AtEveryRequest (Request SimulatorWithLeakage ZeroKnowledgeWhere)

/-- The text of ZeroKnowledgeOn after its first quantifier. -/
def ZeroKnowledgeOnBy (system : ArgumentSystem) (simulator : Simulator system.PublicParameters system.Proof)
    (domain : system.Weights → List Token → List Token → Prop) (error : ℕ → ℕ → ℝ≥0∞) : Prop :=
  ∀ (weights : system.Weights) (chooser : View system.Proof → Option Request),
    (∀ view prompt output, chooser view = some (prompt, output) →
      domain weights prompt output ∧ system.IsModelOutput weights prompt output) →
    ∀ (queries : ℕ) (verifier : Commitment → MaliciousVerifier system.Proof) (proofCount : ℕ),
      (∀ commitment, (verifier commitment).QueryBound queries) →
      let simulated := eventProbability (simulatedExperiment system simulator verifier chooser weights proofCount)
      statisticalDistance (Prob (realExperiment system verifier chooser weights proofCount)) simulated ≤ error queries proofCount ∧
        simulated {view | ¬ view.queryLog.Consistent} = 0

/-- The text of ZeroKnowledgeWhere after its first quantifier. -/
def ZeroKnowledgeWhereBy {Told : Type} (system : ArgumentSystem)
    (simulator : SimulatorWithLeakage system.PublicParameters Told system.Proof) (hypothesis : Request → Prop)
    (told : system.Weights → Request → Told) (error : ℕ → ℕ → ℝ≥0∞) : Prop :=
  ∀ (weights : system.Weights) (chooser : View system.Proof → Option Request),
    (∀ view request, chooser view = some request → hypothesis request) →
    ∀ (queries : ℕ) (verifier : Commitment → MaliciousVerifier system.Proof) (proofCount : ℕ),
      (∀ commitment, (verifier commitment).QueryBound queries) →
      let simulated := eventProbability (AtEveryRequest.simulatedExperiment system simulator told verifier chooser weights proofCount)
      statisticalDistance (Prob (realExperiment system verifier chooser weights proofCount)) simulated ≤ error queries proofCount ∧
        simulated {view | ¬ view.queryLog.Consistent} = 0

end VerifiableInference
