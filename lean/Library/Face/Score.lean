-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Face/Score.lean: soundness of one proof that is checked at several prompts, and a service and a view with each request changed.
-/
import Face.Leak
import VerifiableInference.SoundnessBindingAndZeroKnowledgeVariants

set_option autoImplicit false
open scoped Classical ENNReal
noncomputable section

namespace VerifiableInference

/-- Soundness of one proof that is checked at several prompts: as SoundForWith, but the verifier is run at each variant of the prompt,
and the prover wins if any of them is accepted without the claim. -/
def SoundAtEachWith (system : ArgumentSystem) (extractor : Commitment → QueryLog → Option system.Weights)
    (claim : system.Weights → List Token → List Token → Prop) (variants : List Token → List (List Token)) (ε : ℕ → ℝ≥0∞) : Prop :=
  ∀ (committerQueries proverQueries : ℕ) (State : Type) (committer : RandomizedOracleAlgorithm (Commitment × State)),
    committer.QueryBound committerQueries →
    ∀ prover : State → RandomizedOracleAlgorithm (List Token × List Token × system.Proof),
      (∀ state, (prover state).QueryBound proverQueries) →
      Prob (do
          let ((commitment, state), queryLog) ← committer.withQueryLog
          let (prompt, output, proof) ← prover state
          let checked ← system.verifyEach commitment ((variants prompt).map (·, output, proof))
          pure (extractor commitment queryLog, checked))
        {(extracted, checked) | ∃ prompt output, (prompt, output, true) ∈ checked ∧
          ¬ ∃ weights, extracted = some weights ∧ claim weights prompt output} ≤ ε (committerQueries + proverQueries)

variable {I : Interface} (change : I.Mode → ClientRequest → ClientRequest)

/-- The service that changes each request before it serves it. -/
def Service.onRequests (service : Service I) : Service I :=
  { service with batch := fun state mode requests => service.batch state mode (requests.map (change mode)) }

/-- The view with each request changed. -/
def ServiceView.onRequests (view : ServiceView I) : ServiceView I :=
  { view with batches := view.batches.map fun shown => (shown.1, shown.2.1, shown.2.2.map fun own => (change shown.1 own.1, own.2)) }

end VerifiableInference
