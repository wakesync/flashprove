-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Face/AdaptiveProver.lean: a prover that sees each decision before its next step, and its interaction with the verifier under one commitment.
-/
import VerifiableInference.SoundnessBindingAndZeroKnowledgeVariants

set_option autoImplicit false
noncomputable section
open scoped ENNReal

namespace VerifiableInference

/-- A prover that interacts with the hash function and with the verifier. At each step it stops, or queries the hash function, or samples a
number uniformly from 0, …, `bound`, or sends a prompt, output tokens and a proof to the verifier and continues with the decision. -/
inductive AdaptiveProver (Proof : Type) : Type
  | stop : AdaptiveProver Proof
  | query (input : BitString) (next : Digest → AdaptiveProver Proof) : AdaptiveProver Proof
  | sample (bound : ℕ) (next : Fin (bound + 1) → AdaptiveProver Proof) : AdaptiveProver Proof
  | send (prompt output : List Token) (proof : Proof) (next : Bool → AdaptiveProver Proof) : AdaptiveProver Proof

/-- The interaction with the verifier under one commitment. The result lists each prompt and its output tokens with the decision. -/
def ArgumentSystem.interact (system : ArgumentSystem) (commitment : Commitment) :
    AdaptiveProver system.Proof → RandomizedOracleAlgorithm (List (List Token × List Token × Bool))
  | .stop => .done []
  | .query input next => .query input fun answer => system.interact commitment (next answer)
  | .sample bound next => .sample bound fun draw => system.interact commitment (next draw)
  | .send prompt output proof next =>
      (system.verify commitment prompt output proof).asExperimentStep.bind fun accepted =>
        (system.interact commitment (next accepted)).bind fun others => .done ((prompt, output, accepted) :: others)

end VerifiableInference
