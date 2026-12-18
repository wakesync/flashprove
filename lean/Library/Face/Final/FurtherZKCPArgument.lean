-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Face/Final/FurtherZKCPArgument.lean: an argument system of VerifiableInference as an argument of the primitive of Library/ZKCP/Definitions.lean
(a doubly zero-knowledge commit-and-prove argument in the random oracle model, at 256 bits), and its indexed relation at a claim.
Ported from FlashProve 0.16.0's published Lean, lean/VerifiableInference/Agreement.lean (the argument of a system), over the
correspondence of hash models in Library/VerifiableInference/HashModelCorrespondence.lean (0.16.0's Bridge.lean).
-/
import VerifiableInference.HashModelCorrespondence
import Face.Published

set_option autoImplicit false
noncomputable section
open VerifiableInference
open scoped ENNReal

namespace VerifiableInference

/-- The indexed relation of a system at a claim: index the weights, instance a prompt and an output, no witness; the public
parameters are the system's publicParameters (for FlashProve the unit value: the simulator learns nothing of the weights but the instances). -/
def ArgumentSystem.asRelation (system : ArgumentSystem)
    (claim : system.Weights → List Token → List Token → Prop) :
    CommitAndProve.IndexedRelation system.Weights (List Token × List Token) Unit system.PublicParameters where
  rel weights request _ := claim weights request.1 request.2
  pp := system.publicParameters

/-- A system as the primitive's argument: C samples the randomness and commits, P proves, V verifies; the secret key is the
weights with the randomness. As 0.16.0's uploadArgument (lean/VerifiableInference/Agreement.lean). -/
def ArgumentSystem.asArgument (system : ArgumentSystem) :
    CommitAndProve.Argument 256 system.Weights (List Token × List Token) Unit Commitment
      (system.Weights × system.CommitmentRandomness) system.Proof where
  C weights := RandomizedOracleAlgorithm.toCommitAndProve (do
    let randomness ← system.sampleCommitmentRandomness
    let commitment ← (system.commit weights randomness).asExperimentStep
    pure (commitment, (weights, randomness)))
  P secret request _ := RandomizedOracleAlgorithm.toCommitAndProve (system.prove secret.1 secret.2 request.1 request.2)
  V commitment request proof := RandomizedOracleAlgorithm.toCommitAndProve
    (system.verify commitment request.1 request.2 proof).asExperimentStep

/-- The extractor of the primitive made of an extractor of the system: the weights from the commitment and the committer's
queries; no witness. -/
def ArgumentSystem.asExtractor (system : ArgumentSystem) (extractor : Commitment → QueryLog → Option system.Weights) :
    CommitAndProve.Extractor 256 system.Weights (List Token × List Token) Unit Commitment system.Proof where
  Ei commitment log := extractor commitment log
  Ew _ _ _ _ _ := ()

end VerifiableInference
