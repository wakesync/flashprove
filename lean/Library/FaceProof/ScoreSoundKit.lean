-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
FaceProof/ScoreSoundKit.lean: the verifier on each entry, under a fixed hash function.
-/
import FaceProof.Games
import Face.Score

set_option autoImplicit false
noncomputable section
open VerifiableInference
open scoped ENNReal Classical

namespace FlashProve.Proof

/-- The verifier on each entry, under a fixed hash function, is the list of its decisions. -/
theorem run_verifyEach_bind (system : ArgumentSystem) (c : Commitment) {β : Type}
    (h : Hash) : ∀ (l : List (List Token × List Token × system.Proof))
      (k : List (List Token × List Token × Bool) → RandomizedOracleAlgorithm β), ((system.verifyEach c l).bind k).run h =
      (k (l.map fun e => (e.1, e.2.1, (system.verify c e.1 e.2.1 e.2.2).evaluate h))).run h
  | [], _ => rfl
  | (p, o, π) :: l, k => by
    show (((system.verify c p o π).asExperimentStep.bind fun accepted => (system.verifyEach c l).bind fun others =>
      .done ((p, o, accepted) :: others)).bind k).run h = _
    rw [RandomizedOracleAlgorithm.bind_assoc', run_step, RandomizedOracleAlgorithm.bind_assoc', run_verifyEach_bind system c h l]
    rfl

end FlashProve.Proof
