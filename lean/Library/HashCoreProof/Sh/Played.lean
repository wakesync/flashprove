-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
HashCoreProof/Sh/Played.lean: two lemmas for soundness and binding (sound_form, binding_form).
-/
import HashCoreProof.FS.Phases
import HashCore.Grade.Tag
import VerifiableInference.SoundnessBindingAndZeroKnowledgeVariants
noncomputable section
open scoped Classical ENNReal
open VerifiableInference MeasureTheory
namespace HashCore.Sh.Game
open HashCore HashCore.Game

variable {file : Bytes} {thin : Set Fn} {N : ℕ} {H : Log} {f : Fn}

theorem sound_form {State Pf W : Type} (committer : Alg (Commitment × State))
    (prover : State → Alg (List Token × List Token × Pf))
    (ver : Commitment → List Token → List Token → Pf → DeterministicOracleAlgorithm Bool)
    (ext : Commitment → QueryLog → W) :
    (do let ((commitment, state), queryLog) ← committer.withQueryLog
        let (prompt, output, proof) ← prover state
        let accepted ← (ver commitment prompt output proof).asExperimentStep
        pure (ext commitment queryLog, prompt, output, accepted)) =
      committer.withQueryLog.bind fun a => (prover a.1.2).bind fun v =>
        (ver a.1.1 v.1 v.2.1 v.2.2).asExperimentStep.bind fun r => .done (ext a.1.1 a.2, v.1, v.2.1, r) :=
  rfl

theorem binding_form {State T U W : Type} (committer : Alg (Commitment × State))
    (opener : State → Alg (U × T)) (com : U → T → DeterministicOracleAlgorithm Commitment)
    (ext : Commitment → QueryLog → W) :
    (do let ((commitment, state), queryLog) ← committer.withQueryLog
        let (weights, randomness) ← opener state
        let recomputed ← (com weights randomness).asExperimentStep
        pure (ext commitment queryLog, commitment, weights, recomputed)) =
      committer.withQueryLog.bind fun a => (opener a.1.2).bind fun v =>
        (com v.1 v.2).asExperimentStep.bind fun r => .done (ext a.1.1 a.2, a.1.1, v.1, r) := rfl

end HashCore.Sh.Game
