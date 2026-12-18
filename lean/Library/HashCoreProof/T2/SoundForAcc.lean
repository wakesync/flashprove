-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
HashCoreProof/T2/SoundForAcc.lean: the run of a deterministic step.
-/
import HashCoreProof.T2.Restrict

open scoped Classical ENNReal
open MeasureTheory
namespace VerifiableInference

/-- A deterministic step's run is its value (named …_acc: the library's VerifiableInference.HashModelCorrespondence declares
DeterministicOracleAlgorithm.run_asExperimentStep, and a module importing both would clash). -/
theorem DeterministicOracleAlgorithm.run_asExperimentStep_acc {α : Type} (hash : Hash) :
    ∀ D : DeterministicOracleAlgorithm α, D.asExperimentStep.run hash = PMF.pure (D.evaluate hash)
  | .done r => rfl
  | .query input next => by
    simp only [DeterministicOracleAlgorithm.asExperimentStep, RandomizedOracleAlgorithm.run,
      DeterministicOracleAlgorithm.evaluate]
    exact run_asExperimentStep_acc hash (next (hash input))

end VerifiableInference
