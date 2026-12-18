-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalOnceInBatch.lean: statement 6 for one client in a shared batch, under all keys, for a setup and for rooms. -/
import KL.FinalOnceRooms
import KL.FinalOnce
noncomputable section
namespace KL.Final
open KL.Klv KL.Paths FlashProve FlashProve.Compiler VerifiableInference CommitAndProve
open scoped ENNReal Classical
theorem Once.Proof.tested {P : Prop} {u v : DeterministicOracleAlgorithm Bool} {h} (e : u = v) : (if P then v.asExperimentStep.toCommitAndProve else .pure false : OracleAlgorithm 256 Bool).run h = PMF.pure (decide P && u.evaluate h) := by
  subst e; by_cases P <;> simp only [*, if_true, if_false, RandomizedOracleAlgorithm.run_toCommitAndProve, DeterministicOracleAlgorithm.run_asExperimentStep, decide_true, decide_false, Bool.true_and, Bool.false_and, OracleAlgorithm.run]
end KL.Final
