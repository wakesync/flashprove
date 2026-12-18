-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalSealedArgument.lean: statement 6 for files that are sealed under the hash function of the game. -/
import KL.SealedServe
import KL.ByMode
noncomputable section
namespace KL.Final
open KL.Klv KL.Bridge FlashProve FlashProve.Compiler VerifiableInference CommitAndProve PublicFiles
open scoped ENNReal Classical
variable {setup : Setup} (provider : Provider setup) (sealer : DeterministicOracleAlgorithm Picked)
/-- The weights that 22 extracts under some bytes for this setup. -/
def Setup.sealedExtractor (setup : Setup) (commitment : Commitment) (log : QueryLog) : Option setup.Weights :=
  if found : ∃ weights : setup.Weights, ∃ picked : Picked, picked.setup = setup ∧ weights.1 ∈ (picked.weights commitment log).map (·.1) then some found.choose else none
namespace Proof
theorem logged {α β : Type} (g : α → β) : ∀ a : RandomizedOracleAlgorithm α, (a.bind fun x => .done (g x)).withQueryLog = a.withQueryLog.bind fun y => .done (g y.1, y.2)
  | .done _ => rfl
  | .query x k => congrArg (RandomizedOracleAlgorithm.query x) (funext fun d => by rw [logged g (k d), Ride.assoc, Ride.assoc]; rfl)
  | .sample b k => congrArg (RandomizedOracleAlgorithm.sample b) (funext fun d => logged g (k d))
end Proof
end KL.Final
