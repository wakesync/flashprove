-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
FaceProof/SchedulerCoins.lean.
-/
import Face.Service
import Face.Seed
import VerifiableInference.LabelledZeroKnowledgeTools

set_option autoImplicit false
open scoped ENNReal
noncomputable section

namespace FlashProve.Coins
open VerifiableInference
variable {I : Interface} {length : ℕ}

instance : LawfulMonad RandomizedOracleAlgorithm := LawfulMonad.mk' _
  (id_map := fun {_} x => by
    show x.bind .done = x
    induction x with
    | done _ => rfl
    | query x k ih => exact congrArg _ (funext ih)
    | sample b k ih => exact congrArg _ (funext ih))
  (pure_bind := fun _ _ => rfl)
  (bind_assoc := RandomizedOracleAlgorithm.bind_assoc)

end FlashProve.Coins
