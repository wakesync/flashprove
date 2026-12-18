-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
HashCoreProof/Sh/Law.lean: the run of a bind (run_bindR).
-/
import HashCoreProof.ZK.Defer
import HashCore.HashPts
import HashCoreProof.Complete.Bridge
import HashCore.Grade.Tag
noncomputable section
open scoped ENNReal Classical
namespace HashCore.ZK
open Prob VerifiableInference

variable {α β : Type}

theorem run_bindR (h : Hash) (f : α → RandomizedOracleAlgorithm β) :
    ∀ X : RandomizedOracleAlgorithm α, (X.bind f).run h = (X.run h).bind fun a => (f a).run h
  | .done _ => by simp [RandomizedOracleAlgorithm.bind, RandomizedOracleAlgorithm.run]
  | .query _ k => run_bindR h f (k _)
  | .sample _ k => by
    simp only [RandomizedOracleAlgorithm.bind, RandomizedOracleAlgorithm.run, run_bindR h f, PMF.bind_bind]

end HashCore.ZK
