-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Binds/PartsBridge.lean: two facts on bind (bind_assoc, run_bind).
-/
import VerifiableInference.AtEveryRequest

open VerifiableInference
open VerifiableInference.AtEveryRequest (Request Outcome)
open scoped ENNReal

noncomputable section
namespace HashCore.PartsBridge

variable {Proof BitCheck : Type}

variable {PublicParameters AtBatch AtBitCheck : Type}

/-! ## The real experiment -/

theorem bind_assoc {α β γ : Type} (f : α → RandomizedOracleAlgorithm β) (g : β → RandomizedOracleAlgorithm γ) : ∀ a : RandomizedOracleAlgorithm α,
    (a.bind f).bind g = a.bind fun x => (f x).bind g
  | .done _ => rfl
  | .query _ next => congrArg _ (funext fun answer => bind_assoc f g (next answer))
  | .sample _ next => congrArg _ (funext fun draw => bind_assoc f g (next draw))

/-! ## Distances -/

theorem run_bind {α β : Type} (hash : Hash) (f : α → RandomizedOracleAlgorithm β) : ∀ a : RandomizedOracleAlgorithm α, (a.bind f).run hash = (a.run hash).bind fun x => (f x).run hash
  | .done x => by
    show (f x).run hash = (PMF.pure x).bind fun x => (f x).run hash
    rw [PMF.pure_bind]
  | .query _ next => run_bind hash f (next _)
  | .sample _ next => by
    show (PMF.bind _ _) = PMF.bind (PMF.bind _ _) _
    rw [PMF.bind_bind]
    exact congrArg _ (funext fun draw => run_bind hash f (next draw))

end HashCore.PartsBridge
