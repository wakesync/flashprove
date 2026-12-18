-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Language/Statement.lean: the models that a statement admits.
-/
import Language.Codec
import Language.Static

set_option autoImplicit false

namespace StatementLanguage

def Statement.InFrame (statement : Statement) (values : String → Nat) : Prop :=
  ∀ bound ∈ statement.frame, bound.low ≤ values bound.name ∧ values bound.name ≤ bound.high

/-- The patterns admit the model at these values of the variables. -/
def Statement.Matches (statement : Statement) (values : String → Nat) (model : Model) : Prop :=
  statement.architecture.admits values model.architecture.toTerm = true ∧
    statement.safeguards.admits values model.safeguards.toTerm = true

/-- **The models of a statement**: at some values in the frame the patterns admit the model, the model is well formed, the names
in the policy of the statement are names of its detectors, and the number format has rules for its architecture. Batch,
decoding rule and the model's own policy are not read. -/
def Statement.Admits (statement : Statement) (supports : Architecture → Bool) (model : Model) : Prop :=
  (∃ values, statement.InFrame values ∧ statement.Matches values model) ∧ model.WellFormed ∧
    Rule.AllHold (Policy.rules statement.policy model.safeguards) ∧ supports model.architecture = true

end StatementLanguage
