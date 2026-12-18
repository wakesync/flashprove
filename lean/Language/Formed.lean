-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Language/Formed.lean: the static rules of statements.
-/
import Language.Decide

set_option autoImplicit false

namespace StatementLanguage

def FormatKind.takes : FormatKind → Decoding → Bool
  | .real, .unstated | .integers, .scored _ | .bfloat16Exact, .scored _ | .bfloat16Rounded, .scored _ | .bfloat16Far, .scored _ => true
  | _, _ => false

/-- The static rules of statements. -/
def Statement.rules (statement : Statement) : List Rule :=
  let names := statement.frame.map (·.name)
  [(decide names.Nodup, "frame: the names of the variables are distinct"),
   (statement.frame.all fun bound => bound.low ≤ bound.high, "frame: no range is empty"),
   ((statement.architecture.variables ++ statement.safeguards.variables).all (· ∈ names), "each variable is in the frame"),
   (statement.format.kind.takes statement.decoding, "decoding: the kind of rule is that of the format")]

def Statement.WellFormed (statement : Statement) : Prop := Rule.AllHold statement.rules

instance (statement : Statement) : Decidable statement.WellFormed := inferInstanceAs (Decidable (Rule.AllHold _))

end StatementLanguage
