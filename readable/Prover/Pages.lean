-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The prover of pages. -/
import Direct.Region
import Prover.Mind
noncomputable section
namespace Readable.Direct.Mind
variable [Setting] {ω : World}
/-- A region gathers its members, and the members of a copy are read off it. -/
def pages (new : List Region.V) (m : Mind) : Mind :=
  let table id h := (new.find? (·.id = id)).elim (m.get "table" id h) fun R => R.gather (m.get "table" · h)
  { m with get := Function.update m.get "table" table }
def members (all : List Region.V) (m : Mind) : Mind := { m with get := Function.update m.get "table" fun id h => housed all (m.get "table" · h) id }
at_hint "pages" b : List Region => pages b
at_hint "members" b : List Region => members b
at_hint "addressed" b : List Addressed => (·.operands fun n _ _ => b[n]?.elim 0 (·.operand))
end Readable.Direct.Mind
