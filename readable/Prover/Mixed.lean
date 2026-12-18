-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The prover of a stage with houses. -/
import Mixed.Lodged
noncomputable section
open scoped Classical
namespace Readable.Direct.Mind
open KL Finset
variable [Setting] {ω : World}
def sides (m : Mind) (bits : Option (ℕ × ℕ)) (h : Hid) : Sides := .read bits (m.tabs h)
def tablesOf (m : Mind) (new : ℕ → Hid → Option Values) : Mind :=
  { m with get := Function.update m.get "table" fun id h => (new id h).getD (m.get "table" id h) }
def houses (new : List House.V) (bits : Option (ℕ × ℕ)) (m : Mind) : Mind :=
  m.tablesOf fun id h => (new.find? (·.id = id)).map (·.gathered (m.sides bits h) (m.tabs h))
/-- The masked weights on u's sheet and on its squares. -/
def veiledWith (all : Array Queries.V) (l : Lodging.V) (weight : F) (m : Mind) : Mind := let u := all[all.size - 1]!.toFolded.u
  let w n h i := (if n = 0 then (m.veiled all []).get "masked weights" 0 h i else 0) + (l.onU.map fun v => (m.sides l.bits h).val v.bit v.side * weight *
    if n = 0 then v.form (u.entry 0) (u.entry (V.sameAll i)) else v.form (u.entry (V.sameAll i)) (u.entry 0)).sum
  { m with get := Function.update m.get "masked weights" w }
def owedBits (l : Lodging.V) (m : Mind) : Mind :=
  m.operands fun _ _ h i => (m.sides l.bits h).val (l.owed.min?.get! + i.getD 0 0) (i.getD 1 0)
@[den] theorem den_houses {a : List House × Option (ℕ × ℕ)} {b} : den ω a b → den ω (hint "houses" a) (V.ghost (houses b.1 b.2)) := fun _ => den_hint
@[den] theorem den_veiledWith {a : Array Queries × Lodging × Ex} {b} : den ω a b →
    den ω (hint "masked weights with tenants" a) (V.ghost (veiledWith b.1 b.2.1 b.2.2)) := fun _ => den_hint
@[den] theorem den_owedBits {a : Lodging} {b} : den ω a b → den ω (hint "owed bits" a) (V.ghost (owedBits b)) := fun _ => den_hint
end Readable.Direct.Mind
