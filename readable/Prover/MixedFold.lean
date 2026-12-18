-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The prover of steps 5 and 6 with houses. -/
import Prover.Mixed
import Mixed.Guests
noncomputable section
open scoped Classical
namespace Readable.Direct.Mind
open KL Finset
variable [Setting] {ω : World}
abbrev Rowed' := Stage × AfterRootC × List (List RowValues)
abbrev Lodgers := Lodging × List (List (List (RowValues × ℕ)))
abbrev Lodgers.V := Lodging.V × List (List (List (RowValues.V × ℕ)))
variable (x : Stage.V) (read : AfterRootC.V) (zs : List (List RowValues.V)) (y : Lodgers.V) (two : TwoRows.V) (one : OneRow.V)
/-- All G, all T and each table's row values, with those of the tenants. -/
def gramsWith (m : Mind) : Mind := let σ := m.sides y.1.bits; let D := m.laid x; m.operands fun n _ h =>
  rowOperands (fun k => (gramIn x y.1 (σ h) (D h) k).1) (fun k => (gramIn x y.1 (σ h) (D h) k).2)
    ((lines x read zs y.2).map (Line.valued x y.1 (chained x read) σ D)) h n 0
def termsWith : List (Layout.Left F) := termsIn x y.1 (chained x read) two (lines x read zs y.2)
def wide (m : Mind) (idle : Bool) (h : Hid) : Wide F := x.wide y.1 (m.sides y.1.bits h) (m.laid x h) idle
def formsWith (m : Mind) : Mind := let all := termsWith x read zs y two; let X := m.wide x y true
  ((m.forms x read zs [] two).setForm 2 fun h v => x.layout.Q all (X h) v v).setForm 3 fun h => x.layout.l all (X h)
/-- The idle part has left. -/
def oneRowWith (m : Mind) : Mind :=
  m.setForm 4 fun h => x.layout.atLanes (termsWith x read zs y two) (m.wide x y false h) one.ofQ one.ofL (one.lambda [·])
@[den] theorem den_gramsWith {a : Rowed' × Lodgers} {b} : den ω a b →
    den ω (hint "grams with tenants" a) (V.ghost (gramsWith b.1.1 b.1.2.1 b.1.2.2 b.2)) := fun _ => den_hint
@[den] theorem den_formsWith {a : Rowed' × Lodgers × TwoRows} {b} : den ω a b →
    den ω (hint "two rows with tenants" a) (V.ghost (formsWith b.1.1 b.1.2.1 b.1.2.2 b.2.1 b.2.2)) := fun _ => den_hint
@[den] theorem den_oneRowWith {a : Rowed' × Lodgers × TwoRows × OneRow} {b} : den ω a b →
    den ω (hint "one row with tenants" a) (V.ghost (oneRowWith b.1.1 b.1.2.1 b.1.2.2 b.2.1 b.2.2.1 b.2.2.2)) := fun _ => den_hint
@[den] theorem den_onUWith {a : Rowed' × TwoRows × OneRow × Reduced × Readable.Folded × Readable.Owed} {b} : den ω a b → den ω (hint "weights on u" a)
    (V.ghost (onU b.1.1 b.1.2.1 b.1.2.2 b.2.1 b.2.2.1 b.2.2.2.1 b.2.2.2.2.1 b.2.2.2.2.2)) := fun _ => den_hint
end Readable.Direct.Mind
