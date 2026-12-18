-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The prover enters a late claim with its tables, numbers and masks modulo q. -/
import Modular.Twins.LateTypes
noncomputable section
namespace Readable.Direct.Mod
open Finset
variable [Setting] {ω : World}
/-- The masks, by the bits of their table. -/
def masksOn (t : Table.V) (θ : Tabs F) (l : List ℕ) : F := if InBox l [Setting.parameters.cards * t.J1 * 4] then let i := l[0]!
  ∑ plane ∈ range 11, ∑ lane ∈ range 32, 2 ^ (32 * plane + lane) * θ t.id [i / 4 / t.J1, i / 4 % t.J1, 0, 11 * (i % 4) + plane, lane] else 0
/-- Tables and numbers modulo q. -/
def beside (Θ : Tabs Dya) (words : Integers) : Tabs F := fun i l =>
  if l.length = 3 then words ⟨⟨i.unpair.1⟩, i.unpair.2, l.head!⟩ l.tail else Dya.into F (Θ i l)
open Classical in
def lateTables (x : LateClaim.V) (m : Direct.Mind) (h : Hid) : Tabs F := beside (exactly x.named (m.get "table" · h))
  fun y l => if y ∈ x.returned ∧ InBox l [Setting.parameters.cards, 8] then numbersOf (m.meanings h) y l else 0
def entering (masks : Table.V) (x : LateClaim.V) (m : Direct.Mind) : Direct.Mind := { m with
  late := Function.update m.late Setting.q { get name i h := if name = "table" then lateTables x m h i else masksOn masks (lateTables x m h) } }
@[denM] theorem den_entering {a : Table × LateClaim} {b} : den ω a b →
    den ω (hint "modulo q" a) (V.think (entering b.1 b.2)) := fun _ => den_think
end Readable.Direct.Mod
