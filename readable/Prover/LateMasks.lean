-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The table of a late claim's masks has the bits of long masks. -/
import Direct.Twins.Table
import Direct.HonestLedger
noncomputable section
namespace Readable.Direct
open KL Finset
variable [Setting]
/-- The key of mask i of a table. -/
def lateKey (table i : ℕ) : ℕ := 2 ^ 18 * table + i
/-- On (card, j1, 0, row, lane): row 11 slot + plane has the bits from 32 plane on. -/
def Hid.maskBits (h : Hid) (t : Table.V) : Values := clip (t.slab.shape Setting.parameters.cards) fun l =>
  (h.long (longCell (lateKey t.id (4 * (t.J1 * l[0]! + l[1]!) + l[3]! / 11))) / 2 ^ (32 * (l[3]! % 11) + l[4]!) % 2 : ℕ)
@[den] theorem den_lateMasks {ω} {a : Table} {b} : den ω a b → den ω (hint "late masks" a) (V.ghost (·.set "table" b.id (·.maskBits b))) :=
  fun _ => den_hint
end Readable.Direct
