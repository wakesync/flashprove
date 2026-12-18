-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The prover lays elements of G as pairs of words. -/
import Chain.Pieces
import Chain.Blocks
import Prover.LateMasks
noncomputable section
namespace Readable.Direct
open KL
variable [Setting]
/-- The bits of v(card, pair). -/
def pieceBits (t : Table.V) (v : ℕ → ℕ → Gf) : Values := clip (t.slab.shape Setting.parameters.cards) fun l =>
  if (v l[0]! (32 * l[2]! + l[3]! / 4)).bit (32 * (l[3]! % 4) + l[4]!) then 1 else 0
def Mind.piece (m : Mind) (t : Table.V) (v : Hid → ℕ → ℕ → Gf) : Mind := m.set "table" t.id fun h => pieceBits t (v h)
@[den] theorem den_pool {ω} {a : Table} {b} : den ω a b →
    den ω (hint "pool" a) (V.ghost (·.piece b fun h card p => h.pair (lateKey b.id (32 * b.A * card + p)))) := fun _ => den_hint
end Readable.Direct
