-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The prover lays the ends of a lot. -/
import Prover.Pieces
import Third.Terms
noncomputable section
namespace Readable.Direct
open Chain
@[den] theorem den_ends [Setting] [Far] {ω} {a : Table × Lot × Chain.Valued} {b} : den ω a b → den ω (hint "ends" a) (V.ghost fun m => m.piece b.1
    fun h card p => b.2.1.of (b.2.2 (m.get "table" · h)) card (p / page / b.2.1.pages) (p / page % b.2.1.pages) (p % page)) := fun _ => den_hint
end Readable.Direct
