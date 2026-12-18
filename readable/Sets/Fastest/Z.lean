-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Sets.Fastest.Data
import Consts.Copies
open KL KL.Ten KL.Eval.Int
namespace Fastest
noncomputable section
noncomputable def fitsAt (R : Spec.Reach) (i : ℕ) : Bool := (Z.block (i + 1)).fits Z (Z.outer i) (@Block.sizes (Z.block (i + 1)) R 4197184)
noncomputable def reading (l : Dsl.Value) := (Read.attention (l.entry [0]), Read.neurons (l.entry [1]))
noncomputable def walks (i : ℕ) (l : Dsl.Value) (b : Ten.Block) : Prop := l.inLayer i = l ∧ Dsl.Walk.admit false s!"layer {i}" l (.list [(reading l).1.written, (reading l).2.written]) = .ok () ∧
  block (reading l).1 (reading l).2 = b.bare
#copy fitsAt reading
end
end Fastest
